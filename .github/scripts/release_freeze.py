#!/usr/bin/env python3
"""Enforce the release freeze on main.

While the version on main is an rc, main is frozen: only pull requests with the
"release-blocker" label may be merged. A pull request that moves the version out
of rc (the final release, or the bump to the next -alpha) is allowed without the
label.

On pull_request events, HEAD is the merge commit GitHub created for the PR, so
HEAD^1 is the tip of main and the version at HEAD is what main would have after
merging.

On merge_group events, HEAD is the tip of the merge queue's temporary branch,
which can contain several PRs batched together. Each first-parent commit between
the group's base and head is one PR's merge commit, and each one is checked
against the version before it. This catches a PR whose check passed before the
rc bump, or whose label was removed after it was queued.

See https://github.com/freedomofpress/securedrop-client/issues/3747
"""

import json
import os
import re
import subprocess
import sys
import urllib.request

LABEL = "release-blocker"


def git(*args: str) -> str:
    return subprocess.run(["git", *args], capture_output=True, text=True, check=True).stdout


def version_at(rev: str) -> str:
    return json.loads(git("show", f"{rev}:app/package.json"))["version"]


def is_rc(version: str) -> bool:
    return "-rc" in version


def pr_labels(number: int) -> set[str]:
    repo = os.environ["GITHUB_REPOSITORY"]
    req = urllib.request.Request(
        f"https://api.github.com/repos/{repo}/pulls/{number}",
        headers={
            "Accept": "application/vnd.github+json",
            "Authorization": f"Bearer {os.environ['GITHUB_TOKEN']}",
            "X-GitHub-Api-Version": "2022-11-28",
        },
    )
    with urllib.request.urlopen(req) as resp:  # noqa: S310
        return {label["name"] for label in json.load(resp)["labels"]}


def merge_group_commits(event: dict) -> list[tuple[str, int]]:
    """Return (merge commit, PR number) for each PR in the merge group, oldest first."""
    group = event["merge_group"]
    shas = git(
        "rev-list", "--first-parent", "--reverse", f"{group['base_sha']}..{group['head_sha']}"
    ).split()
    if not shas:
        raise SystemExit("::error::Merge group contains no commits")
    commits = []
    for sha in shas:
        subject = git("log", "-1", "--format=%s", sha)
        # Merge commit ("Merge pull request #N from ...") or squash ("... (#N)")
        match = re.match(r"Merge pull request #(\d+) ", subject) or re.search(
            r"\(#(\d+)\)$", subject
        )
        if not match and sha == group["head_sha"]:
            # Queue branches are named gh-readonly-queue/<base>/pr-<N>-<sha>
            match = re.search(r"/pr-(\d+)-[0-9a-f]+$", group["head_ref"])
        if not match:
            raise SystemExit(f"::error::Could not determine the PR for {sha}: {subject}")
        commits.append((sha, int(match.group(1))))
    return commits


def check(sha: str, number: int) -> bool:
    before = version_at(f"{sha}^1")
    after = version_at(sha)
    prefix = f"#{number}: version {before} -> {after}:"
    if not is_rc(before):
        print(f"{prefix} main is not in an rc, no release freeze in effect.")
        return True
    if not is_rc(after):
        print(f"{prefix} moves the version out of rc, allowing it.")
        return True
    if LABEL in pr_labels(number):
        print(f'{prefix} main is frozen, but the PR has the "{LABEL}" label.')
        return True
    print(
        f"::error::#{number}: main is frozen for the {before} release. Only PRs with the "
        f'"{LABEL}" label may be merged until the release is complete.'
    )
    return False


def main() -> int:
    event_name = os.environ["GITHUB_EVENT_NAME"]
    with open(os.environ["GITHUB_EVENT_PATH"]) as f:
        event = json.load(f)

    if event_name == "pull_request":
        commits = [("HEAD", event["pull_request"]["number"])]
    elif event_name == "merge_group":
        commits = merge_group_commits(event)
    else:
        print(f"::error::Unsupported event: {event_name}")
        return 1

    # Check every commit so all offending PRs are reported.
    results = [check(sha, number) for sha, number in commits]
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
