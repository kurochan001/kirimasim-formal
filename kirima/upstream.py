# SPDX-License-Identifier: Apache-2.0
"""Propose an upstream commit in this fork. Never move an existing ref."""
import json
import os
import subprocess
from urllib.parse import urlencode

REPO = "kurochan001/kirimasim-formal"
UPSTREAM = "mayurkubavat/informal"
PREFIX = "sync/upstream-"


def output(*args):
    return subprocess.check_output(args, text=True).strip()


def api(path, **fields):
    args = ["gh", "api", f"repos/{REPO}/{path}"]
    for key, value in fields.items():
        args.extend(["-f", f"{key}={value}"])
    return json.loads(output(*args))


def candidate():
    # FETCH_HEAD was fetched from the fixed public upstream in the workflow.
    upstream = output("git", "rev-parse", "--verify", "FETCH_HEAD^{commit}")
    base = output("git", "merge-base", "HEAD", upstream)
    if base == upstream:
        return None
    if output("git", "diff", "--name-only", "--no-renames", base, upstream,
              "--", ".github/workflows"):
        raise SystemExit("Upstream workflow changes require manual review.")
    return upstream


def propose(sha):
    branch = PREFIX + sha[:12]
    owner = REPO.split("/")[0]
    # An open sync stays fixed while under review, even if upstream advances.
    opened = output("gh", "api", "--paginate",
                    f"repos/{REPO}/pulls?state=open&base=main&per_page=100",
                    "--jq", f'.[] | select(.head.repo.full_name == "{REPO}") | .head.ref')
    if any(name.startswith(PREFIX) for name in opened.splitlines()):
        print("An upstream PR is already open. Review it before updating.")
        return
    params = urlencode(dict(head=f"{owner}:{branch}", base="main", state="all"))
    if api("pulls?" + params):
        print("A PR already exists for this revision, including closed PRs.")
        return
    ref = "refs/heads/" + branch
    refs = api("git/matching-refs/heads/" + branch)
    existing = next((r for r in refs if r["ref"] == ref), None)
    if existing is None:
        # The fork network already contains the commit. Keep its original history.
        api("git/refs", ref=ref, sha=sha)
    elif existing["object"]["sha"] != sha:
        raise SystemExit(f"Refusing to replace a different commit on {branch}.")
    # A failed PR creation can be retried with the same branch.
    pr = api("pulls", head=branch, base="main",
             title=f"Sync InFormal at {sha[:12]}",
             body=f"Upstream: https://github.com/{UPSTREAM}/commit/{sha}\n\n"
                  "Review the upstream diff and the merged result before merging.\n"
                  "- [ ] Review dependencies, Tcl/JSON and assumption semantics.\n"
                  "- [ ] Check fork regression on the merged tree, including witnesses.\n"
                  "- [ ] Use **Create a merge commit** to preserve upstream ancestry.")
    print(pr["html_url"])


if __name__ == "__main__":
    if (os.getenv("GITHUB_REPOSITORY") != REPO
            or os.getenv("GITHUB_REF") != "refs/heads/main"
            or os.getenv("GITHUB_EVENT_NAME") not in ("schedule", "workflow_dispatch")):
        raise SystemExit("Run from the fork's main workflow only.")
    revision = candidate()
    if revision is None:
        print("InFormal is already included.")
    else:
        propose(revision)
