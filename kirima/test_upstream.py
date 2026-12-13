# SPDX-License-Identifier: Apache-2.0
"""Exercise the sync decisions without using GitHub or a token."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import call, patch

import upstream


class History(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(temp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Example")
        self.git("config", "user.email", "test@example.invalid")
        self.git("commit", "-qm", "base", "--allow-empty")
        self.git("branch", "source")
        self.git("commit", "-qm", "fork", "--allow-empty")

    def git(self, *args):
        return subprocess.check_output(["git", *args], text=True).strip()

    def fetch(self):
        self.git("fetch", "-q", ".", "source")
        return upstream.candidate()

    def advance(self, workflow=False):
        self.git("switch", "-q", "source")
        if workflow:
            path = Path(".github/workflows/example.yml")
            path.parent.mkdir(parents=True)
            path.write_text("name: Example\n")
            self.git("add", str(path))
        self.git("commit", "-qm", "update", "--allow-empty")
        self.git("switch", "-q", "main")

    def test_no_update_even_with_fork_changes(self):
        self.assertIsNone(self.fetch())

    def test_diverged_then_merged(self):
        self.advance()
        self.assertEqual(self.fetch(), self.git("rev-parse", "source"))
        self.git("merge", "--no-ff", "-qm", "sync", "source")
        self.assertIsNone(self.fetch())

    def test_changed_workflow_requires_review(self):
        self.advance(workflow=True)
        with self.assertRaisesRegex(SystemExit, "manual review"):
            self.fetch()


class Proposal(unittest.TestCase):
    sha = "a" * 40
    branch = upstream.PREFIX + sha[:12]
    ref = "refs/heads/" + branch

    def setUp(self):
        for name in ("api", "output"):
            p = patch.object(upstream, name)
            setattr(self, name, p.start())
            self.addCleanup(p.stop)
        self.output.return_value = "feature/unrelated"

    def test_new_pr_targets_only_fork_main(self):
        self.api.side_effect = [[], [], {}, {"html_url": "created"}]
        upstream.propose(self.sha)
        self.assertEqual(self.api.call_args_list[2], call("git/refs", ref=self.ref, sha=self.sha))
        args, fields = self.api.call_args
        self.assertEqual(args, ("pulls",))
        self.assertEqual((fields["head"], fields["base"]), (self.branch, "main"))

    def test_open_update_is_left_alone(self):
        self.output.return_value = "fix/foo\nsync/upstream-old"
        upstream.propose(self.sha)
        self.api.assert_not_called()

    def test_previously_closed_update_is_respected(self):
        self.api.return_value = [{"state": "closed"}]
        upstream.propose(self.sha)
        self.assertEqual(self.api.call_count, 1)

    def test_retry_after_pr_failure_reuses_branch(self):
        self.api.side_effect = [[], [{"ref": self.ref, "object": {"sha": self.sha}}],
                                {"html_url": "retried"}]
        upstream.propose(self.sha)
        self.assertEqual(self.api.call_count, 3)
        self.assertEqual(self.api.call_args.args, ("pulls",))

    def test_changed_branch_is_never_overwritten(self):
        self.api.side_effect = [[], [{"ref": self.ref, "object": {"sha": "b" * 40}}]]
        with self.assertRaisesRegex(SystemExit, "Refusing"):
            upstream.propose(self.sha)
        self.assertEqual(self.api.call_count, 2)
