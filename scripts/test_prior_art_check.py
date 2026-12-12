"""Offline regression checks for the public-repository survey."""

import contextlib
import io
import sys
import unittest
from unittest.mock import patch
from urllib.error import HTTPError

import prior_art_check as check


def command(*args):
    output = io.StringIO()
    with patch.object(sys, "argv", ["prior_art_check", *args]), contextlib.redirect_stdout(output):
        code = check.main()
    return code, output.getvalue()


class PriorArtTest(unittest.TestCase):
    def test_registry_and_focus_agree(self):
        rows = check.read_table("registry.tsv")
        indexed = {row["repo"]: row for row in rows}
        self.assertEqual(len({name.lower() for name in indexed}), len(rows))
        for row in rows:
            self.assertTrue(all(row.values()))
            self.assertRegex(row["checked_sha"], r"^[0-9a-f]{40}$")
            self.assertTrue(set(row["topics"].split(",")) <= set(check.SEARCHES))
        for item in check.read_table("focus.tsv"):
            for topic in item["topics"].split(","):
                self.assertTrue(check.includes_topic(indexed[item["repo"]], topic))

    def test_problem_eight_lists_the_pinned_dependency_offline(self):
        p8 = command("--list", "--topic", "p8")
        self.assertEqual(p8, command("--list", "--topic", "IND2"))
        self.assertEqual(p8[0], 0)
        self.assertIn("lana-agents/local-class-field-theory", p8[1])
        self.assertIn("/LocalClassFieldTheory/Reciprocity/ExistenceTheorem.lean", p8[1])
        self.assertIn("Lake pin: " + check.lake_pins()["lana-agents/local-class-field-theory"], p8[1])

    def test_incomplete_lookups_cannot_pass_the_strict_check(self):
        with patch.object(check, "branch_head", side_effect=lambda row: row["checked_sha"]):
            self.assertEqual(command("--topic", "P4", "--strict")[0], 0)
        with patch.object(check, "branch_head", return_value="f" * 40):
            self.assertEqual(command("--topic", "P4", "--strict")[0], 1)
            with patch.object(check, "github", side_effect=OSError("offline")):
                code, text = command("--topic", "P4", "--review", "--strict")
                self.assertEqual(code, 2)
                self.assertIn("Comparison unavailable", text)
        with patch.object(check, "branch_head", return_value=None):
            self.assertEqual(command("--topic", "P4", "--strict")[0], 2)

    def test_file_comparison_against_both_endpoints(self):
        blob = {"type": "file", "sha": "a" * 40}
        other = {"type": "file", "sha": "b" * 40}
        missing = HTTPError("url", 404, "Not Found", {}, None)
        self.addCleanup(missing.close)
        for values, label, visible_ref in [
            ([blob, blob], "same blob", "new"), ([blob, other], "changed blob", "new"),
            ([missing, blob], "present at head only", "new"), ([blob, missing], "present at base only", "old"),
        ]:
            with self.subTest(label=label), patch.object(check, "github", side_effect=values):
                text = io.StringIO()
                with contextlib.redirect_stdout(text):
                    check.compare_focus("test/repo", "old", "new", "A B.lean")
                self.assertIn(label, text.getvalue())
                self.assertIn("/blob/" + visible_ref + "/A%20B.lean", text.getvalue())
        with patch.object(check, "github", side_effect=[missing, missing]), self.assertRaises(ValueError):
            check.compare_focus("test/repo", "old", "new", "absent.lean")

    def test_rewritten_history_and_capped_file_list_are_visible(self):
        comparison = {"status": "diverged", "ahead_by": 2, "behind_by": 3,
                      "files": [{"filename": "A.lean", "status": "modified"}] * 300}
        text = io.StringIO()
        with patch.object(check, "github", return_value=comparison), contextlib.redirect_stdout(text):
            check.review({"repo": "test/repo", "checked_sha": "old"}, "new", [])
        self.assertIn("not a forward update", text.getvalue())
        self.assertIn("truncated", text.getvalue())

    def test_discovery_excludes_registered_and_set_aside_names(self):
        items = [{"full_name": name, "html_url": "https://github.com/" + name, "default_branch": "main"}
                 for name in ["LANA-AGENTS/IUT", "TalaatHarb/abc", "example/new"]]
        result = {"items": items, "total_count": 75, "incomplete_results": False}
        with patch.object(check, "github", return_value=result):
            code, text = command("--topic", "P8", "--discover")
        self.assertEqual(code, 0)
        self.assertIn("Unregistered candidates: 1.", text)
        self.assertIn("CANDIDATE https://github.com/example/new", text)


if __name__ == "__main__":
    unittest.main()
