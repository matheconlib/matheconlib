"""Results catalogue validation and rendering against a small doc-gen4 database."""

import contextlib
import io
from pathlib import Path
import sqlite3
import sys
import tempfile
import unittest


sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_results


MERGED = """
[[result]]
name = "Revenue equivalence"
declarations = ["MathEconLib.Auction.revenue_equivalence"]
source = "Krishna, Proposition 3.1, p. 28"
relationship = "Stated for a|b."
status = "merged"
"""


class ResultsTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.db = self.root / "api-docs.db"
        self.output = self.root / "out" / "README.md"
        with contextlib.closing(sqlite3.connect(self.db)) as conn, conn:
            conn.execute("CREATE TABLE name_info (module_name, kind, name, render)")
            conn.executemany("INSERT INTO name_info VALUES (?, ?, ?, ?)", [
                ("MathEconLib.Auction.Revenue", "theorem", "MathEconLib.Auction.revenue_equivalence", 1),
                ("MathEconLib.Auction.Revenue", "theorem", "MathEconLib.Auction.hidden", 0),
            ])

    def run_script(self, body, path="docs/results/Auction.toml", header='area = "Auctions"\n', args=()):
        data = self.root / path
        data.parent.mkdir(parents=True, exist_ok=True)
        data.write_text(header + body, encoding="utf-8")
        err = io.StringIO()
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err):
            status = build_results.main(
                ["--db", str(self.db), "--root", str(self.root), "--output", str(self.output), *args])
        return status, err.getvalue()

    def assert_rejected(self, body, message, **kwargs):
        status, err = self.run_script(body, **kwargs)
        self.assertEqual(status, 1)
        self.assertIn(message, err)
        self.assertFalse(self.output.exists())

    def test_renders_a_merged_result(self):
        self.assertEqual(self.run_script(MERGED), (0, ""))
        self.assertIn(
            "| Revenue equivalence | [`Auction.revenue_equivalence`](https://mathecon.dev/docs/"
            "MathEconLib/Auction/Revenue.html#MathEconLib.Auction.revenue_equivalence) (theorem) "
            "| Krishna, Proposition 3.1, p. 28 | Stated for a\\|b. | merged |",
            self.output.read_text(encoding="utf-8"))

    def test_rejects_a_missing_declaration(self):
        self.assert_rejected(MERGED.replace("revenue_equivalence", "renamed"),
                             "Revenue equivalence: declaration `MathEconLib.Auction.renamed` does not exist")

    def test_rejects_an_undocumented_declaration(self):
        self.assert_rejected(MERGED.replace("revenue_equivalence", "hidden"), "does not exist")

    def test_rejects_missing_and_misspelled_fields(self):
        for field in ("name", "source", "relationship", "status"):
            with self.subTest(field=field):
                self.assert_rejected(MERGED.replace(f"{field} =", "typo ="), f"missing or empty `{field}`")
        self.assert_rejected(MERGED + 'note = "x"\n', "unknown field `note`")
        self.assert_rejected(MERGED, "missing or empty `area`", header="")

    def test_rejects_a_merged_result_without_declarations(self):
        body = MERGED.replace('["MathEconLib.Auction.revenue_equivalence"]', "[]")
        self.assert_rejected(body, "needs at least one declaration")

    def test_unmerged_results_need_a_number_but_no_declaration(self):
        for status, field, path in (("in review", "pr", "pull"), ("designed", "issue", "issues")):
            with self.subTest(status=status):
                self.output.unlink(missing_ok=True)
                body = MERGED.replace('"merged"', f'"{status}"').replace("revenue_equivalence", "planned")
                self.assert_rejected(body, f"needs a `{field}` number")
                self.assertEqual(self.run_script(body + f"{field} = 287\n"), (0, ""))
                page = self.output.read_text(encoding="utf-8")
                self.assertIn(f"{status} ([#287](https://github.com/matheconlib/matheconlib/{path}/287))", page)
                self.assertIn("| `Auction.planned` |", page)

    def test_rejects_unknown_status_duplicates_and_bad_toml(self):
        self.assert_rejected(MERGED.replace('"merged"', '"done"'), "unknown status `done`")
        self.assert_rejected(MERGED + MERGED, "listed twice")
        self.assert_rejected("[[result", "Auction.toml")

    def test_data_files_can_live_beside_the_lean_sources(self):
        status, _ = self.run_script(MERGED, path="MathEconLib/Auction/results.toml",
                                    args=["--data", "MathEconLib/**/results.toml"])
        self.assertEqual(status, 0)
        self.assertIn("## Auctions", self.output.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
