"""Run with python3 scripts/review-evidence/test_check_imports.py."""
import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path

from check_imports import check
from review import digest, read


class EvidenceTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / "report.json"
        self.snapshot = dict(schema=1, declarations={
            "A.x": dict(module="A", extraAxioms=[], bodyUses=[]),
            "B.y": dict(module="B", extraAxioms=[], bodyUses=["A.x"])})
        self.entry = dict(head="1" * 40, main="2" * 40, protected=["A.lean"], report=str(self.path))
        self.plan = dict(edges=[["B.y", "A.x"]], repairs=[self.entry])
        self.report = dict(scope_count=1, cas="MATCH", unresolved_file_conflicts=[],
                           unsafe_protected_conflicts=[], protected_receipts={
                               "A.lean": dict(unchanged=True, before="abc", after="abc")})
        for key in ["head", "main"]:
            for tag in ["expected_", "observed_"]:
                self.report[tag + key] = self.entry[key]

    def run_check(self):
        self.path.write_text(json.dumps(self.report), encoding="utf-8")
        with contextlib.redirect_stdout(io.StringIO()):
            check(self.snapshot, self.plan)

    def test_valid(self):
        self.run_check()
        del self.plan["repairs"]
        self.run_check()

    def test_bad_digest(self):
        self.path.write_bytes(json.dumps(self.snapshot).encode())
        with self.assertRaises(ValueError):
            read(self.path, digest(b"changed"))

    def test_type_only(self):
        self.snapshot["declarations"]["B.y"].update(bodyUses=[], typeUses=["A.x"])
        self.assertRaises(ValueError, self.run_check)

    def test_extra_axiom(self):
        self.snapshot["declarations"]["A.x"]["extraAxioms"] = ["test"]
        self.assertRaises(ValueError, self.run_check)

    def test_bad_report(self):
        for key, value in [("scope_count", 0), ("observed_main", "3" * 40),
                           ("cas", "STALE_REJECT"), ("protected_receipts", {}),
                           ("unresolved_file_conflicts", ["A.lean"]),
                           ("unsafe_protected_conflicts", ["A.lean"])]:
            with self.subTest(field=key):
                old = self.report[key]
                self.report[key] = value
                self.assertRaises(ValueError, self.run_check)
                self.report[key] = old

    def test_mislabeled_change(self):
        self.report["protected_receipts"]["A.lean"]["after"] = "different"
        self.assertRaises(ValueError, self.run_check)

    def test_typo(self):
        self.plan["repair"] = self.plan.pop("repairs")
        self.assertRaises(ValueError, self.run_check)


if __name__ == "__main__":
    unittest.main()
