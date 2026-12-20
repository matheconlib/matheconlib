"""Exercise the import helper's exit handling without a Lean installation."""

import os
from pathlib import Path
import subprocess
import tempfile
import textwrap
import unittest


HELPER = Path(__file__).resolve().parents[1] / "update-imports.sh"
LIBS = ("MathEconLib", "MathEconLibTest")
LAKE = r'''#!/usr/bin/env python3
import os
from pathlib import Path
import sys

args = sys.argv[1:]
lib = args[args.index("--lib") + 1]
check = "--check" in args
assert args == ["exe", "mk_all", "--lib", lib, "--git"] + (["--check"] if check else [])
with Path("calls").open("a") as log:
    log.write(lib + (" check\n" if check else " generate\n"))
mode = os.environ.get("TEST_MODE", "normal")
target = Path(lib + ".lean")
expected = "import " + lib + ".Example\n"
if mode == "error1" and not check:
    sys.exit(1)
if mode == "error2" and not check:
    sys.exit(2)
if mode == "error_after_write" and not check:
    target.write_text(expected)
    sys.exit(2)
if mode == "bad_write" and not check:
    target.write_text("invalid\n")
    sys.exit(1)
if mode == "check_error" and check:
    sys.exit(2)
if mode == "second_error" and lib == "MathEconLibTest" and not check:
    sys.exit(1)
stale = not target.exists() or target.read_bytes() != expected.encode()
if stale and not check:
    target.write_bytes(expected.encode())
sys.exit(int(stale))
'''


class UpdateImportsTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)
        self.bin = self.root / "bin"
        self.bin.mkdir()
        lake = self.bin / "lake"
        lake.write_text(LAKE)
        lake.chmod(0o755)
        self.env = dict(os.environ, PATH=str(self.bin) + os.pathsep + os.environ["PATH"])
        for lib in LIBS:
            (self.root / (lib + ".lean")).write_text(self.expected(lib))

    @staticmethod
    def expected(lib):
        return "import " + lib + ".Example\n"

    def run_helper(self, *args, mode="normal"):
        return subprocess.run(
            ["bash", str(HELPER), *args], cwd=self.root,
            env=dict(self.env, TEST_MODE=mode), text=True, capture_output=True,
        )

    def calls(self):
        log = self.root / "calls"
        return log.read_text().splitlines() if log.exists() else []

    def assert_verified(self):
        self.assertEqual(self.calls(), [
            "MathEconLib generate", "MathEconLibTest generate",
            "MathEconLib check", "MathEconLibTest check",
        ])
        for lib in LIBS:
            self.assertEqual((self.root / (lib + ".lean")).read_text(), self.expected(lib))

    def test_unchanged(self):
        result = self.run_helper()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assert_verified()

    def test_stale_library_and_test_lists(self):
        for stale in [("MathEconLib",), ("MathEconLibTest",), LIBS]:
            with self.subTest(stale=stale):
                (self.root / "calls").unlink(missing_ok=True)
                for lib in stale:
                    (self.root / (lib + ".lean")).write_text("stale\n")
                result = self.run_helper()
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assert_verified()

    def test_missing_lists(self):
        for lib in LIBS:
            (self.root / (lib + ".lean")).unlink()
        result = self.run_helper()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assert_verified()

    def test_eol_only_updates_with_autocrlf(self):
        subprocess.run(["git", "config", "core.autocrlf", "true"], cwd=self.root, check=True)
        (self.root / ".gitattributes").write_text("*.lean text\n")
        before = {}
        for lib in LIBS:
            path = self.root / (lib + ".lean")
            path.write_bytes(self.expected(lib).replace("\n", "\r\n").encode())
            before[lib] = subprocess.check_output(
                ["git", "hash-object", str(path)], cwd=self.root,
            )

        result = self.run_helper()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assert_verified()
        for lib in LIBS:
            path = self.root / (lib + ".lean")
            self.assertEqual(path.read_bytes(), self.expected(lib).encode())
            # Git's normalized hash cannot detect this real byte-level update.
            self.assertEqual(before[lib], subprocess.check_output(
                ["git", "hash-object", str(path)], cwd=self.root,
            ))

    def test_exit_one_without_change_is_an_error(self):
        result = self.run_helper(mode="error1")
        self.assertEqual(result.returncode, 1)
        self.assertIn("without updating", result.stderr)
        self.assertEqual(self.calls(), ["MathEconLib generate"])

    def test_other_generation_errors_are_preserved(self):
        for mode in ["error2", "error_after_write"]:
            with self.subTest(mode=mode):
                (self.root / "calls").unlink(missing_ok=True)
                result = self.run_helper(mode=mode)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(self.calls(), ["MathEconLib generate"])

    def test_second_generation_error_stops_before_verification(self):
        result = self.run_helper(mode="second_error")
        self.assertEqual(result.returncode, 1)
        self.assertEqual(self.calls(), ["MathEconLib generate", "MathEconLibTest generate"])

    def test_verification_rejects_invalid_generated_content(self):
        result = self.run_helper(mode="bad_write")
        self.assertEqual(result.returncode, 1)
        self.assertEqual(self.calls(), [
            "MathEconLib generate", "MathEconLibTest generate", "MathEconLib check",
        ])

    def test_verification_errors_are_preserved(self):
        result = self.run_helper(mode="check_error")
        self.assertEqual(result.returncode, 2)

    def test_check_only_does_not_write(self):
        result = self.run_helper("--check")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.calls(), ["MathEconLib check", "MathEconLibTest check"])
        (self.root / "MathEconLibTest.lean").write_text("stale\n")
        result = self.run_helper("--check")
        self.assertEqual(result.returncode, 1)
        self.assertEqual((self.root / "MathEconLibTest.lean").read_text(), "stale\n")

    def test_invalid_arguments(self):
        for args in [("--unknown",), ("--check", "extra")]:
            with self.subTest(args=args):
                self.assertEqual(self.run_helper(*args).returncode, 2)
        self.assertEqual(self.calls(), [])


class ProtectedBranchImportsTest(unittest.TestCase):
    def test_only_unprotected_same_repository_heads_receive_convenience_commits(self):
        workflow = (HELPER.parents[1] / ".github/workflows/lean_action_ci.yaml").read_text()
        self.assertEqual(workflow.count("if: steps.head_branch.outputs.protected == 'false'"), 2)
        self.assertIn("if: steps.head_branch.outputs.protected != 'false'", workflow)
        step = workflow.split("        id: head_branch\n", 1)[1].split("        run: |\n", 1)[1]
        guard = textwrap.dedent(step.split("\n      - name:", 1)[0])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            gh = root / "gh"
            gh.write_text('''#!/usr/bin/env python3
import os, sys
assert sys.argv[1:] == ["api", "repos/o/r/branches/codex%2Fshared%2Ffixture", "--jq", ".protected"]
if os.environ["TEST_PROTECTION"] == "fail":
    sys.exit(1)
print(os.environ["TEST_PROTECTION"])
''')
            gh.chmod(0o755)
            output = root / "output"
            for protection in ("true", "false", "fail", "unexpected"):
                with self.subTest(protection=protection):
                    output.unlink(missing_ok=True)
                    env = dict(os.environ, PATH=str(root) + os.pathsep + os.environ["PATH"],
                               GITHUB_REPOSITORY="o/r", HEAD_REF="codex/shared/fixture",
                               GITHUB_OUTPUT=str(output), TEST_PROTECTION=protection)
                    result = subprocess.run(["bash", "-c", guard], env=env, capture_output=True, text=True)
                    if protection in ("true", "false"):
                        self.assertEqual(result.returncode, 0, result.stderr)
                        self.assertEqual(output.read_text(), f"protected={protection}\n")
                    else:
                        self.assertNotEqual(result.returncode, 0)
                        self.assertFalse(output.exists())


if __name__ == "__main__":
    unittest.main()
