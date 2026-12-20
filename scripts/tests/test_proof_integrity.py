"""Compile real Lean fixtures and check that proof-integrity failures produce a nonzero exit."""

import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[2]
DRIVER = ROOT / "scripts/check-proof-integrity.py"
FIXTURES = Path(__file__).with_name("fixtures") / "proof_integrity"
spec = importlib.util.spec_from_file_location("proof_integrity", DRIVER)
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)


class CheckerCommandTest(unittest.TestCase):
    def test_capture_linux_child_environment(self):
        output = b"LEAN=/toolchain/bin/lean\0EMPTY=\0MULTILINE=a=b\nc\0"
        with (patch.object(driver.sys, "platform", "linux"),
              patch.object(driver.subprocess, "check_output", return_value=output) as child):
            env = driver.capture_lake_env(ROOT, env={"LEAN_CC": "old-cc"})
        self.assertEqual(env, {"LEAN": "/toolchain/bin/lean", "EMPTY": "", "MULTILINE": "a=b\nc"})
        self.assertNotIn("LEAN_CC", env)
        child.assert_called_once_with(["lake", "env", "/usr/bin/env", "-0"],
                                      cwd=ROOT, env={"LEAN_CC": "old-cc"})

    def test_capture_non_linux_child_environment(self):
        expected = {"LEAN": "lean", "EMPTY": "", "MULTILINE": "a=b\nc"}
        for system in ("darwin", "win32"):
            with (self.subTest(system=system), patch.object(driver.sys, "platform", system),
                  patch.object(driver.subprocess, "check_output",
                               return_value=json.dumps(expected).encode()) as child):
                self.assertEqual(driver.capture_lake_env(ROOT, env={}), expected)
                self.assertEqual(child.call_count, 1)
                self.assertEqual(child.call_args.args[0][:3], ["lake", "env", sys.executable])

    def test_macos_capture_undoes_python_locale_coercion(self):
        output = b'{"LEAN": "lean", "LC_CTYPE": "C.UTF-8"}'
        with (patch.object(driver.sys, "platform", "darwin"),
              patch.object(driver.subprocess, "check_output", return_value=output)):
            for locale in ({}, {"LC_CTYPE": ""}, {"LC_CTYPE": "C"}):
                with self.subTest(locale=locale):
                    env = driver.capture_lake_env(ROOT, env=locale)
                    self.assertEqual(env, {"LEAN": "lean", **locale})

    def test_linux_build_exports_symbols_and_uses_captured_environment(self):
        env = {"LEAN": str(ROOT / "bin/lean"), "LEAN_SYSROOT": str(ROOT)}
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            with (patch.object(driver.sys, "platform", "linux"),
                  patch.object(driver.subprocess, "run") as run):
                self.assertEqual(driver.checker_command(ROOT, work, env), [str(work / "checker")])
            self.assertEqual(run.call_count, 2)
            for call in run.call_args_list:
                self.assertEqual(call.kwargs, {"cwd": ROOT, "env": env, "check": True})
            generate, link = [call.args[0] for call in run.call_args_list]
            self.assertEqual(generate[0], env["LEAN"])
            self.assertIn(str(work / "checker.c"), generate)
            self.assertEqual(link[0], str(ROOT / "bin/leanc"))
            self.assertIn("-rdynamic", link)
            self.assertIn(f"-Wl,-rpath,{ROOT / 'lib' / 'lean'}", link)

    def test_non_linux_keeps_interpreter(self):
        for system in ("darwin", "win32"):
            with (self.subTest(system=system), patch.object(driver.sys, "platform", system),
                  patch.object(driver.subprocess, "run") as run):
                self.assertEqual(driver.checker_command(ROOT, ROOT, {"LEAN": "lean"}),
                                 ["lean", "--run", str(driver.BACKEND)])
                run.assert_not_called()

    def test_build_failure_is_an_error_not_an_interpreter_fallback(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Fixture.lean").write_text("example : True := True.intro\n")
            (root / "lean-toolchain").write_text("test-toolchain\n")
            env = {"LEAN": "lean", "LEAN_SYSROOT": directory}
            for failing_command in ("lean", "leanc"):
                commands = []

                def run(command, *args, **kwargs):
                    commands.append(command)
                    if command[0] == failing_command:
                        raise subprocess.CalledProcessError(1, command)
                    return subprocess.CompletedProcess(command, 0, stdout="revision\n")

                with (self.subTest(command=failing_command),
                      patch.object(driver.sys, "platform", "linux"),
                      patch.object(driver, "capture_lake_env", return_value=env),
                      patch.object(driver.subprocess, "run", side_effect=run)):
                    report_path = root / "report.json"
                    self.assertEqual(driver.run(root, report_path, audit_only=True), 1)
                    report = json.loads(report_path.read_text())
                    self.assertEqual((report["status"], report["stage"]), ("error", "audit"))
                    self.assertIn(failing_command, report["error"])
                    self.assertFalse(any("--run" in command or "--source" in command
                                         for command in commands))

    def test_environment_and_checker_reused_for_workers_and_cache(self):
        # Exercise the driver orchestration without a Lean installation.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            backend = root / "CheckProofIntegrity.lean"
            backend.write_text("")
            for name in ("One", "Two"):
                (root / (name + ".lean")).write_text("example : True := True.intro\n")
            for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                (root / name).write_text("fixture\n")
            env = {"LEAN": "lean", "LEAN_GITHASH": "fixture", "EMPTY": ""}
            checker = ["checker"]
            calls = []

            def run(command, *args, **kwargs):
                if command[0] == "git":
                    return subprocess.CompletedProcess(command, 0, stdout="revision\n")
                self.assertEqual(command[0], checker[0])
                self.assertIs(kwargs["env"], env)
                self.assertEqual(kwargs["cwd"], root)
                calls.append(command)
                if command[1] == "--source":
                    _, _, path, source, module = command
                    result = {"status": "passed", "source": source, "module": module,
                              "declarations_checked": 1, "violations": []}
                else:
                    path = command[1]
                    result = {"status": "passed", "modules": command[2:],
                              "declarations_checked": 2, "violations": []}
                Path(path).write_text(json.dumps(result))
                return subprocess.CompletedProcess(command, 0)

            def check_output(command, *args, **kwargs):
                if command[0] == "git":
                    return b""
                self.assertEqual(command[:2], ["lean", "--src-deps"])
                self.assertIs(kwargs["env"], env)
                return ""

            report_path, source_cache = root / "report.json", root / "cache.json"
            with (patch.object(driver, "BACKEND", backend),
                  patch.object(driver, "capture_lake_env", return_value=env) as capture,
                  patch.object(driver, "checker_command", return_value=checker) as prepare,
                  patch.object(driver.subprocess, "run", side_effect=run),
                  patch.object(driver.subprocess, "check_output", side_effect=check_output)):
                self.assertEqual(driver.run(root, report_path, jobs=3, source_cache=source_cache,
                                            audit_only=True), 0)
                cold = report_path.read_bytes()
                self.assertEqual(len(calls), 3)
                self.assertEqual(sum("--source" in c for c in calls), 2)
                capture.assert_called_once_with(root)
                prepare.assert_called_once()
                calls.clear()
                self.assertEqual(driver.run(root, report_path, jobs=3, source_cache=source_cache,
                                            audit_only=True), 0)
                self.assertEqual(report_path.read_bytes(), cold)
                self.assertEqual(len(calls), 1)
                self.assertEqual(capture.call_count, 2)
                self.assertEqual(prepare.call_count, 2)


class CompiledProofIntegrityTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        parent = ROOT / ".lake" / "build"
        parent.mkdir(parents=True, exist_ok=True)
        temp = tempfile.TemporaryDirectory(prefix="proof-integrity-tests-", dir=parent)
        cls.addClassCleanup(temp.cleanup)
        # A stable search path lets every fixture use the same Lake environment.
        cls.work = Path(temp.name) / "fixtures"
        env = dict(os.environ)
        env["LEAN_PATH"] = str(cls.work) + os.pathsep + env.get("LEAN_PATH", "")
        cls.env = driver.capture_lake_env(ROOT, env=env)
        cls.checker = driver.checker_command(ROOT, Path(temp.name), cls.env)

    def setUp(self):
        self.work.mkdir()
        self.addCleanup(shutil.rmtree, self.work)

    def compile_fixture(self, name):
        path = self.work / (name + ".lean")
        path.write_text((FIXTURES / (name + ".lean.txt")).read_text())
        result = subprocess.run(
            [self.env["LEAN"], "-R", str(self.work), "-o",
             str(path.with_suffix(".olean")), str(path)],
            cwd=ROOT, env=self.env, capture_output=True, text=True, timeout=90,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def audit(self, *modules):
        path = self.work / "report.json"
        result = subprocess.run(
            [*self.checker, str(path), *modules],
            cwd=ROOT, env=self.env, capture_output=True, text=True, timeout=90,
        )
        self.assertTrue(path.exists(), result.stdout + result.stderr)
        return result, json.loads(path.read_text())

    def assert_rejected(self, name, axiom):
        self.compile_fixture(name)
        result, report = self.audit(name)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertEqual(report["status"], "failed")
        self.assertGreater(report["declarations_checked"], 0)
        self.assertTrue(any(axiom in v["axiom"] for v in report["violations"]), report)

    def test_standard_axioms_are_allowed_and_comments_are_harmless(self):
        self.compile_fixture("Good")
        result, report = self.audit("Good")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(report["status"], "passed")
        self.assertEqual(set(report["axioms"]), {"propext", "Classical.choice", "Quot.sound"})
        self.assertEqual(report["violations"], [])

    def test_sorry_is_caught_even_when_warnings_are_not_errors(self):
        self.assert_rejected("Sorry", "sorryAx")

    def test_admit_is_caught(self):
        self.assert_rejected("Admit", "sorryAx")

    def test_unused_axiom_is_caught_in_an_unexpected_namespace(self):
        self.assert_rejected("UnusedAxiom", "UnexpectedNamespace.unused")

    def test_private_unused_axiom_is_caught(self):
        self.assert_rejected("PrivateAxiom", "hiddenAssumption")

    def test_sorry_in_an_imported_dependency_is_caught(self):
        self.compile_fixture("BadDependency")
        self.compile_fixture("Dependent")
        result, report = self.audit("Dependent")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertTrue(any(
            v["axiom"] == "sorryAx" and v["module"] == "Dependent"
            for v in report["violations"]
        ), report)

    def test_imported_custom_axiom_is_caught(self):
        self.compile_fixture("CustomDependency")
        self.compile_fixture("DependentAxiom")
        result, report = self.audit("DependentAxiom")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertTrue(any(
            "importedAssumption" in v["axiom"] and v["module"] == "DependentAxiom"
            for v in report["violations"]
        ), report)

    def test_missing_compiled_module_fails(self):
        result = subprocess.run(
            [*self.checker, str(self.work / "missing.json"),
             "ThisModuleDoesNotExist"],
            cwd=ROOT, env=self.env, capture_output=True, text=True, timeout=90,
        )
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)


class SourceInventoryTest(unittest.TestCase):
    def test_anonymous_proofs_and_interpolated_expressions_are_checked(self):
        for token in ("sorry", "admit", "native_decide"):
            with self.subTest(token=token):
                source = "set_option warningAsError false\nexample : True := by " + token
                self.assertEqual(driver.proof_holes(source), [{"token": token, "line": 2}])
        self.assertEqual(driver.proof_holes('def s := s!"value {(by sorry : Nat)}"'),
                         [{"token": "sorry", "line": 1}])

    def test_comments_strings_and_longer_identifiers_are_not_proof_holes(self):
        source = '''-- sorry
/- admit /- native_decide -/ sorry -/
def text := "sorry, admit, native_decide and \\"quotes\\""
def raw := r###"sorry " admit native_decide"###
def «sorry» := '"'
def sorryName := text
def admit' := text
def native_decide? := text
def interpolated := s!"sorry {1} admit"
'''
        self.assertEqual(driver.proof_holes(source), [])

    def test_orphan_test_and_example_sources_are_included(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for relative in ["MathEconLib.lean", "MathEconLib/Unimported.lean",
                             "MathEconLibTest/Unimported.lean", "MathEconLibExamples/Unused.lean",
                             "ApiStability.lean", ".lake/packages/Dependency.lean",
                             "scripts/tests/fixtures/Incomplete.lean.txt",
                             "scripts/tests/fixtures/docs-e2e/Fixture/Holes.lean"]:
                path = root / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("")
            found = {p.as_posix() for p in driver.discover_sources(root)}
            self.assertEqual(found, {"MathEconLib.lean", "MathEconLib/Unimported.lean",
                                    "MathEconLibTest/Unimported.lean",
                                    "MathEconLibExamples/Unused.lean", "ApiStability.lean"})

    def test_no_sources_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            with self.assertRaisesRegex(ValueError, "No project Lean sources"):
                driver.discover_sources(Path(directory))

    def test_cache_inputs_track_changes_to_non_lean_files(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            data = root / "data.txt"
            source = root / "Fixture.lean"
            data.write_text("old data")
            source.write_text("example : True := True.intro\n")
            subprocess.run(["git", "init", "--quiet"], cwd=root, check=True)
            subprocess.run(["git", "add", "data.txt", "Fixture.lean"], cwd=root, check=True)
            initial = driver.tracked_audit_inputs(root)
            self.assertEqual([name for name, _ in initial], ["data.txt"])
            source.write_text("example : True := by trivial\n")
            self.assertEqual(driver.tracked_audit_inputs(root), initial)
            data.write_text("new data")
            self.assertNotEqual(driver.tracked_audit_inputs(root), initial)

    def test_cache_inputs_track_symlink_destination_and_contents(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in ("first.txt", "second.txt"):
                (root / name).write_text("same contents")
            fixture = root / "fixture"
            fixture.mkdir()
            link = fixture / "data.txt"
            link.symlink_to("../first.txt")
            subprocess.run(["git", "init", "--quiet"], cwd=root, check=True)
            subprocess.run(["git", "add", "."], cwd=root, check=True)
            initial = dict(driver.tracked_audit_inputs(root))["fixture/data.txt"]
            link.unlink()
            link.symlink_to("../second.txt")
            retargeted = dict(driver.tracked_audit_inputs(root))["fixture/data.txt"]
            self.assertNotEqual(retargeted, initial)
            (root / "second.txt").write_text("new contents")
            self.assertNotEqual(dict(driver.tracked_audit_inputs(root))["fixture/data.txt"], retargeted)

    def test_cache_inputs_reject_symlinks_to_untracked_or_missing_files(self):
        with tempfile.TemporaryDirectory() as directory:
            parent = Path(directory)
            root = parent / "repo"
            root.mkdir()
            (parent / "outside.txt").write_text("outside")
            (root / "untracked.txt").write_text("untracked")
            link = root / "link.txt"
            subprocess.run(["git", "init", "--quiet"], cwd=root, check=True)
            link.symlink_to("untracked.txt")
            subprocess.run(["git", "add", "link.txt"], cwd=root, check=True)
            for target in ("untracked.txt", "../outside.txt", "missing.txt", "link.txt"):
                with self.subTest(target=target):
                    link.unlink()
                    link.symlink_to(target)
                    with self.assertRaisesRegex(ValueError, "cannot fingerprint tracked input link.txt"):
                        driver.tracked_audit_inputs(root)


class DriverIntegrationTest(unittest.TestCase):
    def setUp(self):
        parent = ROOT / ".lake/build"
        parent.mkdir(parents=True, exist_ok=True)
        self.temp = tempfile.TemporaryDirectory(prefix="proof-integrity-project-", dir=parent)
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        (self.root / "lean-toolchain").write_text((ROOT / "lean-toolchain").read_text())
        (self.root / "lakefile.toml").write_text(
            'name = "fixture"\n[[lean_lib]]\nname = "Fixture"\n')
        (self.root / "Fixture.lean").write_text("module\npublic import Init\n")
        (self.root / "Fixture").mkdir()

    def check(self, source, expected_exit=1, *, jobs=None):
        # Deliberately absent from Fixture.lean's imports and Lake's default targets.
        (self.root / "Fixture/Orphan.lean").write_text(source)
        report = self.root / "report.json"
        report.unlink(missing_ok=True)
        command = [sys.executable, str(DRIVER), "--root", str(self.root), "--report", str(report)]
        if jobs is not None:
            command.extend(["--jobs", str(jobs)])
        result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, expected_exit, result.stdout + result.stderr)
        self.assertTrue(report.exists(), result.stdout + result.stderr)
        return json.loads(report.read_text())

    def check_compiled_fixture(self, name, expected_exit=1, *, jobs=None):
        source = (FIXTURES / (name + ".lean.txt")).read_text()
        (self.root / "Fixture/Orphan.lean").write_text(source)
        built = subprocess.run(
            ["lake", "--rehash", "--no-ansi", "build", "Fixture.Orphan"],
            cwd=self.root, capture_output=True, text=True, timeout=90,
        )
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        return self.check(source, expected_exit, jobs=jobs)

    def test_c_locale_does_not_introduce_lc_ctype_during_audit(self):
        source = (
            'import Lean\n'
            'run_cmd do\n'
            '  if (← IO.getEnv "LC_CTYPE").isSome then\n'
            '    throwError "unexpected LC_CTYPE"\n'
            'example : True := True.intro\n')
        with patch.dict(os.environ, LANG="C", PYTHONCOERCECLOCALE="0"):
            os.environ.pop("LC_ALL", None)
            os.environ.pop("LC_CTYPE", None)
            report = self.check(source, expected_exit=0)
        self.assertEqual(report["status"], "passed")
        self.assertIn("Fixture/Orphan.lean", report["elaboration_sources"])

    def test_parallel_reports_match_default(self):
        for fixture, expected_exit in (("CompleteInterpolations", 0), ("MacroHole", 1)):
            with self.subTest(fixture=fixture):
                serial = self.check_compiled_fixture(fixture, expected_exit)
                parallel = self.check_compiled_fixture(fixture, expected_exit, jobs=2)
                self.assertEqual(serial, parallel)
                self.assertEqual(serial["stage"], "complete")
                self.assertEqual(set(serial["elaboration_sources"]), {"Fixture.lean", "Fixture/Orphan.lean"})

    def test_ci_build_covers_default_facets_and_orphan_sources(self):
        (self.root / "lakefile.toml").write_text(
            'name = "fixture"\ndefaultTargets = ["Fixture"]\n'
            '[[lean_lib]]\nname = "Fixture"\ndefaultFacets = ["static"]\n'
            'libName = "fixture_defaults"\n')
        orphan = self.root / "Fixture/Orphan.lean"
        orphan.write_text("module\npublic import Init\nexample : True := True.intro\n")
        command = [sys.executable, str(DRIVER), "--root", str(self.root)]
        built = subprocess.run([*command, "--build-only"], cwd=ROOT,
                               capture_output=True, text=True, timeout=120)
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        self.assertTrue(any((self.root / ".lake/build/lib").glob("*fixture_defaults.a")),
                        built.stdout)
        self.assertTrue((self.root / ".lake/build/lib/lean/Fixture/Orphan.olean").is_file(),
                        built.stdout)

        report_path = self.root / "report.json"
        audited = subprocess.run([*command, "--audit-only", "--report", str(report_path)],
                                 cwd=ROOT, capture_output=True, text=True, timeout=120)
        self.assertEqual(audited.returncode, 0, audited.stdout + audited.stderr)
        self.assertNotIn("Build completed", audited.stdout + audited.stderr)
        report = json.loads(report_path.read_text())
        self.assertEqual(report["status"], "passed")
        self.assertIn("Fixture/Orphan.lean", report["elaboration_sources"])

        orphan.write_text("module\npublic import Init\ntheorem broken : True := 0\n")
        broken = subprocess.run([*command, "--build-only"], cwd=ROOT,
                                capture_output=True, text=True, timeout=120)
        self.assertNotEqual(broken.returncode, 0, broken.stdout + broken.stderr)
        self.assertIn("Fixture/Orphan.lean", broken.stdout + broken.stderr)

    def test_source_cache_invalidates_transitive_macro_imports(self):
        (self.root / "Fixture/Orphan.lean").write_text(
            'import Fixture.Bridge\nset_option warningAsError false\n'
            'set_option warn.«sorry» false\nexample : True := importedProof\n')
        (self.root / "Fixture/Bridge.lean").write_text('import Fixture.Proofs\n')
        proofs = self.root / "Fixture/Proofs.lean"
        proofs.write_text('import Lean\nmacro "importedProof" : term => `(True.intro)\n')
        report = self.root / "report.json"
        source_cache = self.root / "cache.json"
        command = [sys.executable, str(DRIVER), "--root", str(self.root), "--report", str(report),
                   "--jobs", "2"]

        def check(exit_code, hits=None, image_version="seed"):
            args = command if hits is None else [*command, "--source-cache", str(source_cache)]
            env = os.environ | {"ImageVersion": image_version}
            result = subprocess.run(args, cwd=ROOT, env=env, capture_output=True, text=True, timeout=120)
            self.assertEqual(result.returncode, exit_code, result.stdout + result.stderr)
            if hits is not None:
                self.assertIn(f"Source audit cache: {hits} hits, {4 - hits} misses.", result.stdout)
            return report.read_bytes()

        cold = check(0, hits=0)
        self.assertEqual(check(0, hits=4, image_version="restore"), cold)
        previous_cache = source_cache.read_bytes()
        proofs.write_text(
            'import Lean\nopen Lean in\nmacro "importedProof" : term =>\n'
            '  pure ⟨.node .none (Name.str `Lean.Parser.Term ("so" ++ "rry"))\n'
            '    #[.atom .none ("so" ++ "rry")]⟩\n')
        rejected = check(1, hits=1)
        self.assertEqual(rejected, check(1))
        self.assertEqual(previous_cache, source_cache.read_bytes())
        self.assertTrue(any(
            violation["source"] == "Fixture/Orphan.lean" and violation["axiom"] == "sorryAx"
            for violation in json.loads(rejected)["elaboration_violations"]
        ))

    def test_parallel_worker_failures_leave_an_error_report(self):
        source = "Fixture/Orphan.lean"
        (self.root / source).write_text("module\npublic import Init\nexample : True := True.intro\n")
        good_report = {
            "source": source, "module": "Fixture.Orphan", "status": "passed",
            "declarations_checked": 1, "violations": [],
        }
        run = subprocess.run
        for payload, exit_code, message in (
            (None, 0, "did not write a source audit report"),
            (good_report, 2, "inconsistent result"),
            ({**good_report, "declarations_checked": -1}, 0, "invalid report"),
        ):
            with self.subTest(message=message):
                def run_with_fault(command, *args, **kwargs):
                    if "--source" not in command or command[-2] != source:
                        return run(command, *args, **kwargs)
                    if payload is not None:
                        source_report = Path(command[command.index("--source") + 1])
                        source_report.write_text(json.dumps(payload))
                    return subprocess.CompletedProcess(command, exit_code)

                report = self.root / "report.json"
                with patch.object(driver.subprocess, "run", side_effect=run_with_fault):
                    self.assertEqual(driver.run(self.root, report, jobs=2), 1)
                result = json.loads(report.read_text())
                self.assertEqual((result["status"], result["stage"]), ("error", "elaboration"))
                self.assertIn(message, result["error"])
                self.assertNotIn(source, result["elaboration_sources"])

    def test_separated_interpolations_with_suppressed_sorry_warnings_are_rejected(self):
        for name in ("SpacedInterpolation", "CommentInterpolation", "NewlineInterpolation"):
            with self.subTest(fixture=name):
                report = self.check_compiled_fixture(name)
                self.assertEqual(report["source_violations"], [])
                self.assertEqual(report["status"], "failed")
                self.assertTrue(any(v["axiom"] == "sorryAx"
                                    for v in report["elaboration_violations"]), report)

    def test_trace_interpolation_without_a_bang_is_rejected(self):
        report = self.check_compiled_fixture("TraceInterpolation")
        self.assertEqual(report["source_violations"], [])
        self.assertEqual(report["status"], "failed")
        self.assertTrue(any(v["axiom"] == "sorryAx"
                            for v in report["elaboration_violations"]), report)

    def test_macro_generated_anonymous_hole_is_rejected(self):
        report = self.check_compiled_fixture("MacroHole")
        self.assertEqual(report["source_violations"], [])
        self.assertEqual(report["status"], "failed")
        self.assertTrue(any(v["axiom"] == "sorryAx"
                            for v in report["elaboration_violations"]), report)

    def test_later_example_in_one_macro_command_is_also_audited(self):
        report = self.check_compiled_fixture("RepeatedExamples")
        self.assertEqual(report["source_violations"], [])
        self.assertEqual(report["status"], "failed")
        self.assertTrue(any(v["axiom"] == "sorryAx"
                            for v in report["elaboration_violations"]), report)

    def test_completed_examples_and_literal_proof_words_are_allowed(self):
        report = self.check_compiled_fixture("CompleteInterpolations", expected_exit=0)
        self.assertEqual(report["status"], "passed")
        self.assertEqual(report["elaboration_violations"], [])
        self.assertGreater(report["elaboration_declarations_checked"], 0)

    def test_evaluation_commands_are_not_treated_as_proof_axioms(self):
        report = self.check_compiled_fixture("Evaluation", expected_exit=0)
        self.assertEqual(report["status"], "passed")
        self.assertEqual(report["elaboration_violations"], [])
        self.assertGreater(report["elaboration_declarations_checked"], 0)

    def test_unused_axiom_in_an_unimported_file_is_built_and_rejected(self):
        report = self.check("module\npublic import Init\npublic axiom unused : False\n")
        self.assertEqual(report["stage"], "complete", report)
        self.assertEqual(report["status"], "failed")
        self.assertIn("Fixture/Orphan.lean", report["sources"])
        self.assertTrue(any(v["axiom"] == "unused" for v in report["violations"]), report)

    def test_anonymous_sorry_is_rejected(self):
        report = self.check("module\npublic import Init\nset_option warningAsError false\n"
                            "example : False := by sorry\n")
        self.assertEqual(report["status"], "failed")
        self.assertEqual(report["source_violations"],
                         [{"source": "Fixture/Orphan.lean", "line": 4, "token": "sorry"}])

    def test_build_errors_fail_and_leave_a_report(self):
        report = self.check("module\npublic import Init\ntheorem broken : True := 0\n")
        self.assertEqual(report["status"], "error")
        self.assertEqual(report["stage"], "build")


if __name__ == "__main__":
    unittest.main(verbosity=2)
