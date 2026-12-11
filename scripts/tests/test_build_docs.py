"""Documentation workspace, snapshot, and cache contracts without Lean."""

import importlib.util
import json
from pathlib import Path
import sqlite3
import shutil
import tempfile
import unittest
from unittest.mock import patch


SPEC = importlib.util.spec_from_file_location("build_docs", Path(__file__).resolve().parents[1] / "build_docs.py")
docs = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(docs)


DOCGEN_REV = "c" * 40


def database(path, names=("Mathlib.Base", "MathEconLib", "MathEconLib.A")):
    path.parent.mkdir(parents=True, exist_ok=True)
    with sqlite3.connect(path) as conn:
        conn.executescript("""
            CREATE TABLE IF NOT EXISTS modules (name TEXT PRIMARY KEY);
            CREATE TABLE IF NOT EXISTS name_info (
                module_name TEXT REFERENCES modules(name) ON DELETE CASCADE, name TEXT);
            CREATE TABLE IF NOT EXISTS schema_meta (key TEXT PRIMARY KEY, value TEXT);
        """)
        for name in names:
            conn.execute("INSERT OR IGNORE INTO modules VALUES (?)", (name,))
            conn.execute("INSERT INTO name_info VALUES (?, ?)", (name, name + ".value"))
        conn.execute("INSERT OR REPLACE INTO schema_meta VALUES ('ddl_hash', 'fixture')")


class DocumentationTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name)
        self.repo = self.base / "repo"
        self.repo.mkdir()
        (self.repo / "lean-toolchain").write_text("leanprover/lean4:v4.28.0\n")
        self.root_manifest = {"name": "matheconlib", "packages": [
            {"name": "mathlib", "type": "git", "url": "https://example.org/mathlib", "rev": "a" * 40},
        ]}
        (self.repo / "lake-manifest.json").write_text(json.dumps(self.root_manifest))
        (self.repo / "MathEconLib").mkdir()
        (self.repo / "MathEconLib/A.lean").write_text("def value := 1\n")
        self.output = self.base / "output"
        self.cache = self.base / "cache"
        self.workspaces = []
        self.fail_build = False
        self.expect_restored_tool = False
        self.build_targets = []
        self.extra_dependency_batch = False
        self.reanalyze_dependency_batch = False
        self.extra_core_analysis = False

    def fake_lake(self, command, *, cwd, **kwargs):
        cwd = Path(cwd)
        self.assertEqual(kwargs["env"]["DOCGEN_BATCH"], "1")
        self.assertEqual(kwargs["env"]["DISABLE_EQUATIONS"], "1")
        if command[1] == "update":
            self.workspaces.append(cwd)
            config = (cwd / "lakefile.toml").read_text()
            self.assertIn(str(self.repo), config)
            self.assertIn(f'rev = "{DOCGEN_REV}"', config)
            for dependency in self.root_manifest["packages"]:
                self.assertIn(f'rev = "{dependency["rev"]}"', config)
            manifest = dict(self.root_manifest, packages=self.root_manifest["packages"] + [
                {"name": "«doc-gen4»", "type": "git", "url": docs.DOCGEN_URL, "rev": DOCGEN_REV},
            ])
            (cwd / "lake-manifest.json").write_text(json.dumps(manifest))
            package = self.repo / ".lake/packages/doc-gen4"
            package.mkdir(parents=True, exist_ok=True)
            (package / "lean-toolchain").write_text((self.repo / "lean-toolchain").read_text())
        elif command[1] == "translate-config":
            self.assertEqual(command[2:], ["lean"])
            (cwd / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage docbuild\n")
        elif command[1] == "build":
            self.build_targets.append(command[2:])
            if self.fail_build:
                raise docs.subprocess.CalledProcessError(1, command)
            tool_build = self.repo / ".lake/packages/doc-gen4/.lake/build"
            if self.expect_restored_tool:
                self.assertTrue((tool_build / "compiled-tool").is_file(), "Expected copied tool build before Lake builds")
                self.assertEqual((tool_build / "compiled-tool").read_text(), "cached tool")
            tool_build.mkdir(parents=True, exist_ok=True)
            (tool_build / "compiled-tool").write_text("cached tool")
            build = cwd / ".lake/build"
            data = build / "doc-data"
            if command[2:] == ["dependencyDocInfo"]:
                if not (data / "Mathlib--library.docInfoBatch.doc").exists():
                    database(build / "api-docs.db", names=("Mathlib.Base",))
                    data.mkdir(exist_ok=True)
                    (data / "Mathlib--library.docInfoBatch.doc").write_text("marker")
                    (data / "Mathlib--library.docInfoBatch.doc.trace").write_text("trace")
                    (data / "Mathlib--library.modules.txt").write_text("Mathlib.Base\n")
                if self.extra_dependency_batch:
                    database(build / "api-docs.db", names=("Batteries.Base",))
                    (data / "Batteries--library.docInfoBatch.doc").write_text("marker")
                    (data / "Batteries--library.modules.txt").write_text("Batteries.Base\n")
                if self.reanalyze_dependency_batch:
                    # An existing batch can rerun without changing its trace hash
                    # or module set. Force a distinct mtime without sleeping.
                    marker = data / "Mathlib--library.docInfoBatch.doc"
                    previous = marker.stat().st_mtime_ns
                    marker.write_text("marker")
                    docs.os.utime(marker, ns=(previous, previous + 1_000_000_000))
                return
            self.assertEqual(command[2:], ["MathEconLib:docs"])
            if self.extra_core_analysis:
                database(build / "api-docs.db", names=("Lean.Core",))
                (data / "core-Lean.doc").write_text("marker")
            database(build / "api-docs.db", names=("MathEconLib", "MathEconLib.A"))
            for name in ["MathEconLib--library.docInfoBatch.doc", "MathEconLib--library.docInfoBatch.doc.trace",
                         "MathEconLib--library.modules.txt", "MathEconLib--library.docs_built"]:
                (data / name).write_text("marker")
            html = build / "doc"
            html.mkdir(exist_ok=True)
            # Simulate Lake skipping bibPrepass when its cached JSON survives.
            if not (data / "references.json").exists():
                (data / "references.json").write_text("{}")
                (html / "references.bib").write_text("")
            if not (html / "references.bib").exists():
                raise ValueError("cached bibliography prepass omitted references.bib")
            (html / "index.html").write_text("<html>fixture</html>")
            (build / "doc-manifest.json").write_text("[]")
        else:
            self.fail(f"Unexpected command: {command}")

    def build(self, docgen_revision=None, github_output=None, tool_builds=None, cache=True):
        with patch.object(docs.shutil, "which", return_value="lake"), \
             patch.object(docs, "resolve_docgen", return_value=("v4.28.0-matheconlib.1", DOCGEN_REV)) as resolve, \
             patch.object(docs.subprocess, "run", side_effect=self.fake_lake), \
             patch.object(docs.subprocess, "check_output", return_value="b" * 40 + "\n"):
            if github_output is None:
                result = docs.build_docs(self.output, self.cache if cache else None, self.repo,
                                         docgen_revision=docgen_revision, tool_builds=tool_builds)
            else:
                argv = ["build_docs.py", "--output-dir", str(self.output),
                        "--project", str(self.repo), "--github-output", str(github_output)]
                if cache:
                    argv += ["--cache-dir", str(self.cache)]
                if tool_builds is not None:
                    argv += ["--tool-builds-dir", str(tool_builds)]
                if docgen_revision is not None:
                    argv += ["--docgen-revision", docgen_revision]
                with patch.object(docs.sys, "argv", argv):
                    result = docs.main()
        resolve.assert_called_with("v4.28.0", docgen_revision)
        return result

    def test_cli_tool_builds_and_cache_upload_signal(self):
        source = self.base / "external-tools"
        saved = source / "doc-gen4/compiled-tool"
        saved.parent.mkdir(parents=True)
        saved.write_text("cached tool")
        output = self.base / "github-output"

        # With a cold database cache, only the CLI-supplied tools can satisfy fake_lake.
        self.expect_restored_tool = True
        self.assertEqual(self.build(github_output=output, tool_builds=source), 0)
        self.assertEqual(output.read_text(), "cache_needs_upload=true\n")

    def test_cache_upload_signal_on_miss_and_unchanged_restore(self):
        output = self.base / "github-output"
        output.write_text("existing=value\n")
        self.assertEqual(self.build(github_output=output), 0)
        self.assertEqual(output.read_text(), "existing=value\ncache_needs_upload=true\n")
        # Simulate a fresh checkout of the tool packages on a warm CI run.
        shutil.rmtree(self.repo / ".lake/packages/doc-gen4")
        self.expect_restored_tool = True
        self.assertEqual(self.build(github_output=output), 0)
        self.assertEqual(output.read_text(), "existing=value\ncache_needs_upload=true\ncache_needs_upload=false\n")
        self.assertTrue((self.cache / "tool-builds/doc-gen4/compiled-tool").is_file())
        self.assertTrue((self.output / "doc/index.html").is_file())

    def test_cache_upload_signal_on_rejected_restore(self):
        self.build()
        output = self.base / "github-output"
        for path, contents in [("fingerprint.json", "{}"), ("build/api-docs.db", "not sqlite")]:
            with self.subTest(path=path):
                (self.cache / path).write_text(contents)
                self.assertEqual(self.build(github_output=output), 0)
                self.assertEqual(output.read_text(), "cache_needs_upload=true\n")
                output.unlink()
                # A rejected cache must have been replaced by a usable one.
                self.assertFalse(self.build())

    def test_cache_upload_signal_on_new_dependency_batch(self):
        self.build()
        output = self.base / "github-output"
        self.extra_dependency_batch = True
        self.assertEqual(self.build(github_output=output), 0)
        self.assertEqual(output.read_text(), "cache_needs_upload=true\n")
        with docs.closing(sqlite3.connect(self.cache / "build/api-docs.db")) as conn:
            self.assertIn(("Batteries.Base",), conn.execute("SELECT name FROM modules").fetchall())
        self.extra_dependency_batch = False
        self.assertFalse(self.build())

    def test_cache_upload_signal_on_reanalyzed_dependency_batch(self):
        self.build()
        self.reanalyze_dependency_batch = True
        output = self.base / "github-output"
        self.assertEqual(self.build(github_output=output), 0)
        self.assertEqual(output.read_text(), "cache_needs_upload=true\n")

    def test_cache_upload_signal_on_core_analysis_during_docs_build(self):
        self.build()
        self.extra_core_analysis = True
        output = self.base / "github-output"
        self.assertEqual(self.build(github_output=output), 0)
        self.assertEqual(output.read_text(), "cache_needs_upload=true\n")

    def test_failed_build_does_not_emit_cache_upload_signal(self):
        self.fail_build = True
        output = self.base / "github-output"
        self.assertEqual(self.build(github_output=output), 1)
        self.assertFalse(output.exists())

    def test_external_tool_builds_do_not_depend_on_database_restore(self):
        source = self.base / "external-tools"
        saved = source / "doc-gen4/compiled-tool"
        saved.parent.mkdir(parents=True)
        saved.write_text("cached tool")
        # This build has no database cache at all. The fake Lake update creates
        # the package, and the first build checks that copying has already happened.
        self.expect_restored_tool = True
        self.build(tool_builds=source, cache=False)
        self.assertFalse(self.cache.exists())
        self.assertEqual(saved.read_text(), "cached tool")

        # A rejected fingerprint must not prevent the external tool copy either.
        shutil.rmtree(self.repo / ".lake/packages/doc-gen4")
        self.cache.mkdir()
        (self.cache / "fingerprint.json").write_text("{}")
        self.build(tool_builds=source)
        self.assertEqual(saved.read_text(), "cached tool")

    def test_copy_tool_builds_preserves_package_sources_and_skips_missing_packages(self):
        source = self.base / "external-tools"
        for name in ("doc-gen4", "leansqlite", "unrelated"):
            (source / name).mkdir(parents=True)
            (source / name / "tool").write_text(name)
        package = self.repo / ".lake/packages/doc-gen4"
        package.mkdir(parents=True)
        (package / "source.lean").write_text("original source")
        docs.copy_tool_builds(source, self.repo)
        self.assertEqual((package / "source.lean").read_text(), "original source")
        self.assertEqual((package / ".lake/build/tool").read_text(), "doc-gen4")
        self.assertFalse((self.repo / ".lake/packages/leansqlite").exists())
        self.assertFalse((self.repo / ".lake/packages/unrelated").exists())
        docs.copy_tool_builds(self.base / "missing", self.repo)

    def test_external_tool_builds_are_copied_after_accepted_cache(self):
        self.build()
        (self.cache / "tool-builds/doc-gen4/compiled-tool").write_text("older tool")
        source = self.base / "external-tools/doc-gen4"
        source.mkdir(parents=True)
        (source / "compiled-tool").write_text("cached tool")
        shutil.rmtree(self.repo / ".lake/packages/doc-gen4")
        self.expect_restored_tool = True
        self.build(tool_builds=source.parent)
        self.assertEqual((source / "compiled-tool").read_text(), "cached tool")

    def test_export_cleanup_and_dependency_only_cache(self):
        self.build()
        self.assertTrue(all(not p.exists() for p in self.workspaces))
        self.assertFalse((self.repo / "docbuild").exists())
        info = docs.validate_database(self.output / "api-docs.db")
        self.assertEqual(info["modules"], ["MathEconLib", "MathEconLib.A"])
        metadata = json.loads((self.output / "metadata.json").read_text())
        self.assertEqual(metadata["docgen_release"], "v4.28.0-matheconlib.1")
        self.assertEqual(metadata["docgen_revision"], DOCGEN_REV)
        self.assertEqual(metadata["analysis_environment"], {"DOCGEN_BATCH": "1", "DISABLE_EQUATIONS": "1"})
        self.assertEqual(metadata["database_sha256"], docs.sha256(self.output / "api-docs.db"))
        self.assertEqual(metadata["archive_sha256"], docs.sha256(self.output / "api-docs.db.gz"))
        with docs.gzip.open(self.output / "api-docs.db.gz", "rb") as src:
            self.assertEqual(src.read(), (self.output / "api-docs.db").read_bytes())
        with sqlite3.connect(self.cache / "build/api-docs.db") as conn:
            self.assertEqual(conn.execute("SELECT name FROM modules").fetchall(), [("Mathlib.Base",)])
            self.assertEqual(conn.execute("SELECT module_name FROM name_info").fetchall(), [("Mathlib.Base",)])
        self.assertEqual(sorted(p.name for p in (self.cache / "build/doc-data").iterdir()),
                         ["Mathlib--library.docInfoBatch.doc", "Mathlib--library.docInfoBatch.doc.trace",
                          "Mathlib--library.modules.txt"])
        self.assertFalse((self.cache / "build/doc").exists())
        self.assertFalse((self.cache / "build/doc-data/references.json").exists())
        self.assertEqual((self.cache / "tool-builds/doc-gen4/compiled-tool").read_text(), "cached tool")
        shutil.rmtree(self.repo / ".lake/packages/doc-gen4")
        self.expect_restored_tool = True
        self.build()
        self.assertTrue(all(not p.exists() for p in self.workspaces))

    def test_failure_removes_workspace_and_does_not_publish(self):
        self.fail_build = True
        with self.assertRaises(docs.subprocess.CalledProcessError):
            self.build()
        self.assertTrue(all(not p.exists() for p in self.workspaces))
        self.assertFalse(self.output.exists())
        self.assertFalse(self.cache.exists())

    def test_batch_analysis_and_equation_settings_override_inherited_environment(self):
        with patch.dict(docs.os.environ, DOCGEN_BATCH="", DISABLE_EQUATIONS="0"):
            self.build()
        self.assertEqual(self.build_targets, [["dependencyDocInfo"], ["MathEconLib:docs"]])
        state = json.loads((self.cache / "fingerprint.json").read_text())
        self.assertEqual(state["analysis_environment"], {"DOCGEN_BATCH": "1", "DISABLE_EQUATIONS": "1"})

    def test_missing_or_incomplete_batch_listing_invalidates_cache(self):
        self.build()
        listing = self.cache / "build/doc-data/Mathlib--library.modules.txt"
        state = json.loads((self.cache / "fingerprint.json").read_text())
        for contents in (None, "", "Mathlib.Base\nMathlib.Missing\n"):
            with self.subTest(contents=contents):
                listing.unlink(missing_ok=True)
                if contents is not None:
                    listing.write_text(contents)
                destination = self.base / "restored"
                self.assertFalse(docs.restore_cache(self.cache, destination, state))
                self.assertFalse(destination.exists())

    def test_dependency_mismatch_is_rejected(self):
        actual = dict(self.root_manifest, packages=[dict(self.root_manifest["packages"][0], rev="wrong")])
        with self.assertRaisesRegex(ValueError, "differs from the root manifest"):
            docs.verify_dependencies(self.root_manifest, actual, DOCGEN_REV)

    def test_docgen_release_follows_toolchain(self):
        for toolchain, release in [("leanprover/lean4:v4.28.0", "v4.28.0"),
                                   ("leanprover/lean4:v4.29.0-rc8\n", "v4.29.0-rc8"), ("v4.30.0", "v4.30.0")]:
            with self.subTest(toolchain=toolchain):
                (self.repo / "lean-toolchain").write_text(toolchain)
                self.assertEqual(docs.docgen_release(self.repo), release)
        (self.repo / "lean-toolchain").write_text("leanprover/lean4:nightly-2026-10-01\n")
        with self.assertRaisesRegex(ValueError, "No doc-gen4 release"):
            docs.docgen_release(self.repo)

    def test_resolve_docgen_prefers_peeled_annotated_tag(self):
        lightweight = f"{'d' * 40}\trefs/tags/v4.28.0\n"
        annotated = lightweight + f"{'e' * 40}\trefs/tags/v4.28.0^{{}}\n"
        for listing, expected in [(lightweight, "d" * 40), (annotated, "e" * 40)]:
            with self.subTest(listing=listing), patch.object(docs.subprocess, "check_output", return_value=listing):
                self.assertEqual(docs.resolve_docgen("v4.28.0"), ("v4.28.0", expected))
        with patch.object(docs.subprocess, "check_output", return_value=""), \
             self.assertRaisesRegex(ValueError, "has no v4.99.0 release"):
            docs.resolve_docgen("v4.99.0")

    def test_resolve_docgen_selects_highest_patch(self):
        tags = ["v4.35.0", "v4.35.0-matheconlib.1", "v4.35.0-matheconlib.1^{}",
                "v4.35.0-matheconlib.10", "v4.35.0-matheconlib.2", "v4.35.0-matheconlib.01",
                "v4.35.0-matheconlibx.3", "v4.35.0-rc1-matheconlib.9"]
        listing = "".join(f"{i:040x}\trefs/tags/{tag}\n" for i, tag in enumerate(tags))
        with patch.object(docs.subprocess, "check_output", return_value=listing) as remote:
            self.assertEqual(docs.resolve_docgen("v4.35.0"), ("v4.35.0-matheconlib.10", f"{3:040x}"))
        remote.assert_called_once_with(
            ["git", "ls-remote", "--tags", docs.DOCGEN_URL, "refs/tags/v4.35.0",
             "refs/tags/v4.35.0^{}", "refs/tags/v4.35.0-matheconlib.*"], text=True)

    def test_resolve_docgen_replays_a_recorded_revision(self):
        tags = ["v4.35.0", "v4.35.0-matheconlib.1", "v4.35.0-matheconlib.1^{}", "v4.35.0-matheconlib.2"]
        commits = ["a" * 40, "f" * 40, "a" * 40, "b" * 40]
        listing = "".join(f"{commit}\trefs/tags/{tag}\n" for commit, tag in zip(commits, tags))
        with patch.object(docs.subprocess, "check_output", return_value=listing):
            self.assertEqual(docs.resolve_docgen("v4.35.0"), ("v4.35.0-matheconlib.2", "b" * 40))
            # The annotated tag object is not a commit, so only its peeled commit matches.
            self.assertEqual(docs.resolve_docgen("v4.35.0", "a" * 40), ("v4.35.0-matheconlib.1", "a" * 40))
            self.assertEqual(docs.resolve_docgen("v4.35.0", "b" * 40), ("v4.35.0-matheconlib.2", "b" * 40))
            for untagged in ("f" * 40, "c" * 40):
                with self.subTest(revision=untagged), \
                     self.assertRaisesRegex(ValueError, f"No v4.35.0 release tag .* points to {untagged}"):
                    docs.resolve_docgen("v4.35.0", untagged)
        with patch.object(docs.subprocess, "check_output") as remote:
            for malformed in ("A" * 40, "a" * 39, "a" * 40 + "\n", "v4.35.0-matheconlib.1"):
                with self.subTest(revision=malformed), \
                     self.assertRaisesRegex(ValueError, "40 lowercase hex characters"):
                    docs.resolve_docgen("v4.35.0", malformed)
            remote.assert_not_called()

    def test_build_passes_the_replay_revision(self):
        self.build(docgen_revision=DOCGEN_REV)
        metadata = json.loads((self.output / "metadata.json").read_text())
        self.assertEqual(metadata["docgen_revision"], DOCGEN_REV)

    def test_resolve_docgen_falls_back_to_plain_tag(self):
        listing = f"{DOCGEN_REV}\trefs/tags/v4.35.0\n"
        with patch.object(docs.subprocess, "check_output", return_value=listing):
            self.assertEqual(docs.resolve_docgen("v4.35.0"), ("v4.35.0", DOCGEN_REV))

    def test_docgen_release_mismatch_is_rejected(self):
        manifest = dict(self.root_manifest, packages=self.root_manifest["packages"] + [
            {"name": "doc-gen4", "type": "git", "url": docs.DOCGEN_URL, "rev": "f" * 40},
        ])
        with self.assertRaisesRegex(ValueError, "resolved doc-gen4 release"):
            docs.verify_dependencies(self.root_manifest, manifest, DOCGEN_REV)

    def test_source_link_mode_changes_cache_fingerprint(self):
        with patch.dict(docs.os.environ, DOCGEN_SRC="file"):
            file_state = docs.fingerprint(self.repo, self.root_manifest)
        with patch.dict(docs.os.environ, DOCGEN_SRC="github"):
            github_state = docs.fingerprint(self.repo, self.root_manifest)
        self.assertNotEqual(file_state, github_state)

    def test_local_link_cache_is_not_reused_across_checkouts(self):
        other_repo = self.base / "other-repo"
        shutil.copytree(self.repo, other_repo)
        for mode in ("file", "vscode"):
            with self.subTest(mode=mode), patch.dict(docs.os.environ, DOCGEN_SRC=mode):
                self.build()
                manifest = json.loads((self.output / "lake-manifest.json").read_text())
                current = docs.fingerprint(self.repo, manifest)
                moved = docs.fingerprint(other_repo, manifest)
                prefix = "file://" if mode == "file" else "vscode://file/"
                old_url = prefix + str(self.repo.resolve() / ".lake/packages/mathlib/Mathlib/Base.lean")
                with sqlite3.connect(self.cache / "build/api-docs.db") as conn:
                    conn.execute("ALTER TABLE modules ADD COLUMN source_url TEXT")
                    conn.execute("UPDATE modules SET source_url = ?", (old_url,))
                restored = self.base / f"restored-{mode}"
                self.assertTrue(docs.restore_cache(self.cache, restored, current))
                with sqlite3.connect(restored / "api-docs.db") as conn:
                    self.assertEqual(conn.execute("SELECT source_url FROM modules").fetchone(), (old_url,))
                rejected = self.base / f"rejected-{mode}"
                self.assertFalse(docs.restore_cache(self.cache, rejected, moved))
                self.assertFalse(rejected.exists())

    def test_local_link_fingerprint_tracks_resolved_package_locations(self):
        packages = self.repo / ".lake/packages"
        packages.mkdir(parents=True)
        package = packages / "mathlib"
        first = self.base / "first-mathlib"
        second = self.base / "second-mathlib"
        first.mkdir()
        second.mkdir()
        alias = self.base / "repo-alias"
        alias.symlink_to(self.repo, target_is_directory=True)
        for mode in ("file", "vscode"):
            with self.subTest(mode=mode), patch.dict(docs.os.environ, DOCGEN_SRC=mode):
                package.symlink_to(first, target_is_directory=True)
                before = docs.fingerprint(self.repo, self.root_manifest)
                self.assertEqual(before, docs.fingerprint(alias, self.root_manifest))
                package.unlink()
                package.symlink_to(second, target_is_directory=True)
                self.assertNotEqual(before, docs.fingerprint(self.repo, self.root_manifest))
                package.unlink()

    def test_github_cache_can_be_reused_across_checkouts(self):
        with patch.dict(docs.os.environ, DOCGEN_SRC="github"):
            self.build()
            other_repo = self.base / "other-repo"
            shutil.copytree(self.repo, other_repo)
            manifest = json.loads((self.output / "lake-manifest.json").read_text())
            expected = docs.fingerprint(other_repo, manifest)
            self.assertEqual(docs.fingerprint(self.repo, manifest), expected)
            self.assertTrue(docs.restore_cache(self.cache, self.base / "restored", expected))

    def test_snapshot_includes_live_wal(self):
        source = self.base / "wal.db"
        conn = sqlite3.connect(source)
        self.addCleanup(conn.close)
        conn.execute("PRAGMA journal_mode = WAL")
        conn.execute("CREATE TABLE values_table (n INTEGER)")
        conn.execute("INSERT INTO values_table VALUES (42)")
        conn.commit()
        target = self.base / "snapshot.db"
        docs.snapshot(source, target)
        with sqlite3.connect(target.as_uri() + "?immutable=1", uri=True) as copied:
            self.assertEqual(copied.execute("SELECT n FROM values_table").fetchone(), (42,))
        self.assertFalse(target.with_name(target.name + "-wal").exists())

    def test_checkpointed_wal_database_needs_no_sidecars(self):
        source = self.base / "checkpointed.db"
        conn = sqlite3.connect(source)
        conn.execute("PRAGMA journal_mode = WAL")
        conn.execute("CREATE TABLE values_table (n INTEGER)")
        conn.execute("INSERT INTO values_table VALUES (42)")
        conn.commit()
        conn.execute("PRAGMA wal_checkpoint(TRUNCATE)").fetchall()
        conn.close()
        downloaded = self.base / "downloaded.db"
        shutil.copyfile(source, downloaded)
        self.assertFalse(downloaded.with_name(downloaded.name + "-wal").exists())
        copied = docs.open_readonly(downloaded)
        self.addCleanup(copied.close)
        self.assertEqual(copied.execute("SELECT n FROM values_table").fetchone(), (42,))

    def test_cache_fingerprint_and_corruption_rebuild(self):
        self.build()
        destination = self.base / "restored"
        state = json.loads((self.cache / "fingerprint.json").read_text())
        docs.restore_cache(self.cache, destination, dict(state, docgen_rev="changed"))
        self.assertFalse(destination.exists())
        (self.cache / "build/api-docs.db").write_bytes(b"not sqlite")
        docs.restore_cache(self.cache, destination, state)
        self.assertFalse(destination.exists())

    def test_missing_database_or_missing_module_invalidates_markers(self):
        self.build()
        destination = self.base / "restored"
        state = json.loads((self.cache / "fingerprint.json").read_text())
        cached_db = self.cache / "build/api-docs.db"
        cached_db.unlink()
        self.assertFalse(docs.restore_cache(self.cache, destination, state))
        self.assertFalse(destination.exists())
        database(cached_db, names=("Mathlib.Unrelated",))
        self.assertFalse(docs.restore_cache(self.cache, destination, state))
        self.assertFalse(destination.exists())

    def test_overlapping_output_and_cache_are_rejected(self):
        with self.assertRaisesRegex(ValueError, "overlap"):
            docs.build_docs(self.output, self.output / "cache", self.repo)

    def test_output_or_cache_cannot_replace_checkout(self):
        for output, cache in [(self.repo, None), (self.output, self.repo)]:
            with self.subTest(output=output, cache=cache), self.assertRaisesRegex(ValueError, "checkout"):
                docs.build_docs(output, cache, self.repo)


if __name__ == "__main__":
    unittest.main()
