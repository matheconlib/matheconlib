"""Verify content routing against committed trees in temporary Git repositories."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


CLASSIFIER = Path(__file__).resolve().parents[1] / "classify-pr-content.py"
SITE = "website/content/homepage.json"
STYLESHEET = "website/src/assets/css/main.css"
SITE_COPY = '{"tagline": "Hello"}\n'
PROSE = "README.md"
SNIPPET = "```lean\n#check Nat\n```\n"


class ContentClassifierTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.repo = Path(temp.name)
        self.env = dict(os.environ, GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
        self.git("init", "-q")
        self.git("config", "user.name", "CI test")
        self.git("config", "user.email", "test@example.invalid")
        self.write(SITE, '{"tagline": "Welcome"}\n')
        self.write(STYLESHEET, "body { color: black; }\n")
        self.write("website/src/index.njk", "<p>Welcome</p>\n")
        self.write("website/src/404.njk", "<p>Page not found</p>\n")
        self.write(PROSE, "# Docs\n\n" + SNIPPET)
        self.write("docs/AuctionReferences.md", "# References\n")
        self.write("MathEconLib.lean", "def sample := 1\n")
        self.write("website/package.json", "{}\n")
        self.write("docs/BeginnersManual.md", "# Manual\n")
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        self.base = self.git("rev-parse", "HEAD")
        self.git("checkout", "-qb", "pr")

    def git(self, *args, cwd=None):
        return subprocess.check_output(
            ["git", *args], cwd=cwd or self.repo, env=self.env, text=True,
        ).strip()

    def write(self, name, data):
        path = self.repo / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data, encoding="utf-8")

    def merged(self):
        self.git("add", "-A")
        self.git("commit", "--allow-empty", "-qm", "candidate")
        head = self.git("rev-parse", "HEAD")
        self.git("checkout", "-q", "--detach", self.base)
        self.git("merge", "-q", "--no-ff", "-m", "test merge", head)
        return self.git("rev-parse", "HEAD"), head

    def assert_route(self, route, prose=(), *, revisions=None, cwd=None, merge_group=False):
        if revisions is None:
            merge, head = self.merged()
            revisions = (self.base, merge, head)
        args = ("--merge-group", *revisions[:2]) if merge_group else revisions
        result = subprocess.run(
            [sys.executable, CLASSIFIER, *args], cwd=cwd or self.repo,
            env=self.env, text=True, capture_output=True, check=True,
        )
        outputs = dict(line.split("=", 1) for line in result.stdout.splitlines())
        self.assertEqual(set(outputs), {"route", "prose_files"})
        self.assertEqual(outputs["route"], route)
        self.assertEqual(json.loads(outputs["prose_files"]), list(prose))

    def test_homepage_copy(self):
        self.write(SITE, SITE_COPY)
        self.assert_route("website")

    def test_website_stylesheet(self):
        self.write(STYLESHEET, "body { color: navy; }\n")
        self.assert_route("website")

    def test_homepage_template_with_content_edits(self):
        self.write("website/src/index.njk", "<p>Hello</p>\n")
        self.write(SITE, SITE_COPY)
        self.assert_route("full")

    def test_404_template(self):
        self.write("website/src/404.njk", "<p>Missing page</p>\n")
        self.assert_route("full")

    def test_prose_with_unchanged_fenced_snippet(self):
        self.write(PROSE, "# Documentation\n\n" + SNIPPET)
        self.assert_route("prose", [PROSE])

    def test_combined_with_two_prose_files(self):
        self.write(SITE, SITE_COPY)
        self.write(PROSE, "# Documentation\n\n" + SNIPPET)
        self.write("docs/AuctionReferences.md", "# Auction References\n")
        self.assert_route("both", [PROSE, "docs/AuctionReferences.md"])

    def test_lean_only(self):
        self.write("MathEconLib.lean", "def sample := 2\n")
        self.assert_route("full")

    def test_lean_mixed_with_website(self):
        self.write(SITE, SITE_COPY)
        self.write("MathEconLib.lean", "def sample := 2\n")
        self.assert_route("full")

    def test_website_package_configuration(self):
        self.write("website/package.json", '{"name":"test"}\n')
        self.assert_route("full")

    def test_unlisted_markdown(self):
        self.write("docs/BeginnersManual.md", "# Beginner's Manual\n")
        self.assert_route("full")

    def test_fenced_code_change(self):
        self.write(PROSE, "# Docs\n\n" + SNIPPET.replace("Nat", "Int"))
        self.assert_route("full")

    def test_added_nested_fence(self):
        self.write(PROSE, "# Docs\n\n" + SNIPPET + "> ```lean\n> #check Int\n> ```\n")
        self.assert_route("full")

    def test_empty_diff(self):
        self.assert_route("full")

    def test_executable_mode(self):
        path = self.repo / SITE
        path.chmod(0o755)
        self.git("update-index", "--chmod=+x", SITE)
        self.assert_route("full")

    def test_symlink(self):
        path = self.repo / SITE
        path.unlink()
        path.symlink_to("../../README.md")
        self.assert_route("full")

    def test_rename(self):
        self.git("mv", SITE, "website/content/renamed.json")
        self.assert_route("full")

    def test_bad_revisions(self):
        self.write(SITE, SITE_COPY)
        merge, head = self.merged()
        for revisions in ((head, merge, self.base), (self.base, head, head),
                          (self.base, merge, "0" * 40), (self.base, merge, "pr")):
            with self.subTest(revisions=revisions):
                self.assert_route("full", revisions=revisions)

    def test_merge_group_website(self):
        self.write(SITE, SITE_COPY)
        self.assert_route("website", merge_group=True)

    def test_merge_group_prose(self):
        self.write(PROSE, "# Documentation\n\n" + SNIPPET)
        self.assert_route("prose", [PROSE], merge_group=True)

    def test_merge_group_both(self):
        self.write(STYLESHEET, "body { color: navy; }\n")
        self.write(PROSE, "# Documentation\n\n" + SNIPPET)
        self.assert_route("both", [PROSE], merge_group=True)

    def test_merge_group_mixed_with_lean(self):
        self.write(SITE, SITE_COPY)
        self.write(PROSE, "# Documentation\n\n" + SNIPPET)
        self.write("MathEconLib.lean", "def sample := 2\n")
        self.assert_route("full", merge_group=True)

    def test_merge_group_template(self):
        self.write("website/src/index.njk", "<p>Hello</p>\n")
        self.assert_route("full", merge_group=True)

    def test_merge_group_changed_fence(self):
        self.write(PROSE, "# Documentation\n\n" + SNIPPET.replace("Nat", "Int"))
        self.assert_route("full", merge_group=True)

    def test_merge_group_wrong_base(self):
        self.write(SITE, SITE_COPY)
        merge, head = self.merged()
        self.assert_route("website", revisions=(self.base, merge, head), merge_group=True)
        self.git("checkout", "-qb", "other", self.base)
        self.write(PROSE, "# Other documentation\n\n" + SNIPPET)
        self.git("add", PROSE)
        self.git("commit", "-qm", "other base")
        other = self.git("rev-parse", "HEAD")
        self.assert_route("full", revisions=(other, merge, head), merge_group=True)

    def test_shallow_checkout(self):
        self.write(SITE, SITE_COPY)
        merge, head = self.merged()
        self.git("branch", "synthetic-merge", merge)
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        checkout = Path(temp.name) / "checkout"
        self.git("clone", "-q", "--depth=2", "--branch", "synthetic-merge",
                 self.repo.as_uri(), str(checkout))
        self.assertEqual(self.git("rev-parse", "--is-shallow-repository", cwd=checkout), "true")
        self.assert_route("website", revisions=(self.base, merge, head), cwd=checkout)
        self.assert_route("website", revisions=(self.base, merge, head), cwd=checkout,
                          merge_group=True)


if __name__ == "__main__":
    unittest.main()
