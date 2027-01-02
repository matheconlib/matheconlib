"""Tests for forwarding fixture documentation options."""

import importlib.util
from pathlib import Path
import unittest
from unittest.mock import patch


SPEC = importlib.util.spec_from_file_location("docs_e2e", Path(__file__).with_name("docs_e2e.py"))
e2e = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(e2e)


class FixtureCommandTest(unittest.TestCase):
    def test_tool_build_directory_is_forwarded_to_build_docs(self):
        for argument in ([], ["--tool-builds-dir", "/tmp/example-tools"]):
            with self.subTest(argument=argument), \
                 patch.object(e2e.sys, "argv", ["docs_e2e.py", *argument]), \
                 patch.object(e2e.subprocess, "run") as run, \
                 patch.object(e2e, "compare", return_value=True):
                self.assertEqual(e2e.main(), 0)
                build_command = run.call_args_list[0].args[0]
                if argument:
                    self.assertEqual(build_command[-2:], argument)
                else:
                    self.assertNotIn("--tool-builds-dir", build_command)


if __name__ == "__main__":
    unittest.main()
