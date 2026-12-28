"""Reject additions to the environment-linter baseline between two commits."""

import json
import subprocess
import sys
from collections import Counter

BASELINE = "scripts/nolints.json"


def git(*args):
    return subprocess.check_output(["git", *args], text=True)


def entries(revision):
    if not git("ls-tree", "--name-only", revision, "--", BASELINE):
        return Counter()
    pairs = json.loads(git("show", f"{revision}:{BASELINE}"))
    return Counter((linter, declaration) for linter, declaration in pairs)


def main(base, candidate):
    proposed = entries(candidate)
    # The rollout introduces the checker and the reviewed baseline together.
    # Once installed, an absent baseline is empty, including after deletion.
    if not git("ls-tree", "--name-only", base, "--", BASELINE, "scripts/check-nolints.py"):
        return 0
    added = proposed - entries(base)
    for linter, declaration in sorted(added):
        print(f"New nolints entry for {linter} on {declaration}", file=sys.stderr)
    return int(bool(added))


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
