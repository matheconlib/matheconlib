"""Select content checks for verified GitHub PR and merge-queue trees."""

import json
import re
import subprocess
import sys


WEBSITE_PATHS = frozenset({
    "website/content/homepage.json",
    "website/src/assets/css/main.css",
})
PROSE_PATHS = frozenset({
    "README.md",
    "docs/AuctionReferences.md",
    "docs/MatchingReferences.md",
    "docs/MatchingArchitecture.md",
    "docs/PricingArchitecture.md",
})
SHA = re.compile(r"[0-9a-f]{40}")
FENCE_MARKER = re.compile(r"`{3,}|~{3,}")
FENCE_LINE = re.compile(r"(`{3,}|~{3,})(.*)")


def git(*args):
    return subprocess.check_output(
        ["git", "--no-replace-objects", *args], stderr=subprocess.DEVNULL,
    )


def fenced_blocks(data):
    """Return top-level fenced blocks, declining ambiguous fence syntax."""
    text = data.decode("utf-8")
    if "\0" in text:
        raise ValueError("Non-text Markdown")
    lines = text.splitlines(keepends=True)
    blocks = []
    opening = None
    for index, line in enumerate(lines):
        line = line.rstrip("\r\n")
        if not FENCE_MARKER.search(line):
            continue
        match = FENCE_LINE.fullmatch(line)
        if not match:
            raise ValueError("Fence marker outside simple top-level syntax")
        marker, trailing = match.groups()
        if opening is None:
            if marker[0] == "`" and "`" in trailing:
                raise ValueError("Unsupported backtick fence info")
            opening = marker
            start = index
        elif marker.startswith(opening) and not trailing.strip(" \t"):
            blocks.append("".join(lines[start:index + 1]))
            opening = None
    if opening is not None:
        raise ValueError("Unclosed fence")
    return blocks


def classify(base, merge, head=None):
    revisions = (base, merge) if head is None else (base, merge, head)
    if not all(SHA.fullmatch(revision) for revision in revisions):
        raise ValueError("Expected full commit IDs")
    header = git("cat-file", "commit", merge).split(b"\n\n", 1)[0]
    parents = [line.removeprefix(b"parent ") for line in header.splitlines()
               if line.startswith(b"parent ")]
    if head is None:
        # A queue candidate can take the short path when the event's exact base
        # is its first parent, including in a shallow checkout.
        if parents[:1] != [base.encode()]:
            raise ValueError("Unexpected merge queue base")
    else:
        if git("cat-file", "-t", head) != b"commit\n":
            raise ValueError("Pull request head is not a commit")
        if parents != [base.encode(), head.encode()]:
            raise ValueError("Unexpected merge commit parents")

    diff = git(
        "diff-tree", "--raw", "-r", "-z", "--no-commit-id", "--no-renames",
        "--no-relative", "--no-ext-diff", "--no-textconv", "--ignore-submodules=none",
        base, merge, "--",
    )
    if not diff or not diff.endswith(b"\0"):
        return "full", []
    entries = diff[:-1].split(b"\0")
    website_changed = False
    prose_files = []
    for entry, raw_path in zip(entries[::2], entries[1::2], strict=True):
        old_mode, new_mode, _old_blob, _new_blob, status = entry.split()
        if (old_mode, new_mode, status) != (b":100644", b"100644", b"M"):
            return "full", []
        path = raw_path.decode("utf-8")
        if path in WEBSITE_PATHS:
            website_changed = True
        elif path in PROSE_PATHS:
            before = git("cat-file", "blob", f"{base}:{path}")
            after = git("cat-file", "blob", f"{merge}:{path}")
            if fenced_blocks(before) != fenced_blocks(after):
                return "full", []
            prose_files.append(path)
        else:
            return "full", []

    if website_changed:
        return ("both" if prose_files else "website"), prose_files
    return "prose", prose_files


def main(args):
    route, prose_files = "full", []
    if len(args) == 3:
        try:
            revisions = args[1:] if args[0] == "--merge-group" else args
            route, prose_files = classify(*revisions)
        except (ValueError, OSError, subprocess.CalledProcessError):
            pass
    print(f"route={route}")
    print(f"prose_files={json.dumps(prose_files)}")


if __name__ == "__main__":
    main(sys.argv[1:])
