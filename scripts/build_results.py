#!/usr/bin/env python3
"""Validate the results catalogue and render it as one Markdown page.

Each area has one TOML data file with a display name, `area`, an optional list
of full citations, `references`, and one `[[result]]` table per named result:

    name          the name an economist would search for
    declarations  fully qualified Lean names (optional unless merged)
    source        citation and exact locator
    relationship  how the Lean statement relates to the source
    status        "merged", "in review" or "designed"
    pr            pull request number, required when in review
    issue         issue number, required when designed

Every declaration of a merged result must exist in the doc-gen database, the
same `api-docs.db` that `extract_signatures.py` reads. All problems are listed
on stderr and the exit status is 1; the page is written only if there are none.
"""

from __future__ import annotations

import argparse
import sys
import tomllib
from contextlib import closing
from pathlib import Path

from build_docs import open_readonly

REPO_ROOT = Path(__file__).resolve().parent.parent
# Where the data files live, relative to the repository root. To keep each file
# beside its Lean sources instead, use e.g. "MathEconLib/**/results.toml".
DATA_FILES = "docs/results/*.toml"
API_DOCS = "https://mathecon.dev/docs"
REPOSITORY = "https://github.com/matheconlib/matheconlib"

TEXT_FIELDS = ("name", "source", "relationship", "status")
FIELDS = {*TEXT_FIELDS, "declarations", "pr", "issue"}
# The number each status needs; merged results need declarations instead.
STATUS_NUMBER = {"merged": None, "in review": "pr", "designed": "issue"}


def is_text(value: object) -> bool:
    return isinstance(value, str) and bool(value.strip())


def is_text_list(value: object) -> bool:
    return isinstance(value, list) and all(map(is_text, value))


def load_declarations(db: Path) -> dict[str, tuple[str, str]]:
    """Map each documented declaration to its kind and module."""
    with closing(open_readonly(db)) as conn:
        return {
            name: (kind, module)
            for name, kind, module in conn.execute(
                "SELECT name, kind, module_name FROM name_info WHERE render = 1")
        }


def check_result(result: dict, known: dict[str, tuple[str, str]]) -> list[str]:
    problems = [f"missing or empty `{f}`" for f in TEXT_FIELDS if not is_text(result.get(f))]
    problems += [f"unknown field `{f}`" for f in sorted(result.keys() - FIELDS)]
    declarations = result.get("declarations", [])
    if not is_text_list(declarations):
        problems.append("`declarations` must be a list of names")
        declarations = []
    status = result.get("status")
    if status == "merged":
        if not declarations:
            problems.append("a merged result needs at least one declaration")
        problems += [f"declaration `{d}` does not exist" for d in declarations if d not in known]
    elif is_text(status) and status not in STATUS_NUMBER:
        problems.append(f"unknown status `{status}`")
    elif is_text(status):
        field = STATUS_NUMBER[status]
        number = result.get(field)
        if type(number) is not int or number < 1:
            problems.append(f"status `{status}` needs a `{field}` number")
    return problems


def load_areas(files: list[Path], known: dict[str, tuple[str, str]]) -> tuple[list[dict], list[str]]:
    """Read and check every data file. Returns (areas, problems)."""
    areas, problems = [], []
    for path in files:
        try:
            area = tomllib.loads(path.read_text(encoding="utf-8"))
        except (tomllib.TOMLDecodeError, UnicodeDecodeError) as error:
            problems.append(f"{path}: {error}")
            continue
        areas.append(area)
        if not is_text(area.get("area")):
            problems.append(f"{path}: missing or empty `area`")
        if not is_text_list(area.get("references", [])):
            problems.append(f"{path}: `references` must be a list of citations")
        problems += [f"{path}: unknown field `{f}`"
                     for f in sorted(area.keys() - {"area", "references", "result"})]
        results = area.get("result")
        if not isinstance(results, list) or not results or not all(isinstance(r, dict) for r in results):
            problems.append(f"{path}: needs at least one [[result]]")
            continue
        seen = set()
        for number, result in enumerate(results, 1):
            name = result.get("name")
            label = name if is_text(name) else f"result {number}"
            problems += [f"{path}: {label}: {p}" for p in check_result(result, known)]
            if is_text(name) and name in seen:
                problems.append(f"{path}: {label}: listed twice")
            if is_text(name):
                seen.add(name)
    return areas, problems


def cell(text: str) -> str:
    return " ".join(text.split()).replace("|", "\\|")


def render_declaration(name: str, known: dict[str, tuple[str, str]]) -> str:
    short = name.removeprefix("MathEconLib.")
    if name not in known:  # Possible only before the result is merged.
        return f"`{short}`"
    kind, module = known[name]
    return f"[`{short}`]({API_DOCS}/{module.replace('.', '/')}.html#{name}) ({kind})"


def render_status(result: dict) -> str:
    field = STATUS_NUMBER[result["status"]]
    if field is None:
        return result["status"]
    path = "pull" if field == "pr" else "issues"
    return f"{result['status']} ([#{result[field]}]({REPOSITORY}/{path}/{result[field]}))"


def render(areas: list[dict], known: dict[str, tuple[str, str]]) -> str:
    lines = [
        "# MathEconLib — Results Catalogue",
        "",
        "Named results, the Lean declarations that state them, and their published sources.",
        "Follow a declaration for its exact assumptions: a source does not imply identical",
        "hypotheses or notation.",
        "",
        "Generated by `scripts/build_results.py`.",
        "",
    ]
    for area in sorted(areas, key=lambda a: a["area"].casefold()):
        lines += [
            f"## {area['area']}",
            "",
            "| Result | Lean declarations | Source | Relationship to the source | Status |",
            "| --- | --- | --- | --- | --- |",
        ]
        for result in sorted(area["result"], key=lambda r: r["name"].casefold()):
            declarations = "<br>".join(
                render_declaration(d, known) for d in result.get("declarations", []))
            cells = (cell(result["name"]), declarations or "—", cell(result["source"]),
                     cell(result["relationship"]), render_status(result))
            lines.append(f"| {' | '.join(cells)} |")
        lines.append("")
        if area.get("references"):
            lines += ["References:", "", *(f"- {cell(r)}" for r in area["references"]), ""]
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--db", type=Path, required=True, help="doc-gen database (api-docs.db)")
    parser.add_argument("--output", type=Path, help="page to write; omit to check only")
    parser.add_argument("--root", type=Path, default=REPO_ROOT, help="repository root")
    parser.add_argument("--data", default=DATA_FILES, metavar="GLOB",
                        help="data files, relative to the root (default: %(default)s)")
    args = parser.parse_args(argv)

    if not args.db.is_file():
        parser.error(f"no database at {args.db}")
    files = sorted(args.root.glob(args.data))
    if not files:
        parser.error(f"no data files match {args.data} in {args.root}")
    known = load_declarations(args.db)
    areas, problems = load_areas(files, known)
    if problems:
        print("\n".join(problems), file=sys.stderr)
        return 1
    print(f"Checked {sum(len(a['result']) for a in areas)} results in {len(areas)} area(s).")
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(render(areas, known), encoding="utf-8")
        print(f"Wrote {args.output}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
