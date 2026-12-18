#!/usr/bin/env python3
"""Reviewer routing policy core (pilot; offline; pure).

Given a frozen item snapshot, a roster, and optional availability, ledger,
design-link, and classifier inputs, this module decides which review slots an
item has and who is eligible for each. It performs no I/O apart from the CLI
reading local files, uses no clock and no randomness, and has no network
code. Identical inputs give identical decisions.

It follows ``docs/ReviewerRouting.md`` (merged in matheconlib/matheconlib#569).
People are chosen only by the rules here. A classifier, if one is supplied,
can contribute subject areas and cited evidence; nothing it returns can name,
add, or remove a person.

Selection strength only ever narrows when data is missing:
``SELECT`` > ``POOL_ONLY`` > ``TRIAGE`` > ``BLOCKED``. A roster that is not
the maintainer-approved one never produces a named selection from real
logins.

This module does not count approvals, gate merges, or evaluate the
two-approval recommendation in CONTRIBUTING.md.
"""

from __future__ import annotations

import argparse
import dataclasses
import datetime
import hashlib
import hmac
import json
import posixpath
import re
import sys
import unicodedata
from typing import Any, Iterable

# The #569 text these rules follow, then a revision number. Revision 2 adds topic
# limits and the core docs group confirmation from the later #569 text. Revision 3
# adds design issues marked ready for review, the architecture role, and a subject
# a maintainer sets.
POLICY_VERSION = "v0.3-b20e7d2d"

SELECT = "SELECT"
POOL_ONLY = "POOL_ONLY"
TRIAGE = "TRIAGE"
HELD = "HELD"
BLOCKED = "BLOCKED"
NOT_ROUTED = "NOT_ROUTED"
ROUTED = "ROUTED"

CORE_AREA_TITLE = "Core Docs and Contributor Process"
ROSTER_DOC_PATH = "docs/ReviewerExpertise.md"
LIB = "MathEconLib/"
TEST = "MathEconLibTest/"
EXAMPLES = "MathEconLibExamples/"
ROOT_FILES = frozenset({"MathEconLib.lean", "MathEconLibTest.lean", "MathEconLibExamples.lean", "ApiStability.lean"})
DESIGN_FIRST_PREFIXES = ("MathEconLib/Mechanism/", "MathEconLib/BidderProblem/", "MathEconLib/GameTheory/")
DESIGN_FIRST_FILES = frozenset({"MathEconLib/Auction/Basic.lean"})
DESIGN_LABEL = "design"
READY_LABEL = "ready for review"  # a maintainer marks a design issue ready for reviewer routing
BACKLOG_LABEL = "backlog"
ROLES = ("subject", "second_reader", "architecture")
# Architecture triggers read off the diff that are facts, not judgements: a new import
# across layers, a removed or renamed public declaration in a design-first path, a
# module that moved or went away, a new top-level layer. A signature line matched by
# the hunk heuristic, a stability-pin change, and anything a classifier flags are
# evidence for a maintainer, who can confirm them by reopening the architecture role.
CLEAR_TRIGGERS = frozenset(
    {"cross-layer-import", "shared-api-change", "module-rename", "module-removed", "new-top-level-layer"}
)
_SCOPE = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_./-]{0,199}")

KNOWN_AUTOMATION = frozenset(
    {
        "github-actions", "dependabot", "dependabot-preview", "renovate", "renovate-bot", "copilot",
        "github-copilot", "copilot-swe-agent", "copilot-pull-request-reviewer", "codecov",
        "codecov-commenter", "mergify", "coderabbitai", "pre-commit-ci", "allcontributors",
        "sourcery-ai", "deepsource-autofix", "mathlib-bors", "bors", "chatgpt-codex-connector",
    }
)
AUTOMATION_SUBSTRINGS = ("claude",)  # configurable denylist; matches the read-only pilot

# Input shortfalls a reviewed configuration on the default branch may accept, so
# that a named selection is still allowed. Every other shortfall always narrows
# the decision to a pool. Accepted ones are recorded on the decision.
ACCEPTABLE_ASSUMPTIONS = frozenset({"availability-roster-default", "ledger-public-only"})


class RosterError(Exception):
    """The roster is missing, malformed, or not usable: nothing is routed."""


class InputError(Exception):
    """An input file does not satisfy its contract."""


# --------------------------------------------------------------------------
# Small helpers


def low(login: Any) -> str:
    return str(login).lower()


def is_automation_login(login: str) -> bool:
    name = low(login)
    bare = name[: -len("[bot]")] if name.endswith("[bot]") else name
    return name.endswith("[bot]") or bare in KNOWN_AUTOMATION or any(s in name for s in AUTOMATION_SUBSTRINGS)


def clean(text: Any, limit: int = 120) -> str:
    """Printable, single-line, no backticks, no mentions, no URLs, bounded."""
    s = "".join(ch if ch.isprintable() else "?" for ch in str(text))
    s = re.sub(r"https?://\S+", "[link removed]", s)
    s = s.replace("`", "'").replace("@", "(at)")
    return s if len(s) <= limit else s[: limit - 1] + "…"


def canonical_text_sha256(title: Any, body: Any) -> str:
    """Revision digest for a PR description or a design issue (title + body)."""

    def norm(x: Any) -> str:
        return unicodedata.normalize("NFC", str(x or "").replace("\r\n", "\n").replace("\r", "\n"))

    blob = json.dumps({"body": norm(body), "title": norm(title)}, sort_keys=True, ensure_ascii=False)
    return hashlib.sha256(blob.encode("utf-8")).hexdigest()


# --------------------------------------------------------------------------
# Roster


_LOGIN = re.compile(r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?")
_LINK = re.compile(r"\[[^\]]*\]\(([^)\s]+)\)")
_STATUS_MARK = re.compile(r"<!--\s*roster-status:\s*([a-z-]+)\s*-->")


def slug(title: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")


@dataclasses.dataclass(frozen=True)
class Area:
    id: str
    title: str
    members: tuple[str, ...]  # lower-cased logins, roster order
    primary_prefixes: tuple[str, ...]
    primary_files: tuple[str, ...]
    mirror_prefixes: tuple[str, ...]
    mirror_files: tuple[str, ...]
    limited: tuple[str, ...] = ()  # members listed here with a topic limit
    # (member, paths) for a topic limit that links the paths it covers.
    limit_paths: tuple[tuple[str, tuple[str, ...]], ...] = ()

    def limit_of(self, member: str) -> tuple[str, ...]:
        """The paths a member's topic limit in this area links; empty if none."""
        return next((paths for m, paths in self.limit_paths if m == member), ())

    def matches_primary(self, path: str) -> bool:
        return path in self.primary_files or any(path.startswith(p) for p in self.primary_prefixes)

    def matches(self, path: str) -> bool:
        return (
            self.matches_primary(path)
            or path in self.mirror_files
            or any(path.startswith(p) for p in self.mirror_prefixes)
        )


@dataclasses.dataclass(frozen=True)
class Roster:
    status: str  # approved | draft-fixture | synthetic
    source: dict[str, Any]
    areas: tuple[Area, ...]
    core_area_id: str | None
    core_paths: tuple[str, ...]
    architecture: tuple[str, ...]
    display: dict[str, str]  # lower -> login as written

    def area(self, area_id: str) -> Area:
        for a in self.areas:
            if a.id == area_id:
                return a
        raise KeyError(area_id)

    @property
    def area_ids(self) -> tuple[str, ...]:
        return tuple(a.id for a in self.areas)

    @property
    def members(self) -> tuple[str, ...]:
        seen: dict[str, None] = {}
        for a in self.areas:
            for m in a.members:
                seen.setdefault(m, None)
        return tuple(sorted(seen))

    @property
    def topic_limited(self) -> frozenset[str]:
        """Logins with a topic limit under any area.

        Such a reviewer is named automatically, for any role, only for a change that
        their limit clearly covers (``limit_fit``). Where the fit is unclear, a
        maintainer decides; where the change is clearly outside it, they are left out.
        """
        return frozenset(m for a in self.areas for m in a.limited)

    @property
    def library_dirs(self) -> tuple[str, ...]:
        """Top-level directories under ``MathEconLib/`` that some area lists.

        A design issue that writes a path without ``MathEconLib/`` is read against these.
        """
        return tuple(sorted({
            p[len(LIB):].split("/", 1)[0] for a in self.areas for p in a.primary_prefixes
            if p.startswith(LIB) and "/" in p[len(LIB):]
        }))

    def areas_of(self, login: str) -> frozenset[str]:
        return frozenset(a.id for a in self.areas if low(login) in a.members)

    def show(self, login: str) -> str:
        return self.display.get(low(login), str(login))


def _area_paths(links: Iterable[str]) -> tuple[list[str], list[str], list[str], list[str]]:
    pp: list[str] = []
    pf: list[str] = []
    mp: list[str] = []
    mf: list[str] = []
    for path in links:
        if not path.endswith("/"):
            continue
        if path.startswith(LIB):
            x = path[len(LIB):]
            pp.append(path)
            pf.append(LIB + x.rstrip("/") + ".lean")
            mp += [TEST + x, EXAMPLES + x]
            mf += [TEST + x.rstrip("/") + ".lean", EXAMPLES + x.rstrip("/") + ".lean"]
        elif path.startswith(EXAMPLES):
            x = path[len(EXAMPLES):]
            mp += [path, TEST + x]
        else:
            pp.append(path)
    return pp, pf, mp, mf


def parse_roster_md(text: str, status: str, source: dict[str, Any] | None = None, doc_path: str = ROSTER_DOC_PATH) -> Roster:
    """Strictly parse ``docs/ReviewerExpertise.md``.

    One login per bullet under a ``###`` heading inside ``## Subject areas``,
    without ``@``. Any bullet that does not parse, a duplicate login within an
    area, or (on an approved roster) an automation account rejects the file.
    An area with no members is valid and kept.

    Text that follows a login, up to the next top-level bullet or heading, is
    that reviewer's topic limit; a nested list counts as such text. The text is
    not kept. Links in it do not add paths to the area: they are the paths the
    limit covers, which ``topic_fit`` reads.
    """
    if status not in ("approved", "draft-fixture", "synthetic"):
        raise RosterError(f"unknown roster status {status!r}")
    section: str | None = None
    current: dict[str, Any] | None = None
    last_member: str | None = None  # the login whose bullet the following text belongs to
    raw_areas: list[dict[str, Any]] = []
    arch: list[str] = []
    display: dict[str, str] = {}
    doc_dir = posixpath.dirname(doc_path)

    def resolve(link: str) -> str | None:
        if re.match(r"^[a-z][a-z0-9+.-]*:", link):
            return None  # absolute URL: not a repository path
        target = link.split("#", 1)[0]
        if not target:
            return doc_path  # same-document anchor
        out = posixpath.normpath(posixpath.join(doc_dir, target))
        if out.startswith("../") or out == "..":
            return None
        return out + "/" if target.endswith("/") else out

    for lineno, line in enumerate(text.splitlines(), 1):
        if line.startswith("## "):
            section, current, last_member = line[3:].strip(), None, None
            continue
        if line.startswith("### "):
            last_member = None
            if section == "Subject areas":
                current = {"title": line[4:].strip(), "members": [], "links": [], "limited": [], "limit_links": {}}
                raw_areas.append(current)
            else:
                current = None
            continue
        s = line.strip()
        # A bullet nested under a login (two or more spaces, or a tab) is part of that
        # reviewer's topic limit, not another login.
        nested = last_member is not None and (line.startswith("  ") or line.startswith("\t"))
        if s.startswith(("- ", "* ")) and not nested:
            token = s[2:].strip()
            if section == "Subject areas":
                if current is None:
                    raise RosterError(f"line {lineno}: bullet before any area heading")
                target = current["members"]
            elif section == "Architecture":
                target = arch
            else:
                continue
            if not _LOGIN.fullmatch(token):
                raise RosterError(f"line {lineno}: not a bare GitHub login: {clean(token, 60)!r}")
            if low(token) in target:
                raise RosterError(f"line {lineno}: duplicate login {token}")
            if is_automation_login(token):
                raise RosterError(f"line {lineno}: automation account on the roster: {token}")
            target.append(low(token))
            display.setdefault(low(token), token)
            last_member = low(token) if section == "Subject areas" else None
        elif current is not None and section == "Subject areas" and last_member is not None:
            if s and last_member not in current["limited"]:
                current["limited"].append(last_member)
            for link in _LINK.findall(line):
                path = resolve(link)
                if path and path != doc_path:
                    current["limit_links"].setdefault(last_member, []).append(path)
        elif current is not None and section == "Subject areas":
            for link in _LINK.findall(line):
                path = resolve(link)
                if path:
                    current["links"].append(path)
    if not raw_areas:
        raise RosterError('no areas found under "## Subject areas"')
    areas: list[Area] = []
    core_id: str | None = None
    core_paths: list[str] = []
    seen_ids: set[str] = set()
    for raw in raw_areas:
        aid = slug(raw["title"])
        if not aid or aid in seen_ids:
            raise RosterError(f"duplicate or empty area heading: {clean(raw['title'], 60)!r}")
        seen_ids.add(aid)
        if raw["title"] == CORE_AREA_TITLE:
            core_id = aid
            core_paths = sorted({p for p in raw["links"] if not p.endswith("/")})
            pp, pf, mp, mf = [], [], [], []
        else:
            pp, pf, mp, mf = _area_paths(raw["links"])
        areas.append(
            Area(aid, raw["title"], tuple(raw["members"]), tuple(pp), tuple(pf), tuple(mp), tuple(mf), tuple(raw["limited"]),
                 tuple((m, tuple(sorted(set(v)))) for m, v in sorted(raw["limit_links"].items())))
        )
    return Roster(status, dict(source or {}), tuple(areas), core_id, tuple(core_paths), tuple(arch), display)


def roster_status_from_text(text: str) -> str:
    """A local file is a draft fixture unless it declares itself synthetic."""
    m = _STATUS_MARK.search(text[:2000])
    return "synthetic" if m and m.group(1) == "synthetic" else "draft-fixture"


# --------------------------------------------------------------------------
# Snapshot normalisation


def normalize_snapshot(snap: dict[str, Any]) -> dict[str, Any]:
    """Validate the minimum contract and lower-case every login."""
    if not isinstance(snap, dict) or snap.get("kind") not in ("pr", "design_issue"):
        raise InputError('snapshot needs kind "pr" or "design_issue"')
    for field in ("repo", "number", "state"):
        if field not in snap:
            raise InputError(f"snapshot is missing {field}")
    out = dict(snap)
    out["author"] = low(snap.get("author") or "")
    out["implementers"] = sorted({low(x) for x in snap.get("implementers") or []})
    out["co_committers"] = sorted({low(x) for x in snap.get("co_committers") or []})
    out["automation"] = sorted({low(x) for x in snap.get("automation") or []})
    out["pending"] = sorted({low(x) for x in snap.get("pending") or []})
    out["files"] = [dict(f) for f in snap.get("files") or []]
    out["reviews"] = [dict(r, login=low(r.get("login") or "")) for r in snap.get("reviews") or []]
    out["request_events"] = sorted(
        (
            dict(e, reviewer=low(e.get("reviewer") or ""), actor=low(e.get("actor") or ""))
            for e in snap.get("request_events") or []
        ),
        # Stable: events in the same second keep the order the timeline gave them.
        key=lambda e: str(e.get("at") or ""),
    )
    out["data_gaps"] = [dict(g) for g in snap.get("data_gaps") or []]
    out["arch_evidence"] = [dict(a) for a in snap.get("arch_evidence") or []]
    out["declarations"] = {k: list(v) for k, v in (snap.get("declarations") or {}).items()}
    out["labels"] = sorted({str(x) for x in snap.get("labels") or []})
    out["text_paths"] = [str(x) for x in snap.get("text_paths") or []]
    return out


def gap_kinds(snap: dict[str, Any]) -> set[str]:
    return {str(g.get("kind")) for g in snap["data_gaps"]}


# --------------------------------------------------------------------------
# Subjects


def validate_classifier(c: Any, snap: dict[str, Any], roster: Roster) -> dict[str, Any] | None:
    """Keep only what the contract allows and what the snapshot can confirm.

    Area ids must be in the roster catalogue. For a PR each cited path must be
    a changed path and each cited declaration must be one the collector found
    on a changed line of that file. A design issue has no changed paths, and
    its evidence may be a proposal: a cited path counts when the issue text
    names it, or when it is a path the roster itself lists for the cited area
    (the place the proposed work would go; marked as suggested). Everything
    else is dropped, including any field that is not in the schema.
    """
    if not isinstance(c, dict):
        return None
    ids = set(roster.area_ids)
    changed = {f.get("path") for f in snap["files"]}
    text_paths = set(snap.get("text_paths") or [])
    decls = snap["declarations"]
    dropped: list[str] = []
    evidence: dict[str, list[dict[str, Any]]] = {}
    for e in c.get("evidence") or []:
        if not isinstance(e, dict) or e.get("area_id") not in ids or not isinstance(e.get("path"), str):
            dropped.append("evidence: unknown area or malformed")
            continue
        path, decl = e["path"], e.get("declaration")
        proposed = suggested = False
        if snap["kind"] == "pr":
            if path not in changed:
                dropped.append("evidence: path not among changed paths")
                continue
        elif path in text_paths:
            proposed = True
        elif _SCOPE.fullmatch(path) and ".." not in path and any(
            roster.area(e["area_id"]).matches(q) for q in (path, path.rstrip("/") + "/")
        ):
            proposed = suggested = True
        else:
            dropped.append("evidence: path neither in the issue text nor one the roster lists for that area")
            continue
        if decl is not None:
            ok = isinstance(decl, str) and re.fullmatch(r"[^\s`@]{1,80}", decl) and (
                proposed or decl in decls.get(path, [])
            )
            if not ok:
                dropped.append("evidence: declaration not confirmed on a changed line")
                decl = None
        item = {"area_id": e["area_id"], "path": path, "declaration": decl, "proposed": proposed}
        if suggested:
            item["suggested"] = True
        if len(evidence.setdefault(e["area_id"], [])) < 2:
            evidence[e["area_id"]].append(item)
    primary = c.get("primary")
    if primary in ("unclear", "none-listed"):
        primary_out: str | None = None
        reason = f"classifier-{primary}"
    elif primary in ids and evidence.get(primary):
        primary_out, reason = primary, None
    else:
        primary_out, reason = None, "classifier-primary-without-valid-evidence"
    secondary = []
    for s in c.get("secondary") or []:
        if isinstance(s, dict) and s.get("area_id") in ids and evidence.get(s["area_id"]) and s["area_id"] != primary_out:
            secondary.append({"area_id": s["area_id"], "changes_review_because": clean(s.get("changes_review_because", ""), 200)})
        else:
            dropped.append("secondary: unknown area or no valid evidence")
    flags = []
    allowed = {"second-representation", "open-placement", "shared-abstraction"}
    for a in c.get("architecture_flags") or []:
        if not isinstance(a, dict) or a.get("trigger") not in allowed or not isinstance(a.get("path"), str):
            dropped.append("architecture flag: not allowed or malformed")
            continue
        if snap["kind"] == "pr" and a["path"] not in changed:
            dropped.append("architecture flag: path not among changed paths")
            continue
        if snap["kind"] != "pr" and a["path"] not in text_paths:
            dropped.append("architecture flag: path not found in the issue text")
            continue
        decl = a.get("declaration")
        if not (isinstance(decl, str) and (snap["kind"] != "pr" or decl in decls.get(a["path"], []))):
            decl = None
        flags.append({"trigger": a["trigger"], "path": a["path"], "declaration": decl, "source": "classifier"})
    return {
        "primary": primary_out,
        "primary_reason": reason,
        "secondary": secondary,
        "evidence": [x for items in evidence.values() for x in items],
        "architecture_flags": flags,
        "rationale": clean(c.get("rationale", ""), 200),
        "dropped": sorted(set(dropped)),
        "digest": str(c.get("input_sha256") or "unknown")[:64],
    }


def change_paths(snap: dict[str, Any]) -> list[str]:
    """The paths a change touches: a pull request's changed files (a renamed file under
    both its paths), or the library paths a design issue's text names."""
    if snap["kind"] != "pr":
        return sorted(set(snap.get("text_paths") or []))
    out: list[str] = []
    for f in snap["files"]:
        if f.get("generated"):
            continue
        for p in (f.get("path"), f.get("previous_path") if f.get("status") == "renamed" else None):
            if isinstance(p, str) and p and p not in out:
                out.append(p)
    return out


def topic_fit(area: Area, member: str, paths: list[str], in_area: Any = None) -> str:
    """Whether ``member``'s topic limit in ``area`` covers a change: within | outside | unclear.

    A limit covers the paths it links (a directory link covers everything under it).
    The change's paths in the area are compared with them: all covered is "within",
    none is "outside". A limit that links no paths, a change with no path in the area,
    or one partly covered is "unclear", which a maintainer decides. ``in_area`` says
    which paths are the area's (the core docs area lists its documents).
    """
    covered = area.limit_of(member)
    if member not in area.limited or not covered:
        return "unclear"

    def inside(p: str) -> bool:
        return any(p == c or (c.endswith("/") and (p.startswith(c) or p.rstrip("/") + "/" == c)) for c in covered)

    mine = [p for p in paths if (in_area or (lambda x: _in_area(area, x)))(p)]
    if not mine:
        return "unclear"
    hits = [inside(p) for p in mine]
    return "within" if all(hits) else "outside" if not any(hits) else "unclear"


def _in_area(area: Area, path: str) -> bool:
    return area.matches(path) or area.matches(path.rstrip("/") + "/")


def limit_fit(roster: Roster, member: str, paths: list[str]) -> str:
    """How ``member``'s topic limits fit a change: free | within | outside | unclear.

    "free" is someone with no topic limit. Otherwise each area where they have a limit
    and the change has a path is read with ``topic_fit``: all "within" is "within", all
    "outside" is "outside", and anything else, or no such area, is "unclear". The same
    check decides every role: subject (fresh, recorded, carried over or reopened),
    second reader, architecture and the core docs group.
    """
    areas = [a for a in roster.areas if member in a.limited]
    if not areas:
        return "free"
    core = set(roster.core_paths)

    def belongs(a: Area) -> Any:
        return (lambda p: p in core) if a.id == roster.core_area_id else (lambda p: _in_area(a, p))

    seen = [topic_fit(a, member, paths, belongs(a)) for a in areas if any(belongs(a)(p) for p in paths)]
    if seen and all(x == "within" for x in seen):
        return "within"
    if seen and all(x == "outside" for x in seen):
        return "outside"
    return "unclear"


def resolve_subjects(
    snap: dict[str, Any], roster: Roster, classifier: dict[str, Any] | None = None, subject_override: str | None = None,
) -> dict[str, Any]:
    """The primary subject and the material areas of an item, with the evidence.

    A pull request is read by its changed paths. A design issue has none: the library
    paths its text names stand in for them and are marked as proposed. A subject a
    maintainer set (``subject_override``, an area id) wins over both and over a
    classifier.
    """
    files = [f for f in snap["files"] if not f.get("generated")]
    paths = [str(f.get("path")) for f in files]
    proposed = snap["kind"] != "pr"
    if proposed:
        paths = sorted(set(snap["text_paths"]))

    def hits(a: Area, p: str, primary_only: bool = False) -> bool:
        test = a.matches_primary if primary_only else a.matches
        # In an issue's text a directory is often written without its trailing slash.
        return test(p) or (proposed and test(p.rstrip("/") + "/"))
    # A renamed file counts under its old path as well as its new one, so moving a
    # core document or a module does not hide the area it came from.
    for f in files:
        old = f.get("previous_path")
        if f.get("status") == "renamed" and isinstance(old, str) and old and old not in paths:
            paths.append(old)
    core_set = set(roster.core_paths)
    subject_areas = [a for a in roster.areas if a.id != roster.core_area_id]
    path_areas = sorted({a.id for a in subject_areas for p in paths if hits(a, p)})
    lib_areas = sorted({a.id for a in subject_areas for p in paths if hits(a, p, True)})
    core_hit = sorted(p for p in paths if p in core_set)
    unmapped = sorted(
        p
        for p in paths
        if p.startswith((LIB, TEST, EXAMPLES)) and p not in ROOT_FILES and not any(hits(a, p) for a in subject_areas)
    )
    flags: list[str] = []
    evidence: list[dict[str, Any]] = []
    primary: str | None = None
    reason: str | None = None
    c = validate_classifier(classifier, snap, roster) if classifier is not None else None
    noncore = [p for p in paths if p not in core_set]
    files_incomplete = "files" in gap_kinds(snap)

    if files_incomplete:
        reason = "changed-file-listing-incomplete"
    elif snap["kind"] == "pr" and paths and not noncore and roster.core_area_id:
        primary = roster.core_area_id
    elif c is None:
        cands = lib_areas or path_areas
        if len(cands) > 1:
            reason = "multiple-areas-no-classifier"
        elif unmapped:
            # Paths cannot say whether the listed area or the unlisted one is the subject.
            reason = "partly-unmapped" if cands else "subject-unmapped"
        elif len(cands) == 1:
            primary = cands[0]
        elif core_hit and roster.core_area_id:
            primary = roster.core_area_id  # core docs plus only unmapped non-library paths
        else:
            reason = "no-mapped-area" if paths else "no-paths-no-classifier"
    elif c["primary"] is None:
        reason = c["primary_reason"]
    else:
        allowed = set(path_areas) | ({roster.core_area_id} if core_hit and roster.core_area_id else set())
        # The paths a design issue names are hints at its subject, not its changed files.
        # On a pull request the classifier picks among the areas of the changed files: with
        # none, it cannot choose one (citing an unmapped file does not make an area).
        if not proposed and c["primary"] not in allowed:
            reason = "classifier-disagrees-with-paths" if path_areas else "no-mapped-area"
        elif not path_areas and unmapped:
            reason = "subject-unmapped"
        else:
            primary = c["primary"]
            evidence = c["evidence"]
            if snap["kind"] != "pr":
                flags.append("subject-advisory-until-maintainer-confirms")
    if unmapped:
        flags.append("unmapped-paths")
    if not evidence:
        for a in subject_areas:
            hit = sorted(p for p in paths if hits(a, p))
            if hit and (primary is None or a.id == primary or a.id in lib_areas):
                evidence.append({"area_id": a.id, "path": hit[0], "declaration": None, "proposed": proposed})
        for p in core_hit[:2]:
            evidence.append({"area_id": roster.core_area_id, "path": p, "declaration": None, "proposed": False})
    source = "classifier" if c is not None and primary is not None else "paths"
    if subject_override is not None and subject_override in roster.area_ids:
        # A maintainer's triage decision. The evidence stays what the item shows.
        primary, reason, source = subject_override, None, "maintainer"
        flags = [x for x in flags if x != "subject-advisory-until-maintainer-confirms"] + ["subject-set-by-maintainer"]
    material: set[str] = set(lib_areas)
    if primary:
        material.add(primary)
    if c:
        material |= {s["area_id"] for s in c["secondary"]}
    if core_hit and roster.core_area_id:
        material.add(roster.core_area_id)
    return {
        "primary": primary,
        "unclear_reason": reason,
        "material": sorted(material),
        "material_known": primary is not None,
        "path_areas": path_areas,
        "lib_areas": lib_areas,
        "core_hit": core_hit,
        "core_lines_changed": sum(
            int(f.get("additions") or 0) + int(f.get("deletions") or 0)
            for f in files
            if f.get("path") in core_set or (f.get("status") == "renamed" and f.get("previous_path") in core_set)
        ),
        "unmapped": unmapped,
        "evidence": evidence[:8],
        "source": source,
        "secondary": [x["area_id"] for x in c["secondary"]] if c else [],
        "rationale": c["rationale"] if c else "",
        "classifier": None if c is None else {"digest": c["digest"], "dropped": c["dropped"]},
        "classifier_arch_flags": c["architecture_flags"] if c else [],
        "flags": flags,
    }


# --------------------------------------------------------------------------
# Existing people on the item


def tombstoned(snap: dict[str, Any], ledger: dict[str, Any] | None) -> dict[str, str]:
    """Logins whose request on this item was deliberately removed or declined."""
    last: dict[str, dict[str, Any]] = {}
    for e in snap["request_events"]:
        if e.get("event") in ("review_requested", "review_request_removed") and e["reviewer"]:
            last[e["reviewer"]] = e

    def reviewed_after(login: str, at: Any) -> bool:
        return any(r["login"] == login and str(r.get("submitted_at") or "") > str(at or "") for r in snap["reviews"])

    out: dict[str, str] = {}
    for login, e in last.items():
        if e["event"] != "review_request_removed":
            continue
        if not reviewed_after(login, e.get("at")):
            out[login] = "removed-by-self" if e.get("actor") == login else "removed-by-other"
    for ev in _item_events(ledger, snap):
        login = low(ev.get("login") or "")
        if ev.get("event") in ("declined", "removed_self", "removed_other"):
            if not reviewed_after(login, ev.get("at")):
                out[login] = "ledger-" + ev["event"]
        elif ev.get("event") in ("reopened", "requested"):
            out.pop(login, None)
    return out


def _item_events(ledger: dict[str, Any] | None, snap: dict[str, Any]) -> list[dict[str, Any]]:
    if not ledger:
        return []
    key = (snap["repo"], snap["kind"], snap["number"])
    return [e for e in ledger.get("events") or [] if (e.get("repo"), e.get("kind"), e.get("number")) == key]


def holder_state(snap: dict[str, Any], login: str, since: str | None = None) -> str:
    """current | stale | partial | pending | unknown for an engaged reviewer.

    ``since`` is when the reviewer's role was last reopened: earlier reviews belong
    to an earlier round and do not count.
    """
    return review_status(snap, login, since)[0]


def review_status(snap: dict[str, Any], login: str, since: str | None = None) -> tuple[str, str | None]:
    """(holder state, verdict) of a reviewer in the current round.

    The verdict is "approved" or "changes_requested" once the reviewer has submitted
    Approve or Request changes in this round, and None while the review is
    outstanding: no review yet, only Comment reviews, a latest verdict that was
    dismissed, or a request made after the verdict (answered since by nothing, or by
    a Comment).

    On a pull request whose review list or timeline was not read in full, the state is
    "unknown" and there is no verdict: a review or a request on a page that was not
    read could withdraw or postdate any verdict seen, so the review counts as
    outstanding until a later pass reads the whole history.
    """
    if snap.get("kind") == "pr" and {str(g.get("kind")) for g in snap.get("data_gaps") or []} & {"reviews", "timeline"}:
        return "unknown", None
    head = snap.get("head_sha")
    # The latest request to this reviewer also starts a round, whether or not it is
    # still pending: a verdict given before it does not answer it. A request that was
    # withdrawn starts nothing. (GitHub clearing a request on a review is not an event.)
    asked: list[str] = []
    for e in sorted((e for e in snap["request_events"] if e.get("reviewer") == login), key=lambda e: str(e.get("at") or "")):
        if e.get("event") == "review_requested":
            asked.append(str(e.get("at") or ""))
        elif e.get("event") == "review_request_removed" and asked:
            asked.pop()
    start = max([str(since or "")] + asked)
    mine = [r for r in snap["reviews"] if r["login"] == login and str(r.get("submitted_at") or "") > start]
    # A dismissed review is a verdict that was withdrawn. If it is the latest one, an
    # older approval or change request is not put back in its place.
    settled = [r for r in mine if r.get("state") in ("APPROVED", "CHANGES_REQUESTED", "DISMISSED")]
    if settled:
        latest = max(settled, key=lambda r: (str(r.get("submitted_at") or ""), str(r.get("id") or "")))
        if latest["state"] == "DISMISSED":
            return "unknown", None
        verdict = "approved" if latest["state"] == "APPROVED" else "changes_requested"
        if not head or not latest.get("commit_id"):
            return "unknown", verdict
        return ("current" if latest["commit_id"] == head else "stale"), verdict
    if mine:
        return "partial", None
    return "pending", None


def engaged_people(snap: dict[str, Any], ledger: dict[str, Any] | None) -> dict[str, str]:
    """Humans already asked or already reviewing, with first engagement time."""
    first: dict[str, str] = {}

    def see(login: str, at: Any) -> None:
        if not login:
            return
        at = str(at or snap.get("created_at") or "")
        if login not in first or at < first[login]:
            first[login] = at

    requested_at = {}
    for e in snap["request_events"]:
        if e.get("event") == "review_requested":
            requested_at.setdefault(e["reviewer"], e.get("at"))
    for login in snap["pending"]:
        see(login, requested_at.get(login))
    for r in snap["reviews"]:
        see(r["login"], r.get("submitted_at"))
        if r["login"] in requested_at:
            see(r["login"], requested_at[r["login"]])
    for ev in _item_events(ledger, snap):
        if ev.get("event") in ("requested", "role_assigned", "reviewed"):
            see(low(ev.get("login") or ""), ev.get("at"))
    return first


# --------------------------------------------------------------------------
# Fair order and reproducible ties


def last_requested_at(ledger: dict[str, Any] | None, login: str) -> str | None:
    """Latest request to this person that was not removed before any review."""
    if not ledger:
        return None
    per_item: dict[tuple[Any, Any, Any], list[dict[str, Any]]] = {}
    for e in ledger.get("events") or []:
        if low(e.get("login") or "") == login:
            per_item.setdefault((e.get("repo"), e.get("kind"), e.get("number")), []).append(e)
    best: str | None = None
    for events in per_item.values():
        events = sorted(events, key=lambda e: str(e.get("at") or ""))
        for i, e in enumerate(events):
            if e.get("event") != "requested":
                continue
            nxt = events[i + 1] if i + 1 < len(events) else None
            if nxt is not None and nxt.get("event") in ("removed_self", "removed_other", "declined"):
                continue
            at = str(e.get("at") or "")
            if best is None or at > best:
                best = at
    return best


def tiebreak_digest(salt: str, repo: str, kind: str, number: Any, slot: str, login: str) -> str:
    """Keyed draw. The head SHA is deliberately not an input."""
    msg = "\n".join(["mel-router-tiebreak/v1", str(repo), f"{kind}#{number}", slot, low(login)])
    return hmac.new(salt.encode("utf-8"), msg.encode("utf-8"), hashlib.sha256).hexdigest()


def pick_least_recently_requested(pool: list[str], slot: str, snap: dict[str, Any], ctx: dict[str, Any]) -> dict[str, Any]:
    ledger = ctx.get("ledger")
    clocks = {m: last_requested_at(ledger, m) for m in pool}
    oldest = min(pool, key=lambda m: (clocks[m] is not None, clocks[m] or "", m))
    tied = sorted(m for m in pool if clocks[m] == clocks[oldest])
    base = {"state": SELECT, "pool": sorted(pool), "pool_size": len(pool)}
    if len(tied) == 1:
        return dict(base, login=tied[0], basis="least-recently-requested", clock=clocks[tied[0]])
    salt = ctx.get("tiebreak_salt")
    if not salt:
        return dict(base, state=POOL_ONLY, basis="tie-unresolved", tied=tied, reason="tie-break-salt-missing")
    draws = {m: tiebreak_digest(salt, snap["repo"], snap["kind"], snap["number"], slot, m) for m in tied}
    winner = min(tied, key=lambda m: draws[m])
    return dict(
        base,
        login=winner,
        basis="tie-break",
        clock=clocks[winner],
        tie={"tied": tied, "salt_id": ctx.get("tiebreak_salt_id"), "draws": {m: draws[m][:12] for m in tied}},
    )


def _cap(sel: dict[str, Any], strength: str, reasons: list[str]) -> dict[str, Any]:
    """Downgrade a named selection to a pool when inputs do not support a name."""
    if sel.get("state") != SELECT or strength == SELECT:
        return sel
    out = {k: v for k, v in sel.items() if k not in ("login", "tie", "clock")}
    out.update(state=POOL_ONLY, withheld=sorted(reasons))
    if "pool" not in out:
        out["pool"], out["pool_size"] = [sel["login"]], 1
    return out


# --------------------------------------------------------------------------
# Availability


def availability_view(availability: dict[str, Any] | None, now: str | None) -> tuple[Any, list[str]]:
    """Return (lookup, strength-capping reasons)."""
    if not availability:
        return (lambda m: None), ["availability-missing"]
    if availability.get("assumed_all") is True:
        return (lambda m: True), ["availability-assumed-not-real"]
    as_of, hours = availability.get("as_of"), availability.get("valid_for_hours")
    reasons: list[str] = []
    if availability.get("source") == "roster-default":
        reasons.append("availability-roster-default")  # listed means available unless marked away
    if not isinstance(as_of, str) or not isinstance(hours, (int, float)) or not isinstance(now, str):
        reasons.append("availability-undated")
    elif _hours_between(as_of, now) > float(hours) or _hours_between(as_of, now) < 0:
        reasons.append("availability-stale")
    table = {low(k): v for k, v in (availability.get("reviewers") or {}).items()}

    def lookup(m: str) -> bool | None:
        entry = table.get(m)
        return entry.get("available") if isinstance(entry, dict) and isinstance(entry.get("available"), bool) else None

    return lookup, reasons


def _hours_between(a: str, b: str) -> float:
    def parse(ts: str) -> datetime.datetime:
        if not re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", ts):
            raise InputError(f"timestamp must be UTC ISO-8601 with Z: {clean(ts, 40)!r}")
        return datetime.datetime.strptime(ts, "%Y-%m-%dT%H:%M:%SZ")

    return (parse(b) - parse(a)).total_seconds() / 3600.0


# --------------------------------------------------------------------------
# Architecture triggers. Who is asked, if anyone, is decided in ``route``.


def parse_arch_scopes(scopes: Any) -> dict[str, tuple[str, ...]]:
    """login -> approved paths, keeping only entries of the expected shape."""
    out: dict[str, tuple[str, ...]] = {}
    if not isinstance(scopes, dict):
        return out
    for login, paths in scopes.items():
        if not isinstance(login, str) or not _LOGIN.fullmatch(login) or not isinstance(paths, (list, tuple)):
            continue
        keep = tuple(q for q in paths if isinstance(q, str) and _SCOPE.fullmatch(q) and ".." not in q)
        if keep:
            out[low(login)] = keep
    return out


def scope_covers(prefixes: Iterable[str], path: str) -> bool:
    """A directory scope (ending in ``/``) covers what is under it; any other covers that file only."""
    return any(path == q or (q.endswith("/") and path.startswith(q)) for q in prefixes)


def architecture(snap: dict[str, Any], subjects: dict[str, Any]) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    """(the architecture slot's evidence, every trigger in order)."""
    triggers: list[dict[str, Any]] = []
    notes: list[dict[str, Any]] = []
    for a in snap["arch_evidence"]:
        item = {
            "trigger": str(a.get("trigger")),
            "path": clean(a.get("path", ""), 160),
            "declaration": clean(a["declaration"], 80) if a.get("declaration") else None,
            "detail": clean(a["detail"], 80) if a.get("detail") else None,
            "source": "deterministic",
        }
        # A signature line the hunk heuristic matched may be a line of a proof.
        item["clear"] = item["trigger"] in CLEAR_TRIGGERS and not (
            item["trigger"] == "shared-api-change" and item["detail"]
        )
        (notes if a.get("note_only") else triggers).append(item)
    triggers += [dict(t, clear=False) for t in subjects["classifier_arch_flags"]]
    uniq = {(t["trigger"], t["path"], t["declaration"], t.get("detail")): t for t in triggers}
    ordered = [uniq[k] for k in sorted(uniq, key=lambda k: (k[0], k[1], k[2] or "", k[3] or ""))]
    return {
        "state": TRIAGE if ordered else "NONE",
        "triggers": ordered[:12],
        "trigger_count": len(ordered),
        "notes": notes[:6],
        "decided_by": "maintainer" if ordered else None,
    }, ordered


# --------------------------------------------------------------------------
# Routing


def build_key(snap: dict[str, Any], roster: Roster, ctx: dict[str, Any], classifier_digest: str | None) -> dict[str, Any]:
    key: dict[str, Any] = {"repo": snap["repo"], "kind": snap["kind"], "number": snap["number"]}
    if snap["kind"] == "pr":
        key.update(head_sha=snap.get("head_sha"), base_ref=snap.get("base_ref"), base_sha=snap.get("base_sha"))
    else:
        key.update(revision=snap.get("text_sha256"))  # the title and body assessed
    availability = ctx.get("availability") or {}
    ledger = ctx.get("ledger") or {}
    key.update(
        text_sha256=snap.get("text_sha256"),
        roster_status=roster.status,
        roster_commit_sha=roster.source.get("commit_sha"),
        roster_blob_sha=roster.source.get("blob_sha"),
        policy_version=POLICY_VERSION,
        classifier=classifier_digest or "none",
        availability_as_of=availability.get("as_of"),
        ledger_seq=len(ledger.get("events") or []) if ctx.get("ledger") is not None else None,
        links_revision=(ctx.get("links") or {}).get("revision"),
    )
    return key


def _banner(roster: Roster) -> str | None:
    return {"draft-fixture": "FIXTURE: NOT APPROVED", "synthetic": "SYNTHETIC ROSTER"}.get(roster.status)


def subject_from_requests(
    snap: dict[str, Any], roster: Roster, material: Iterable[str], engaged: set[str], requesters: set[str],
) -> str | None:
    """The subject a maintainer chose by requesting a reviewer, when the paths leave it unclear.

    The first listed reviewer, still requested or engaged on the item, whom a person in
    ``requesters`` asked, and who is listed for exactly one of the item's areas, sets
    the subject to that area. Nobody else counts: the author, automation, and a
    reviewer listed for several of the areas (the choice would be a guess). The
    choice lasts while that request stands; a maintainer's ``subject`` overrides it.
    """
    areas = set(material) - {roster.core_area_id}
    seen: set[str] = set()
    for e in snap["request_events"]:
        who = e.get("reviewer") or ""
        if (e.get("event") != "review_requested" or who in seen or who not in engaged
                or e.get("actor") not in requesters or e.get("actor") == who):
            continue
        seen.add(who)
        mine = roster.areas_of(who) & areas
        if len(mine) == 1:
            return next(iter(mine))
    return None


def route(
    snapshot: dict[str, Any],
    roster: Roster,
    *,
    availability: dict[str, Any] | None = None,
    ledger: dict[str, Any] | None = None,
    links: dict[str, Any] | None = None,
    maintainers: Iterable[str] | None = None,
    classifier: dict[str, Any] | None = None,
    mode: str = "dry-run",
    now: str | None = None,
    tiebreak_salt: str | None = None,
    tiebreak_salt_id: str | None = None,
    item_record: dict[str, Any] | None = None,
    assume_design_marked: bool = False,
    replay: bool = False,
    accept: Iterable[str] | None = None,
    core_docs_group: bool = False,
    arch_scopes: dict[str, Iterable[str]] | None = None,
    subject_override: str | None = None,
    requesters: Iterable[str] | None = None,
) -> dict[str, Any]:
    """Decide the review slots for one item.

    ``core_docs_group`` is a maintainer's confirmation that a change to a core
    process document alters policy, key guidance, how people work, or what a
    template asks for. Without it the core docs group is never requested.

    ``arch_scopes`` maps an Architecture-list reviewer to the paths maintainers
    approved them to cover (a directory ends in ``/``). Without it nobody is named
    for the architecture role. ``subject_override`` is the area id a maintainer set
    as the primary subject. ``requesters`` are people who requested reviewers on the
    pull request and may label it (triage access or above): when its paths leave the
    subject unclear, a listed reviewer one of them requested sets it (see
    ``subject_from_requests``).
    """
    snap = normalize_snapshot(snapshot)
    accepted = {str(a) for a in accept or []}
    if accepted - ACCEPTABLE_ASSUMPTIONS:
        raise InputError("cannot accept: " + ", ".join(sorted(accepted - ACCEPTABLE_ASSUMPTIONS)))
    ctx: dict[str, Any] = {
        "availability": availability, "ledger": ledger, "links": links,
        "tiebreak_salt": tiebreak_salt, "tiebreak_salt_id": tiebreak_salt_id,
    }
    maintainer_set = {low(m) for m in maintainers or []}
    out: dict[str, Any] = {
        "schema": "routing-decision/v1",
        "banner": _banner(roster),
        "key": build_key(snap, roster, ctx, (classifier or {}).get("input_sha256")),
        "data_gaps": snap["data_gaps"],
        "not_evaluated": "approvals, merge readiness, the two-approval recommendation",
    }

    def stop(status: str, reason: str) -> dict[str, Any]:
        out.update(status=status, reason=reason)
        return out

    gaps = gap_kinds(snap)
    if "item" in gaps:
        return stop(BLOCKED, "item-unreadable")
    if "head-moved" in gaps:
        return stop(BLOCKED, "head-moved")
    if roster.status != "approved" and mode != "fixture":
        return stop(BLOCKED, "roster-not-approved")
    if snap["state"] != "open" and not replay:
        return stop(NOT_ROUTED, "closed-or-merged")
    if snap["kind"] == "pr" and snap.get("draft") and not replay:
        return stop(NOT_ROUTED, "draft")
    labels = set(snap["labels"])
    if BACKLOG_LABEL in labels and not replay:
        return stop(NOT_ROUTED, "backlog")
    flags: list[str] = []
    if snap["kind"] == "design_issue":
        # A design issue is routed once a maintainer marks it ready for review.
        if not replay:
            if DESIGN_LABEL not in labels:
                return stop(NOT_ROUTED, "not-a-design-issue")
            if READY_LABEL not in labels:
                return stop(NOT_ROUTED, "not-marked-ready-for-review")
        marked_by = low(snap.get("ready_marked_by") or "")
        if not (marked_by and marked_by in maintainer_set):
            if not assume_design_marked:
                return stop(NOT_ROUTED, "ready-label-not-set-by-a-maintainer")
            flags.append("ready-label-not-maintainer-verified")

    lookup, reasons = availability_view(availability, now)
    if roster.status == "draft-fixture":
        reasons.append("draft-roster-never-names-people")
    if ledger is None:
        reasons.append("ledger-missing")
    elif ledger.get("public_only"):
        reasons.append("ledger-public-only")
    for kind, why in (("timeline", "removals-unknown"), ("reviews", "reviewers-unknown"), ("pending", "pending-unknown")):
        if kind in gaps:
            reasons.append(why)
    accepted_assumptions = sorted(set(reasons) & accepted)
    reasons = [r for r in reasons if r not in accepted]
    strength = SELECT if not reasons else POOL_ONLY

    subjects = resolve_subjects(snap, roster, classifier, subject_override)
    members = set(roster.members)
    arch_list = set(roster.architecture)
    automation = set(snap["automation"])

    def auto(m: str) -> bool:
        return m in automation or is_automation_login(m)

    excluded_always = ({snap["author"]} | set(snap["implementers"])) - {""}
    first_engaged = {m: at for m, at in engaged_people(snap, ledger).items() if not auto(m) and m not in excluded_always}
    tomb = tombstoned(snap, ledger)
    engaged = set(first_engaged) - set(tomb)
    if snap["kind"] == "pr" and subjects["primary"] is None and subject_override is None:
        # Someone who already holds a role on record is not a choice of subject reviewer.
        holding = {low(v) for v in ((item_record or {}).get("holders") or {}).values() if isinstance(v, str)}
        chosen = subject_from_requests(
            snap, roster, subjects["material"], engaged - holding, {low(r) for r in requesters or []})
        if chosen is not None:
            subjects = resolve_subjects(snap, roster, classifier, chosen)
            subjects["source"] = "maintainer-request"
            subjects["flags"] = [x for x in subjects["flags"] if x != "subject-set-by-maintainer"] + [
                "subject-from-maintainer-request"]
    flags += subjects.pop("flags")
    record = item_record or {}
    reopened = set(record.get("reopened_roles") or [])

    # A reopen that could not be carried out (its request failed or was withheld, or
    # nobody could be named for an empty role) is on record and is taken up again by
    # the next pass that is not scoped to other roles.
    waiting = record.get("pending_reopen") if isinstance(record.get("pending_reopen"), dict) else {}
    pending_reopen = {r: v if isinstance(v, dict) else {} for r, v in waiting.items() if r in ROLES}

    def role_reopened(role: str) -> bool:
        return role in reopened or "all" in reopened or (role in pending_reopen and not reopened)

    def reopen_request_sent(role: str, login: str) -> bool:
        saved = pending_reopen.get(role)
        return bool(saved and not reopened and any(
            e.get("event") == "review_requested" and e.get("reviewer") == login
            and str(e.get("at") or "") >= str(saved.get("at") or "~")
            for e in snap["request_events"]
        ))

    def can_replace(role: str, login: str) -> bool:
        return role_reopened(role) and not reopen_request_sent(role, login)

    # Someone with a topic limit may be requested only where it clearly covers the change.
    limited = roster.topic_limited
    paths_changed = change_paths(snap)
    fits: dict[str, str] = {}

    def fit_of(m: str) -> str:
        if m not in fits:
            fits[m] = limit_fit(roster, m, paths_changed) if m in limited else "free"
        return fits[m]

    def fits_topic(m: str) -> bool:
        return fit_of(m) in ("free", "within")

    def unclear(m: str) -> bool:
        return fit_of(m) == "unclear"

    def eligible_replacement(m: str) -> bool:
        return lookup(m) is True and fits_topic(m)

    # The reviewer recorded for each role by an earlier pass stays in that role. One
    # whose request was removed, who left the roster or who became the author gives
    # the role up; one with no request on the item (it failed, say) is asked again.
    recorded = {k: low(v) for k, v in (record.get("holders") or {}).items() if k in ("subject", "second_reader") and v}
    recorded_core = {low(x) for x in record.get("core_docs") or []}
    rounds = {k: str(v) for k, v in (record.get("rounds") or {}).items() if v}
    holders: dict[str, str] = {}
    retry: dict[str, str] = {}
    recorded_dropped: dict[str, str] = {}
    for role, login in sorted(recorded.items()):
        if login in holders.values() or login in retry.values():
            recorded_dropped[role] = "recorded-twice"
        elif login in tomb:
            recorded_dropped[role] = "request-removed"
        elif login not in members:
            recorded_dropped[role] = "not-on-roster"
        elif login in excluded_always or auto(login):
            recorded_dropped[role] = "is-author-or-automation"
        elif login in engaged:
            holders[role] = login
        else:
            retry[role] = login
    # The architecture role is recorded the same way. Its reviewer comes from the
    # Architecture list and may hold another role as well.
    recorded_arch = low((record.get("holders") or {}).get("architecture") or "")
    arch_holder: str | None = None
    if recorded_arch:
        if recorded_arch in tomb:
            recorded_dropped["architecture"] = "request-removed"
        elif recorded_arch not in arch_list:
            recorded_dropped["architecture"] = "not-on-roster"
        elif recorded_arch in excluded_always or auto(recorded_arch):
            recorded_dropped["architecture"] = "is-author-or-automation"
        elif recorded_arch in engaged:
            arch_holder = recorded_arch
        else:
            retry["architecture"] = recorded_arch
    offroster: list[str] = []
    extra_engaged: list[str] = []
    independence: dict[str, str] = {}
    primary = subjects["primary"]
    material = set(subjects["material"])
    is_core_primary = primary is not None and primary == roster.core_area_id
    # A maintainer confirms that a core docs change alters policy or guidance, for the
    # revision they looked at. The confirmation is on record with that head and holds
    # for it only: on another head the change that was confirmed may be gone.
    confirmed = core_docs_group or bool(
        snap.get("head_sha") and record.get("core_docs_confirmed_head") == snap.get("head_sha")
    )
    # Only a confirmed change is the group's to review, and then its requests fill the
    # subject slot. An incidental edit gets the usual subject review.
    group_is_subject = is_core_primary and confirmed

    for login in sorted(engaged, key=lambda m: (first_engaged[m], m)):
        if login not in members and login not in arch_list:
            offroster.append(login)
        elif login in holders.values() or login == arch_holder:
            continue  # asked for architecture only: that request covers no other role
        elif login not in members:
            extra_engaged.append(login)  # on the Architecture list only
        elif ("subject" not in holders and "subject" not in retry and primary and not group_is_subject
              and login in roster.area(primary).members
              and (not role_reopened("subject") or eligible_replacement(login))):
            holders["subject"] = login
        elif group_is_subject and login in roster.area(primary).members:
            continue  # accounted for in the fan-out
        elif ("second_reader" not in holders and "second_reader" not in retry
              and (not role_reopened("second_reader") or eligible_replacement(login))):
            holders["second_reader"] = login
            if primary is None:
                independence[login] = "unknown"
            else:
                independence[login] = "in-area" if roster.areas_of(login) & material else "outside"
        else:
            extra_engaged.append(login)

    # A completed request needs a new eligible reviewer if its holder is now away
    # or their topic limit prevents asking them again. A new topic limit does
    # not invalidate an outstanding request, and the core docs group handles
    # its own fan-out.
    vacated: list[tuple[str, str]] = []
    for role in ("subject", "second_reader"):
        login = holders.get(role)
        if not login or not can_replace(role, login):
            continue
        if lookup(login) is False:
            why = "unavailable"
        elif login not in snap["pending"] and not fits_topic(login) and not (role == "subject" and group_is_subject):
            why = "topic-limited"
            if unclear(login):
                flags.append("topic-limited-reviewer-not-requested")
        else:
            continue
        del holders[role]
        recorded_dropped[role] = why
        vacated.append((role, login))
    # Someone already requested on the item (by a maintainer, say) takes a role given
    # up this way before anyone new is asked. The other role keeps its reviewer.
    for role, _ in vacated:
        for login in list(extra_engaged):
            if login not in members or not eligible_replacement(login):
                continue
            if role == "subject" and not (primary and not group_is_subject and login in roster.area(primary).members):
                continue
            holders[role] = login
            extra_engaged.remove(login)
            if role == "second_reader" and primary is not None:
                independence[login] = "in-area" if roster.areas_of(login) & material else "outside"
            break
    extra_engaged += [login for _, login in vacated]
    def open_to(m: str) -> bool:
        return (
            m in members and not auto(m) and m not in excluded_always and m not in engaged
            and m not in tomb and lookup(m) is True
        )

    def eligible(m: str) -> bool:
        return open_to(m) and fits_topic(m)

    def held(login: str, role: str | None = None, **extra: Any) -> dict[str, Any]:
        state, verdict = review_status(snap, login, rounds.get(role) if role else None)
        out_slot = {"state": HELD, "login": login, "holder_state": state}
        if verdict:
            out_slot["verdict"] = verdict
        return dict(out_slot, **extra)

    def again(role: str) -> dict[str, Any] | None:
        """The recorded reviewer of a role whose request is not on the item, if still eligible."""
        login = retry.get(role)
        if not login:
            return None
        if not eligible(login):
            recorded_dropped[role] = "topic-limited" if not fits_topic(login) else "unavailable"
            if unclear(login) and open_to(login):
                flags.append("topic-limited-reviewer-not-requested")
            del retry[role]
            return None
        return {"state": SELECT, "login": login, "basis": "recorded", "pool": [login], "pool_size": 1}

    # Subject specialist, with carryover.
    carry: dict[str, Any] = {"applied": False, "reason": "no-maintainer-confirmed-link"}
    if snap["kind"] != "pr":
        carry = {"applied": False, "reason": "not-a-pr"}
    link = None
    for rec in (links or {}).get("records") or []:
        if rec.get("pr") == snap["number"] and snap["kind"] == "pr" and low(rec.get("confirmed_by") or "") in maintainer_set:
            link = rec
    candidates = [c for c in snap.get("link_candidates") or []][:5]
    if link is None and candidates:
        carry["candidates"] = candidates

    carry_login: str | None = None
    if link is not None and primary is not None:
        r = low(link.get("confirmed_subject_reviewer") or "")
        design = link.get("design") or {}
        needs_eligibility = r not in engaged or ("subject", r) in vacated
        checks = (
            (link.get("confirmed_area_id") != primary, "topic-no-longer-fits"),
            (r not in roster.area(primary).members, "not-on-roster-for-area"),
            (r in excluded_always, "is-author-or-implementer"),
            (auto(r), "automation"),
            (r in tomb, "request-removed-on-this-item"),
            (needs_eligibility and fit_of(r) == "outside", "topic-limited"),
            (needs_eligibility and unclear(r), "topic-limit-unclear"),
            (needs_eligibility and lookup(r) is not True, "unavailable-or-unknown"),
        )
        why = next((msg for cond, msg in checks if cond), None)
        if why == "topic-limit-unclear" and lookup(r) is True:
            flags.append("topic-limited-reviewer-not-requested")
        carry = {"applied": why is None, "reason": why, "design_issue": design.get("issue")}
        if why is None:
            carry_login = r
            current = snap.get("linked_design_sha256")
            if design.get("title_body_sha256") and current and design["title_body_sha256"] != current:
                flags.append("design-revised-since-confirmation")
    elif link is not None:
        carry = {"applied": False, "reason": "subject-unclear", "design_issue": (link.get("design") or {}).get("issue")}

    subject_again = again("subject")
    second_again = again("second_reader")

    def on_record(role: str) -> bool:
        return role in holders and recorded.get(role) == holders[role]

    if carry_login and carry_login in engaged and not group_is_subject:
        # The confirmed reviewer is already on the item. Carryover fills an open subject
        # role only: a role an earlier pass recorded, held or awaiting its request, stays
        # with its reviewer, and a recorded second reader is not moved out of that role.
        if on_record("second_reader") and holders["second_reader"] == carry_login:
            if not on_record("subject") and not subject_again:
                carry = dict(carry, applied=False, reason="reviewer-holds-the-second-reader-role")
                carry_login = None
        elif not on_record("subject") and not subject_again:
            prior = holders.get("subject")
            holders["subject"] = carry_login
            if carry_login in extra_engaged:
                extra_engaged.remove(carry_login)
            if holders.get("second_reader") == carry_login:
                del holders["second_reader"]
            if prior and prior != carry_login:
                if "second_reader" not in holders and not second_again:
                    holders["second_reader"] = prior
                    independence[prior] = "in-area"
                else:
                    extra_engaged.append(prior)
    # A reviewer with a topic limit in the subject's area is a candidate for the subject
    # review when the limit clearly covers the change, and is left out when it clearly
    # does not. Otherwise (a limit that links no paths, a change partly inside it) a
    # maintainer decides: such a reviewer who is not on the item is noted on every pass,
    # however the subject role was filled, so that the note does not come and go.
    passed_over = bool(primary) and not group_is_subject and any(
        open_to(m) and unclear(m) for m in roster.area(primary).members)
    if passed_over:
        flags.append("topic-limited-reviewer-not-requested")
    if "subject" in holders:
        subject = held(holders["subject"], "subject")
        if carry_login and holders["subject"] != carry_login:
            carry = dict(carry, applied=False, reason="subject-slot-already-held")
    elif subject_again:
        subject = _cap(subject_again, strength, reasons)
        if carry_login and subject_again["login"] != carry_login:
            carry = dict(carry, applied=False, reason="subject-slot-already-held")
    elif primary is None:
        subject = {"state": TRIAGE, "reason": "subject-unclear: " + str(subjects["unclear_reason"])}
    elif group_is_subject:
        subject = {"state": "FILLED_BY_FANOUT"}
    elif not roster.area(primary).members:
        subject = {"state": TRIAGE, "reason": "area-has-no-reviewers"}
    elif carry_login:
        subject = _cap(
            {"state": SELECT, "login": carry_login, "basis": "carryover", "pool": [carry_login], "pool_size": 1},
            strength, reasons,
        )
    else:
        pool = [m for m in roster.area(primary).members
                if eligible(m) and m != retry.get("second_reader")]
        if not pool:
            subject = {"state": TRIAGE, "reason": "only-topic-limited-reviewers" if passed_over else "area-exhausted"}
        else:
            subject = _cap(pick_least_recently_requested(pool, "subject", snap, ctx), strength, reasons)
            if len(pool) == 1:
                flags.append("sole-subject-candidate")

    # Core-process docs fan-out. The full group is asked only when the change alters
    # policy or guidance, which a maintainer confirms; until then only people already
    # on the item are listed. A confirmation on record for this head keeps the group's
    # line as it was and lets a request that did not go through be made again; it asks
    # nobody new.
    fanout: list[dict[str, Any]] = []
    core_group: dict[str, Any] = {"state": "NOT_TRIGGERED"}
    if snap["kind"] == "pr" and subjects["core_hit"] and roster.core_area_id:
        core_group = {"state": "CONFIRMED"} if confirmed else {"state": TRIAGE, "reason": "core-docs-change-unconfirmed"}
        for m in roster.area(roster.core_area_id).members:
            if m in excluded_always or auto(m):
                continue
            if m in tomb:
                fanout.append({"login": m, "state": "SKIP", "reason": "request-removed"})
            elif m in engaged:
                # As the subject review of a confirmed change, the group shares that role's round.
                fanout.append(held(m, "subject" if group_is_subject else "core_docs"))
            elif not core_docs_group and not (confirmed and m in recorded_core):
                continue
            elif not fits_topic(m):
                fanout.append({"login": m, "state": "SKIP", "reason": "topic-limited"})
                if lookup(m) is True and unclear(m):
                    flags.append("topic-limited-reviewer-not-requested")
            elif lookup(m) is False:
                fanout.append({"login": m, "state": "SKIP", "reason": "unavailable"})
            else:
                known = lookup(m) is True
                fanout.append(
                    {"login": m, "state": SELECT if strength == SELECT and known else POOL_ONLY,
                     "availability": "available" if known else "unknown"}
                )
    # Core docs as the primary subject is covered only if the fan-out reaches someone.
    if subject.get("state") == "FILLED_BY_FANOUT" and not any(x["state"] in (HELD, SELECT, POOL_ONLY) for x in fanout):
        subject = {"state": TRIAGE, "reason": "no-eligible-core-reviewer" if confirmed else "core-docs-change-unconfirmed"}

    # Independent second reader.
    chosen = {subject["login"]} if subject.get("state") == SELECT else set()
    chosen |= {f["login"] for f in fanout if f["state"] in (SELECT, POOL_ONLY)}
    base = [m for m in roster.members if eligible(m) and m not in chosen]
    outside = [m for m in base if not (roster.areas_of(m) & material)]
    shadow = {
        "outside_all_material": len(outside) if primary else None,
        "outside_lib_areas_lower_bound": len([m for m in base if not (roster.areas_of(m) & set(subjects["lib_areas"]))]),
        "outside_primary_only": len([m for m in base if primary not in roster.areas_of(m)]) if primary else None,
        "full_roster": len(base),
    }
    if "second_reader" in holders:
        login = holders["second_reader"]
        if login not in independence and primary is not None:
            independence[login] = "in-area" if roster.areas_of(login) & material else "outside"
        second = held(login, "second_reader", independence=independence.get(login, "unknown"))
        if independence.get(login) == "in-area":
            flags.append("second-reader-in-material-area")
    elif second_again and second_again["login"] not in chosen:
        second = _cap(second_again, strength, reasons)
    elif primary is None:
        second = {"state": TRIAGE, "reason": "material-areas-unknown"}
    else:
        if len(outside) >= 2:
            pool, tier = outside, "outside-all-material"
        else:
            pool, tier = base, "full-roster-fallback"
            flags.append("second-reader-not-independent-by-construction")
        if not pool:
            second = {"state": TRIAGE, "reason": "no-eligible-second-reader"}
        else:
            second = _cap(pick_least_recently_requested(pool, "second_reader", snap, ctx), strength, reasons)
        second["tier"] = tier
    second["pool_sizes"] = shadow
    if primary and not group_is_subject and not roster.area(primary).members and second.get("state") in (SELECT, POOL_ONLY):
        second["note"] = "not a subject review: the primary area has no listed reviewers"

    # Architecture review, when a trigger matches. An Architecture-list reviewer whose
    # approved scope covers a clear trigger is asked, in the usual rotation. A trigger
    # that is not clear, one nobody's scope covers, or one found while no scopes are
    # configured goes to a maintainer with the evidence. Reopening the architecture
    # role is a maintainer's confirmation of the triggers reported.
    arch_info, triggers = architecture(snap, subjects)
    scopes = parse_arch_scopes(arch_scopes)
    confirmed_triggers = "architecture" in reopened or ("architecture" in pending_reopen and not reopened)
    usable = [t for t in triggers if t["clear"] or confirmed_triggers]

    def covering(m: str) -> list[dict[str, Any]]:
        """The usable triggers inside m's approved scope."""
        return [t for t in usable if scope_covers(scopes.get(m) or (), t["path"])]

    def covers(m: str) -> bool:
        return bool(covering(m))

    def partial(m: str) -> bool:
        return len(covering(m)) < len(usable)

    def arch_open(m: str) -> bool:
        return (
            m in arch_list and not auto(m) and m not in excluded_always and m not in engaged and m not in tomb
            and eligible_replacement(m)
        )

    if arch_holder and can_replace("architecture", arch_holder):
        why = None
        if lookup(arch_holder) is False:
            why = "unavailable"
        elif arch_holder not in snap["pending"]:
            if not fits_topic(arch_holder):
                why = "topic-limited"
                if unclear(arch_holder):
                    flags.append("topic-limited-reviewer-not-requested")
            elif not covers(arch_holder):
                why = "out-of-scope"
        if why is not None:
            recorded_dropped["architecture"] = why
            if arch_holder not in holders.values():
                extra_engaged.append(arch_holder)
            arch_holder = None

    if arch_holder is None and usable:
        # Someone already on the item whose approved scope covers the trigger covers the
        # role: nobody is asked twice. A person with no other role comes first.
        # After a reopen gave the role up, it does not go to someone else who is marked
        # unavailable, as for the subject and second reader roles: that request would
        # only be withheld again.
        gave_up = role_reopened("architecture")
        on_item = sorted(
            (m for m in engaged if m in arch_list and covers(m) and m != recorded_arch
             and (not gave_up or eligible_replacement(m))),
            key=lambda m: (partial(m), m in holders.values(), first_engaged[m], m),
        )
        if on_item:
            arch_holder = on_item[0]
            if arch_holder in extra_engaged:
                extra_engaged.remove(arch_holder)
    arch_again = retry.get("architecture")
    if arch_again and not (arch_open(arch_again) and covers(arch_again)):
        # A recorded request is made again only while the reviewer may still be asked and
        # their approved scope still covers a trigger (scopes can be changed or removed).
        recorded_dropped["architecture"] = (
            "topic-limited" if not fits_topic(arch_again) else "unavailable" if not arch_open(arch_again) else "out-of-scope")
        arch_again = None
    if arch_holder:
        arch_slot = held(arch_holder, "architecture")
    elif arch_again:
        arch_slot = _cap(
            {"state": SELECT, "login": arch_again, "basis": "recorded", "pool": [arch_again], "pool_size": 1},
            strength, reasons,
        )
    elif not triggers:
        arch_slot = {"state": "NONE"}
    elif not usable:
        arch_slot = {"state": TRIAGE, "reason": "trigger-not-clear"}
    elif not scopes:
        arch_slot = {"state": TRIAGE, "reason": "architecture-scopes-not-configured"}
    else:
        taken = chosen | ({second["login"]} if second.get("state") == SELECT else set())
        pool = [m for m in roster.architecture if covers(m) and arch_open(m)]
        if any(covers(m) and unclear(m) and lookup(m) is True and m not in engaged for m in roster.architecture):
            flags.append("topic-limited-reviewer-not-requested")
        # Someone whose scope covers every trigger comes first. A trigger left outside
        # the scope of whoever is asked stays with a maintainer (below).
        pool = [m for m in pool if not partial(m)] or pool
        # Prefer someone not already asked for another role on this pass. If only such
        # people remain, one request covers both roles.
        pool = [m for m in pool if m not in taken] or pool
        if not pool:
            arch_slot = {"state": TRIAGE, "reason": "no-eligible-architecture-reviewer"}
        else:
            arch_slot = _cap(pick_least_recently_requested(pool, "architecture", snap, ctx), strength, reasons)
    arch = dict(arch_info, **arch_slot)
    named = arch.get("login") if arch.get("state") in (SELECT, HELD) else None
    if named and usable and scopes and named in arch_list:
        # Coverage is per trigger: the report cites what the reviewer's scope covers, and
        # each trigger outside it (or not clear) is left for a maintainer.
        mine = covering(named)
        arch["covered"] = mine[:12]
        arch["uncovered"] = [t for t in triggers if t not in mine][:12]
    arch["decided_by"] = "maintainer" if arch["state"] == TRIAGE else None if arch["state"] == "NONE" else "rules"

    # One entry per person, with every role they would cover.
    roles: dict[str, list[str]] = {}
    for role, slot in (("subject", subject), ("second_reader", second), ("architecture", arch)):
        if slot.get("state") in (SELECT, HELD) and slot.get("login"):
            roles.setdefault(slot["login"], []).append(role)
    for f in fanout:
        if f["state"] in (SELECT, HELD, POOL_ONLY):
            roles.setdefault(f["login"], []).append("core_docs")
            if group_is_subject and "subject" not in roles[f["login"]]:
                roles[f["login"]].append("subject (carryover)" if f["login"] == carry_login else "subject")
    named_new = sorted(
        {s["login"] for s in (subject, second, arch) if s.get("state") == SELECT}
        | {f["login"] for f in fanout if f["state"] == SELECT}
    )
    pool_slots = sum(1 for s in (subject, second, arch) if s.get("state") == POOL_ONLY)
    fanout_pool = sum(1 for f in fanout if f["state"] == POOL_ONLY)
    for login in named_new:
        if (login in excluded_always or auto(login) or login not in (members | arch_list) or login in engaged
                or login in tomb
                # Someone with a topic limit is named only for a change the limit clearly covers.
                or not fits_topic(login)):
            raise AssertionError(f"policy invariant violated for {login}")
    ever = {low(x) for x in record.get("ever_proposed") or []}
    would_add_after_reopen: list[str] = []
    left_for_next_run: list[str] = []
    by_role = {
        "subject": {subject["login"]} if subject.get("state") == SELECT else set(),
        "second_reader": {second["login"]} if second.get("state") == SELECT else set(),
        "architecture": {arch["login"]} if arch.get("state") == SELECT else set(),
        "core_docs": {x["login"] for x in fanout if x["state"] == SELECT},
    }
    # A recorded selection whose request is not on the item is made again on any pass.
    recorded_again = {
        s["login"] for s in (subject, second, arch) if s.get("state") == SELECT and s.get("basis") == "recorded"
    } | (by_role["core_docs"] & recorded_core)
    if "all" in reopened:
        allowed: set[str] = set(named_new)
    elif reopened:
        # Reopening a role routes that role and no other, on a first pass as much as on
        # a rerun: a missing request for another role waits for an ordinary run.
        # Confirming the core docs group is the reopening of that role.
        allowed = set().union(*(by_role.get(r, set()) for r in reopened))
    elif record.get("routed_once"):
        # After a first routing a rerun adds nobody unless something was reopened.
        allowed = recorded_again.union(*(by_role[r] for r in pending_reopen))
    else:
        allowed = set(named_new)
    additions = [m for m in named_new if m in allowed]
    # A reopened role asks its reviewer for another look, unless a request to them is
    # still outstanding. Someone with a topic limit, or whom the router may not request
    # at all, is left to a maintainer. "reopen" on the slot says what became of it, so
    # that a request held back only for now ("withheld") or that fails stays on record.
    rerequests: list[str] = []

    def another_look(role: str, login: str) -> str:
        """What a reopened role does about a reviewer who holds it."""
        if reopen_request_sent(role, login):
            # The request did go out after the reopen was recorded (the pass that sent
            # it could not complete its record). Whatever the reviewer has done since,
            # they are not asked a second time.
            return "sent"
        if login in snap["pending"]:
            return "outstanding"
        if not fits_topic(login):
            if unclear(login):
                flags.append("topic-limited-reviewer-not-requested")
            return "topic-limited"
        if login not in members and login not in arch_list:
            return "not-requestable"
        if role == "architecture" and not covers(login):
            # Their approved scope no longer covers a trigger (or scopes were removed):
            # whether to ask them again is a maintainer's call.
            return "not-requestable"
        if lookup(login) is True and strength == SELECT:
            if login not in rerequests:
                rerequests.append(login)
            return "rerequest"
        return "withheld"

    for role, slot in (("subject", subject), ("second_reader", second), ("architecture", arch)):
        if not role_reopened(role):
            continue
        explicit = role in reopened or "all" in reopened
        filling = not explicit and bool(pending_reopen[role].get("empty"))
        if role == "architecture" and slot.get("state") in ("NONE", TRIAGE) and not (
            "architecture" in reopened or role in pending_reopen
        ):
            continue  # "all" reopens this role only where there is someone to ask
        # On a confirmed core docs change the group is the subject review, and its
        # reviewers share the subject role's round. That holds too when one of them was
        # recorded for the subject role before the group was confirmed: a reopen that
        # asked only that reviewer would start a new round for the others unasked.
        group = [x for x in fanout if x["state"] == HELD] if role == "subject" and group_is_subject else []
        if slot.get("state") == "FILLED_BY_FANOUT" or (slot.get("state") == HELD and group and not filling):
            # The reopen is for each group reviewer already on the item. One whose first
            # request is still to be made is asked by the group's own retry.
            if not group:
                slot["reopen"] = "fill"
            elif filling:
                slot["reopen"] = "filled"
            else:
                slot["reopen"] = "group"
                for x in group:
                    x["reopen"] = another_look(role, x["login"])
                    if x["reopen"] == "rerequest":
                        x["rerequest"] = True
                if slot.get("state") == HELD:
                    mine = next((x for x in group if x["login"] == slot["login"]), None)
                    if mine is None:
                        # The recorded reviewer is not in the group: asked like the rest.
                        slot["reopen_self"] = another_look(role, slot["login"])
                        slot["rerequest"] = slot["reopen_self"] == "rerequest"
                    elif mine.get("rerequest"):
                        slot["rerequest"] = True
        elif slot.get("state") != HELD:
            slot["reopen"] = "fill"
        elif filling:
            # The reopen was to fill an empty role, and someone holds it now.
            slot["reopen"] = "filled"
        else:
            slot["reopen"] = another_look(role, slot["login"])
            if slot["reopen"] == "rerequest":
                slot["rerequest"] = True
    # What a scoped run leaves out and an ordinary run then requests: everything on a
    # pull request not routed before, a recorded request that is missing on a routed one.
    left_for_next_run = [
        m for m in named_new if m not in allowed and (not record.get("routed_once") or m in recorded_again)
    ]
    if record.get("routed_once"):
        would_add_after_reopen = [m for m in named_new if m not in ever and m not in allowed and m not in recorded_again]

    needs_refresh = sorted(m for m in engaged if m in members and holder_state(snap, m) == "stale")
    if engaged & set(snap["co_committers"]):
        flags.append("reviewer-also-committed")
    if offroster:
        flags.append("offroster-engaged")
        if any(snap.get("request_origins", {}).get(m) == "codeowners" for m in offroster):
            flags.append("codeowners-roster-mismatch")
    out.update(
        status=ROUTED,
        strength=strength,
        strength_capped_by=sorted(set(reasons)),
        accepted_assumptions=accepted_assumptions,
        subjects=subjects,
        slots={"subject": subject, "core_docs": fanout, "core_docs_group": core_group, "second_reader": second,
               "architecture": arch},
        carryover=carry,
        roles={m: roles[m] for m in sorted(roles)},
        offroster_engaged=sorted(offroster),
        extra_engaged=sorted(extra_engaged),
        tombstoned={m: tomb[m] for m in sorted(tomb)},
        needs_refresh=needs_refresh,
        additions=additions,
        would_add_after_reopen=would_add_after_reopen,
        left_for_next_run=left_for_next_run,
        rerequests=rerequests,
        recorded_dropped={r: recorded_dropped[r] for r in sorted(recorded_dropped)},
        new_requests_count=len(named_new) + pool_slots + fanout_pool,
        flags=sorted(set(flags)),
    )
    return out


# --------------------------------------------------------------------------
# Rendering (maintainer-only; no raw diff; no mentions)


def render(decision: dict[str, Any], roster: Roster) -> str:
    def who(login: str) -> str:
        return "`" + clean(roster.show(login), 60) + "`"

    def people(logins: Iterable[str]) -> str:
        items = [who(m) for m in logins]
        return ", ".join(items) if items else "none"

    key = decision["key"]
    out: list[str] = []
    if decision.get("banner"):
        out.append(decision["banner"])
    label = "PR" if key["kind"] == "pr" else "design issue"
    out.append(f"Item         {clean(key['repo'], 80)} {label} {key['number']}")
    if key["kind"] == "pr":
        out.append(f"Key          head {key.get('head_sha')}  base {clean(key.get('base_ref'), 60)} {key.get('base_sha')}")
    else:
        out.append(f"Key          revision {key.get('revision')}")
    out.append(
        f"             text {key.get('text_sha256')}  roster {key.get('roster_status')} "
        f"{key.get('roster_commit_sha') or '-'}  policy {key['policy_version']}  classifier {key['classifier']}"
    )
    gaps = decision.get("data_gaps") or []
    out.append("Data gaps    " + ("; ".join(clean(f"{g.get('kind')}: {g.get('detail')}", 160) for g in gaps) or "none"))
    if decision["status"] != ROUTED:
        out.append(f"Status       {decision['status']}: {decision['reason']}")
        out.append(f"Not evaluated: {decision['not_evaluated']}.")
        return "\n".join(out) + "\n"
    sub = decision["subjects"]
    primary = sub["primary"] or f"UNCLEAR ({sub['unclear_reason']})"
    out.append(f"Subject      primary: {primary}   material: {', '.join(sub['material']) or 'unknown'}")
    for e in sub["evidence"]:
        decl = f" :: {clean(e['declaration'], 80)}" if e.get("declaration") else ""
        tag = " (proposed, unverified)" if e.get("proposed") else ""
        out.append(f"Evidence     {e['area_id']}: {clean(e['path'], 160)}{decl}{tag}")
    if sub["unmapped"]:
        out.append(f"Unmapped     {len(sub['unmapped'])} path(s), e.g. {clean(sub['unmapped'][0], 160)}")
    if sub.get("rationale"):
        out.append(f"Rationale    {sub['rationale']}")
    if decision["strength_capped_by"]:
        out.append("Strength     " + decision["strength"] + " (" + ", ".join(decision["strength_capped_by"]) + ")")

    def slot_line(name: str, s: dict[str, Any]) -> str:
        st = s.get("state")
        if st == HELD:
            extra = f"; verdict {s['verdict']}" if s.get("verdict") else ""
            extra += f"; independence {s['independence']}" if s.get("independence") else ""
            extra += "; asked again" if s.get("rerequest") else ""
            return f"{name:<14} HELD {who(s['login'])} ({s['holder_state']}{extra})"
        if st == SELECT:
            return f"{name:<14} SELECT {who(s['login'])}  basis {s.get('basis')}  pool {s.get('pool_size')}" + (
                f"  tier {s['tier']}" if s.get("tier") else ""
            )
        if st == POOL_ONLY:
            return f"{name:<14} POOL_ONLY  pool {s.get('pool_size')}: {people(s.get('pool') or [])}" + (
                f"  tier {s['tier']}" if s.get("tier") else ""
            )
        if st == TRIAGE:
            return f"{name:<14} TRIAGE  {s.get('reason')}"
        return f"{name:<14} {st}"

    slots = decision["slots"]
    out.append("Slots        " + slot_line("subject", slots["subject"]))
    group = slots.get("core_docs_group") or {}
    if group.get("state") == TRIAGE:
        desc = ", ".join(f"{who(f['login'])} {f['state']}" for f in slots["core_docs"]) or "nobody on the item yet"
        out.append(f"             core_docs      TRIAGE  group not requested until a maintainer confirms a policy change "
                   f"({sub['core_lines_changed']} lines changed): {desc}")
    elif slots["core_docs"]:
        desc = ", ".join(f"{who(f['login'])} {f['state']}" for f in slots["core_docs"])
        out.append(f"             core_docs      {len(slots['core_docs'])} listed ({sub['core_lines_changed']} lines changed): {desc}")
    else:
        out.append("             core_docs      not triggered")
    out.append("             " + slot_line("second_reader", slots["second_reader"]))
    if slots["second_reader"].get("note"):
        out.append("                            " + slots["second_reader"]["note"])
    arch = slots["architecture"]
    if arch["state"] != "NONE":
        out.append("             " + slot_line("architecture", arch))
        for t in arch["triggers"][:4]:
            decl = f" :: {t['declaration']}" if t.get("declaration") else ""
            decl += f" ({t['detail']})" if t.get("detail") else ""
            kind = "for a maintainer" if not t.get("clear") or t in (arch.get("uncovered") or []) else "clear"
            out.append(f"                            trigger ({kind}): {t['trigger']} at {t['path']}{decl}")
        if arch["trigger_count"] > 4:
            out.append(f"                            ... {arch['trigger_count'] - 4} more trigger(s)")
    else:
        out.append("             architecture   no trigger")
    c = decision["carryover"]
    out.append("Carryover    " + ("applied" if c["applied"] else f"not applied: {c['reason']}"))
    out.append("Off-roster   " + people(decision["offroster_engaged"]))
    out.append("Tombstones   " + (", ".join(f"{who(m)} ({why})" for m, why in decision["tombstoned"].items()) or "none"))
    out.append("Stale        " + people(decision["needs_refresh"]) + " (needs_refresh; asked again only when the role is reopened)")
    if decision.get("recorded_dropped"):
        out.append("Record       " + ", ".join(f"{r}: {why}" for r, why in decision["recorded_dropped"].items()))
    out.append(f"Additions    {decision['new_requests_count']} would be requested")
    out.append("Flags        " + (", ".join(decision["flags"]) or "none"))
    out.append(f"Not evaluated: {decision['not_evaluated']}.")
    return "\n".join(out) + "\n"


# --------------------------------------------------------------------------
# CLI (local files only)


def _load(path: str | None) -> Any:
    if not path:
        return None
    with open(path, encoding="utf-8") as fh:
        return json.load(fh)


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--snapshot", required=True)
    p.add_argument("--roster", required=True, help="local Markdown roster (fixture use only)")
    p.add_argument("--fixture", action="store_true", help="required: a local roster is never an approved one")
    p.add_argument("--availability")
    p.add_argument("--ledger")
    p.add_argument("--links")
    p.add_argument("--maintainers")
    p.add_argument("--classifier-output")
    p.add_argument("--now")
    p.add_argument("--salt")
    p.add_argument("--replay", action="store_true", help="evaluate closed, merged, or draft items")
    p.add_argument("--core-docs-group", action="store_true",
                   help="a maintainer confirms the change alters policy or guidance: request the core docs group")
    p.add_argument("--arch-scopes", help="JSON file: Architecture-list login -> approved paths")
    p.add_argument("--subject", help="area id a maintainer set as the primary subject")
    p.add_argument("--format", choices=("text", "json"), default="text")
    args = p.parse_args(argv)
    if not args.fixture:
        print("Refused: a local roster file is not the approved roster; pass --fixture.", file=sys.stderr)
        return 4
    try:
        with open(args.roster, encoding="utf-8") as fh:
            text = fh.read()
        roster = parse_roster_md(text, roster_status_from_text(text), {"path": args.roster})
        decision = route(
            _load(args.snapshot), roster, availability=_load(args.availability), ledger=_load(args.ledger),
            links=_load(args.links), maintainers=(_load(args.maintainers) or {}).get("logins"),
            classifier=_load(args.classifier_output), mode="fixture", now=args.now, tiebreak_salt=args.salt,
            tiebreak_salt_id="cli" if args.salt else None, replay=args.replay, core_docs_group=args.core_docs_group,
            arch_scopes=_load(args.arch_scopes), subject_override=args.subject,
        )
    except (RosterError, InputError, OSError, json.JSONDecodeError) as err:
        print(f"Refused: {clean(str(err), 300)}", file=sys.stderr)
        return 4
    sys.stdout.write(json.dumps(decision, indent=2, sort_keys=True) + "\n" if args.format == "json" else render(decision, roster))
    return 0


if __name__ == "__main__":
    sys.exit(main())
