#!/usr/bin/env python3
"""Read-only reviewer router pilot for MathEconLib pull requests.

Given a PR number and a caller-provided roster of eligible human reviewers
with their lanes, this script reads public GitHub data with GET-only
``gh api`` calls and reports:

* which review lanes the change engages, with changed-file and declaration
  evidence: ``econ-math-semantics`` (statements, definitions, docstrings,
  witnesses) versus ``lean-api-design`` (instances, imports, attributes,
  renames, pins, build files);
* which files were ignored as generated-only churn;
* human review state, separating current-head decisions, stale decisions on
  older heads, and pending requests (automation and the PR author excluded);
* re-review suggestions for roster reviewers whose approval or change request
  is on an older head;
* at most one new roster candidate per lane, chosen only from that lane's
  roster members and ranked (never selected) by public commit history, or an
  explicit abstention;
* data gaps, so partial API data is never presented as confirmed absence.

Without a roster it fails closed (exit 4) before any API call. It is advisory
only: it never requests or assigns reviewers, posts comments, changes labels,
or evaluates or enforces an approval policy. Recent public activity is neither
availability nor proof of expertise. PR titles and bodies are never read;
patches, file names, and declaration names are treated as untrusted data, and
no PR code is checked out or executed. No language model is used.

Usage:
  python3 scripts/reviewer_router.py 386 --roster ROSTER.json
      [--repo matheconlib/matheconlib] [--format md|json]
      [--record FILE | --replay FILE]
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import urllib.parse
from typing import Any, Callable

DEFAULT_REPO = "matheconlib/matheconlib"
SEMANTICS = "econ-math-semantics"
API = "lean-api-design"
LANES = (SEMANTICS, API)

MAX_PAGES_FILES = 30  # GitHub lists at most 3000 files per PR.
MAX_PAGES_REVIEWS = 10
MAX_HISTORY_FILES = 6  # per lane, to bound API calls
HISTORY_PER_PAGE = 30
MAX_LINKS = 3
MAX_LISTED = 5

DISCLAIMER = (
    "Advisory only: no reviewers were requested and no approval policy was "
    "evaluated or enforced. Public commit activity is not availability or "
    "proof of expertise."
)

EXIT_OK = 0
EXIT_USAGE = 2
EXIT_BLOCKED = 3
EXIT_NO_ROSTER = 4

POLICY_NOTE = (
    "Context: #570 and #178 recommend two human reviews with complementary "
    "expertise, with exceptions. This report does not evaluate, gate, or "
    "enforce that recommendation and assigns no one."
)


# --------------------------------------------------------------------------
# GET-only API access


class ApiError(Exception):
    """A GitHub read failed or was refused."""


_SEG = r"[A-Za-z0-9_.-]+"
_ALLOWED_PATH = re.compile(
    rf"^repos/{_SEG}/{_SEG}/(?:pulls/[1-9][0-9]*(?:/files|/reviews)?|commits)"
    r"(?:\?[A-Za-z0-9_.~%=&-]*)?$"
)


def check_path(path: str) -> str:
    """Allow only the read endpoints this tool needs."""
    if not isinstance(path, str) or not _ALLOWED_PATH.match(path):
        raise ApiError(f"refused non-allowlisted API path: {path!r}")
    return path


class GhApi:
    """Calls ``gh api --method GET`` for allowlisted paths; nothing else."""

    def __init__(self, runner: Callable[..., Any] = subprocess.run):
        self._runner = runner

    @staticmethod
    def argv(path: str) -> list[str]:
        return ["gh", "api", "--method", "GET", check_path(path)]

    def get(self, path: str) -> Any:
        argv = self.argv(path)
        try:
            proc = self._runner(argv, capture_output=True, text=True, timeout=120, check=False)
        except (subprocess.TimeoutExpired, OSError) as err:
            raise ApiError(f"GET {path} failed: {type(err).__name__}") from None
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout or "").strip().splitlines()
            raise ApiError(f"GET {path} failed: {detail[0][:300] if detail else 'no output'}")
        try:
            return json.loads(proc.stdout)
        except json.JSONDecodeError as err:
            raise ApiError(f"GET {path} returned non-JSON output") from err


class ReplayApi:
    """Serves recorded responses keyed by API path (offline runs and tests)."""

    def __init__(self, responses: dict[str, Any]):
        self._responses = responses

    def get(self, path: str) -> Any:
        check_path(path)
        if path not in self._responses:
            raise ApiError(f"GET {path}: not in replay data")
        value = self._responses[path]
        if isinstance(value, dict) and "__error__" in value:
            raise ApiError(f"GET {path} failed: {value['__error__']}")
        return value


class RecordingApi:
    """Wraps another client and keeps every successful response."""

    def __init__(self, inner: Any):
        self._inner = inner
        self.responses: dict[str, Any] = {}

    def get(self, path: str) -> Any:
        try:
            value = self._inner.get(path)
        except ApiError as err:
            self.responses[path] = {"__error__": str(err)}
            raise
        self.responses[path] = value
        return value


def get_paged(api: Any, path: str, max_pages: int) -> tuple[list[Any], str | None]:
    """Read pages until a short page. Returns (items, gap).

    ``gap`` is None only when the listing is known to be complete. A failed
    page or the page cap leaves ``gap`` set and keeps what was read, so callers
    can report partial data instead of treating it as confirmed absence.
    """
    items: list[Any] = []
    for page in range(1, max_pages + 1):
        try:
            batch = api.get(f"{path}?per_page=100&page={page}")
        except ApiError as err:
            return items, f"page {page} unreadable: {clean(str(err), 200)}"
        if not isinstance(batch, list):
            return items, f"page {page} was not a list"
        items.extend(batch)
        if len(batch) < 100:
            return items, None
    return items, f"stopped at the {max_pages}-page cap"


# --------------------------------------------------------------------------
# Untrusted text handling


def clean(text: Any, limit: int = 120) -> str:
    """Make untrusted text printable, single-line, backtick-free, bounded."""
    s = "".join(ch if ch.isprintable() else "?" for ch in str(text))
    s = s.replace("`", "'")
    return s if len(s) <= limit else s[: limit - 1] + "…"


def login_of(user: Any) -> str | None:
    if not isinstance(user, dict):
        return None
    login = user.get("login")
    ok = isinstance(login, str) and re.fullmatch(r"[A-Za-z0-9-]+(\[bot\])?", login, re.IGNORECASE)
    return login if ok else None


# Known automation accounts, compared case-insensitively. Any login ending in
# "[bot]" or containing "claude" is automation too, as is any account whose
# API ``type`` is "Bot". These are excluded even if a roster lists them.
KNOWN_AUTOMATION = frozenset(
    {
        "github-actions",
        "dependabot",
        "dependabot-preview",
        "renovate",
        "renovate-bot",
        "copilot",
        "github-copilot",
        "copilot-swe-agent",
        "copilot-pull-request-reviewer",
        "codecov",
        "codecov-commenter",
        "mergify",
        "coderabbitai",
        "pre-commit-ci",
        "allcontributors",
        "sourcery-ai",
        "deepsource-autofix",
        "mathlib-bors",
        "bors",
    }
)


def is_automation_login(login: str) -> bool:
    low = login.lower()
    bare = low[: -len("[bot]")] if low.endswith("[bot]") else low
    return low.endswith("[bot]") or "claude" in low or bare in KNOWN_AUTOMATION


def is_bot(user: Any) -> bool:
    """True for automation, and for anything without a valid login."""
    login = login_of(user)
    if login is None:
        return True
    return str(user.get("type") or "").lower() == "bot" or is_automation_login(login)


# --------------------------------------------------------------------------
# Explicit reviewer roster (caller-provided; fail closed)


class RosterError(Exception):
    """The roster is missing, empty, or malformed: no suggestions are made."""


_LOGIN = re.compile(r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?")


def load_roster(data: Any, allow_synthetic: bool = False) -> tuple[dict[str, dict[str, Any]], list[str]]:
    """Validate a roster document.

    Returns ``(roster, excluded)`` where ``roster`` maps a lower-cased login to
    ``{"login": str, "lanes": frozenset}`` and ``excluded`` lists automation
    logins that were listed and dropped. Raises :class:`RosterError` for any
    malformed entry or when no eligible human remains: the whole file is
    rejected rather than partly used.
    """
    if not isinstance(data, dict) or not isinstance(data.get("reviewers"), list):
        raise RosterError('roster must be a JSON object with a "reviewers" list')
    if data.get("synthetic") is True and not allow_synthetic:
        raise RosterError(
            "roster is marked synthetic (a sample, not maintainer-authorized); "
            "pass --allow-synthetic-roster only for demonstrations"
        )
    roster: dict[str, dict[str, Any]] = {}
    excluded: list[str] = []
    for i, entry in enumerate(data["reviewers"]):
        if not isinstance(entry, dict):
            raise RosterError(f"reviewers[{i}] is not an object")
        login = entry.get("login")
        lanes = entry.get("lanes")
        if not isinstance(login, str) or not (
            _LOGIN.fullmatch(login) or re.fullmatch(r"[A-Za-z0-9-]+\[bot\]", login, re.IGNORECASE)
        ):
            raise RosterError(f"reviewers[{i}] has an invalid login")
        if (
            not isinstance(lanes, list)
            or not lanes
            or any(not isinstance(x, str) or x not in LANES for x in lanes)
        ):
            raise RosterError(f"reviewers[{i}] ({login}) needs a non-empty lanes list drawn from {list(LANES)}")
        if is_automation_login(login):
            excluded.append(login)
            continue
        key = login.lower()
        if key in roster:
            raise RosterError(f"reviewers[{i}] duplicates {login} (logins compare case-insensitively)")
        roster[key] = {"login": login, "lanes": frozenset(lanes)}
    if not roster:
        raise RosterError("roster has no eligible human reviewers")
    return roster, sorted(excluded, key=str.lower)


def read_roster_file(path: str | None, allow_synthetic: bool = False) -> tuple[dict[str, dict[str, Any]], list[str]]:
    if not path:
        raise RosterError(
            "no roster given: pass --roster FILE with an explicit, maintainer-authorized "
            "list of eligible human reviewers and their lanes"
        )
    try:
        with open(path, encoding="utf-8") as fh:
            data = json.load(fh)
    except (OSError, json.JSONDecodeError) as err:
        raise RosterError(f"cannot read roster: {clean(str(err), 200)}") from err
    return load_roster(data, allow_synthetic)


# --------------------------------------------------------------------------
# Change classification

GENERATED_EXACT = {"lake-manifest.json"}
UMBRELLA_ROOTS = {"MathEconLib.lean", "MathEconLibTest.lean", "MathEconLibExamples.lean"}
BUILD_FILES = {"lakefile.toml", "lakefile.lean", "lean-toolchain"}

_DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?P<mods>(?:(?:private|protected|public|meta|noncomputable|partial|unsafe|nonrec|scoped)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|class\s+inductive|class|inductive|instance|opaque|axiom)\b"
    r"\s*(?P<name>[^\s:({\[]*)"
)
_IMPORT = re.compile(r"^(?:(?:public|meta|private)\s+)*import\s")
_HUNK = re.compile(r"^@@ -\d+(?:,\d+)? \+\d+(?:,\d+)? @@ ?(?P<ctx>.*)$")
_BINDER = re.compile(r"^\s*(?:[({\[⦃]\s*[^\s:]+[^:]*:|:\s*\S|→|∀|∃)")

SEMANTIC_KINDS = {"theorem", "lemma"}
BOTH_KINDS = {"def", "abbrev", "structure", "class", "class inductive", "inductive", "opaque", "axiom"}


def changed_lines(patch: str) -> list[tuple[str, str, str]]:
    """Return (sign, text, hunk context) for each added or removed line."""
    out: list[tuple[str, str, str]] = []
    ctx = ""
    # Split on "\n" only: `splitlines` also breaks on separators such as U+2028 that
    # can sit inside a source line, which yields empty or misattributed entries.
    for raw in patch.split("\n"):
        m = _HUNK.match(raw)
        if m:
            ctx = m.group("ctx")
            continue
        if raw[:1] in ("+", "-"):
            out.append((raw[0], raw[1:], ctx))
    return out


def area(path: str) -> str:
    if path.startswith("MathEconLib/ForMathlib/"):
        return "formathlib"
    if path.startswith("MathEconLibTest/") or path == "ApiStability.lean":
        return "pins"
    if path.startswith("MathEconLibExamples/"):
        return "examples"
    if path.startswith("MathEconLib/"):
        return "core"
    return "other"


def is_generated(f: dict[str, Any]) -> str | None:
    name = f.get("filename", "")
    if name in GENERATED_EXACT:
        return "lockfile managed by lake"
    if name in UMBRELLA_ROOTS and isinstance(f.get("patch"), str):
        lines = [t.strip() for _, t, _ in changed_lines(f["patch"])]
        if all(t == "" or _IMPORT.match(t) for t in lines):
            return "import list regenerated by scripts/update-imports.sh"
    return None


def classify_file(f: dict[str, Any]) -> tuple[list[dict[str, str]], str | None]:
    """Return (evidence items, note) for one changed file."""
    name = str(f.get("filename", ""))
    shown = clean(name)
    status = f.get("status")
    ev: list[dict[str, str]] = []

    def add(lane: str, kind: str, detail: str) -> None:
        ev.append({"lane": lane, "file": shown, "kind": kind, "detail": detail})

    if status == "renamed":
        add(API, "module-rename", f"renamed from {clean(f.get('previous_filename', '?'))}")
    if name in BUILD_FILES:
        add(API, "build-config", "Lean build or toolchain configuration changed")
        return ev, None
    if not name.endswith(".lean"):
        if name.endswith(".md") or name.startswith("docs/") or name.startswith("website/"):
            return ev, "prose or website only: no declaration evidence"
        return ev, "not Lean source: outside both lanes"
    patch = f.get("patch")
    if not isinstance(patch, str):
        if ev:
            return ev, "patch unavailable from the API; only the rename is visible"
        return ev, "patch unavailable from the API (binary or too large): not classified"

    where = area(name)
    added: dict[str, str] = {}
    removed: dict[str, str] = {}
    seen: set[tuple[str, str, str]] = set()

    def once(lane: str, kind: str, detail: str) -> None:
        key = (lane, kind, detail)
        if key not in seen:
            seen.add(key)
            add(lane, kind, detail)

    for sign, text, ctx in changed_lines(patch):
        s = text.strip()
        m = _DECL.match(s)
        if m:
            kind = " ".join(m.group("kind").split())
            decl = clean(m.group("name") or "(anonymous)", 80)
            private = "private" in m.group("mods")
            (added if sign == "+" else removed)[decl] = kind
            verb = "added/changed" if sign == "+" else "removed/changed"
            label = f"{kind} {decl} {verb}"
            if where == "pins":
                once(API, "pin", f"API pin {label}")
            elif where == "examples":
                once(SEMANTICS, "witness", f"example {label}")
            elif kind == "instance":
                once(API, "instance", label)
            elif kind in SEMANTIC_KINDS:
                once(SEMANTICS, "statement", label)
            elif kind in BOTH_KINDS:
                once(SEMANTICS, "definition", label)
                if not private:
                    once(API, "public-definition", label)
            continue
        if _IMPORT.match(s):
            once(API, "import", f"{'adds' if sign == '+' else 'drops'} {clean(s, 80)}")
        elif (
            s.startswith(("export ", "attribute ", "@[deprecated", "@[expose]", "public section"))
            or (s.startswith("@[") and "simp" in s)
        ):
            once(API, "attribute-or-export", clean(s, 80))
        elif s.startswith("/--") and where in ("core", "formathlib"):
            hint = _DECL.match(ctx.strip())
            near = f" near {clean(hint.group('name'), 60)}" if hint else ""
            once(SEMANTICS, "docstring", f"docstring edited{near}")
        elif _BINDER.match(text) and where in ("core", "formathlib"):
            hint = _DECL.match(ctx.strip())
            if hint and " ".join(hint.group("kind").split()) in SEMANTIC_KINDS | BOTH_KINDS:
                once(
                    SEMANTICS,
                    "signature-heuristic",
                    f"binder-like line in hunk of {clean(hint.group('name'), 60)} (heuristic)",
                )
    for decl in sorted(set(removed) - set(added)):
        if where != "pins":
            add(API, "removed-name", f"{removed[decl]} {decl} removed or renamed")
    note = None if ev else "proof-body or comment edits only: no statement or API evidence"
    return ev, note


# --------------------------------------------------------------------------
# Review coverage

DECISIVE = {"APPROVED", "CHANGES_REQUESTED", "DISMISSED"}


def review_state(
    pr: dict[str, Any], reviews: list[dict[str, Any]], reviews_gap: str | None
) -> dict[str, Any]:
    """Classify each human reviewer's latest decisive review against the head.

    ``current_*`` reviews are on the head commit; ``stale_*`` reviews are on an
    older commit; ``unknown_commit`` lists reviews whose commit, or the head
    itself, is not in the API data. Pending requests are reported separately
    and never count as coverage.
    """
    author = (login_of(pr.get("user")) or "").lower()
    head = (pr.get("head") or {}).get("sha")
    head = head if isinstance(head, str) and head else None
    latest: dict[str, dict[str, Any]] = {}
    display: dict[str, str] = {}
    commented: set[str] = set()
    excluded: dict[str, str] = {}
    ordered = sorted(
        (r for r in reviews if isinstance(r, dict)),
        key=lambda r: (str(r.get("submitted_at") or ""), r.get("id") or 0),
    )
    for r in ordered:
        user = r.get("user")
        login = login_of(user)
        if is_bot(user) or (login and login.lower() == author):
            if login:
                excluded.setdefault(login.lower(), login)
            continue
        key = login.lower()
        display.setdefault(key, login)
        state = r.get("state")
        if state in DECISIVE:
            latest[key] = r
        elif state == "COMMENTED":
            commented.add(key)
    out: dict[str, Any] = {
        "head_known": head is not None,
        "reviews_complete": reviews_gap is None,
        "reviews_gap": reviews_gap,
        "current_approvals": [],
        "current_changes_requested": [],
        "stale_approvals": [],
        "stale_changes_requested": [],
        "unknown_commit": [],
        "dismissed": [],
        "commented_only": sorted(display[k] for k in commented - set(latest)),
        "excluded_bots_or_author": sorted(excluded.values(), key=str.lower),
    }
    for key in sorted(latest):
        r = latest[key]
        commit = r.get("commit_id") if isinstance(r.get("commit_id"), str) else ""
        item = {
            "login": display[key],
            "state": r.get("state"),
            "commit": commit[:12],
            "url": r.get("html_url"),
        }
        if r.get("state") == "DISMISSED":
            out["dismissed"].append(item)
        elif not head or not commit:
            out["unknown_commit"].append(item)
        elif r.get("state") == "APPROVED":
            out["current_approvals" if commit == head else "stale_approvals"].append(item)
        else:
            out["current_changes_requested" if commit == head else "stale_changes_requested"].append(item)
    requested = pr.get("requested_reviewers")
    out["pending_known"] = isinstance(requested, list)
    pending = {}
    for u in requested if isinstance(requested, list) else []:
        login = login_of(u)
        if login and not is_bot(u) and login.lower() != author:
            pending.setdefault(login.lower(), login)
    out["pending_users"] = sorted(pending.values(), key=str.lower)
    out["pending_teams"] = sorted(
        {clean(t.get("slug"), 60) for t in pr.get("requested_teams") or [] if isinstance(t, dict)}
    )
    out["covering"] = sorted(
        {i["login"] for i in out["current_approvals"] + out["current_changes_requested"]}, key=str.lower
    )
    return out


def rereview_suggestions(cov: dict[str, Any], roster: dict[str, dict[str, Any]]) -> list[dict[str, Any]]:
    """Roster reviewers whose latest decisive review is on an older head.

    One entry per reviewer. Reviewers already re-requested (pending) or with a
    current-head decision are not repeated here; off-roster and automation
    accounts are never suggested.
    """
    pending = {x.lower() for x in cov["pending_users"]}
    current = {x.lower() for x in cov["covering"]}
    out: list[dict[str, Any]] = []
    seen: set[str] = set()
    for item in cov["stale_approvals"] + cov["stale_changes_requested"]:
        key = item["login"].lower()
        member = roster.get(key)
        if not member or key in seen or key in pending or key in current or is_automation_login(key):
            continue
        seen.add(key)
        caveats = []
        if not cov["reviews_complete"]:
            caveats.append("review listing incomplete: a newer review may exist")
        if not cov["pending_known"]:
            caveats.append("pending requests unknown: a re-request may already exist")
        out.append(
            {
                "login": member["login"],
                "lanes": sorted(member["lanes"]),
                "prior_state": item["state"],
                "reviewed_commit": item["commit"],
                "url": item["url"],
                "caveats": caveats,
            }
        )
    return out


# --------------------------------------------------------------------------
# Historical evidence (ranking only) and candidates


def lane_history(
    api: Any, repo: str, files: list[str], until: str | None
) -> tuple[dict[str, dict[str, Any]], list[str], int]:
    """Collect commit authors (lower-cased login) for the given files, before ``until``."""
    by_login: dict[str, dict[str, Any]] = {}
    errors: list[str] = []
    seen_sha: set[str] = set()
    unattributed = 0
    queried: set[str] = set()

    def fetch(path: str) -> list[Any] | None:
        queried.add(path)
        q = {"path": path, "per_page": str(HISTORY_PER_PAGE)}
        if until:
            q["until"] = until
        api_path = f"repos/{repo}/commits?" + urllib.parse.urlencode(q, quote_via=urllib.parse.quote, safe="")
        try:
            commits = api.get(api_path)
        except ApiError as err:
            errors.append(clean(str(err), 200))
            return None
        if not isinstance(commits, list):
            errors.append(f"GET commits for {clean(path)}: expected a list")
            return None
        return commits

    for path in files:
        scope = path
        commits = fetch(path)
        if commits == [] and "/" in path:
            # New files, and files whose path history does not survive a rename
            # or squash, have no file history: fall back to the parent directory.
            scope = path.rsplit("/", 1)[0] + "/"
            commits = fetch(scope[:-1]) if scope[:-1] not in queried else None
        for c in commits or []:
            if not isinstance(c, dict):
                continue
            sha = c.get("sha")
            author = c.get("author")
            login = login_of(author)
            if not login:
                unattributed += 1
                continue
            entry = by_login.setdefault(
                login.lower(), {"bot": is_bot(author), "files": set(), "shas": [], "links": []}
            )
            entry["files"].add(scope)
            if sha in seen_sha:
                continue
            seen_sha.add(sha)
            entry["shas"].append(sha)
            if len(entry["links"]) < MAX_LINKS and c.get("html_url"):
                entry["links"].append(c["html_url"])
    return by_login, errors, unattributed


def pick_candidate(
    eligible: list[dict[str, Any]], history: dict[str, dict[str, Any]], history_partial: bool
) -> tuple[dict[str, Any] | None, dict[str, Any]]:
    """Rank explicit lane members by path history. History never adds anyone.

    Returns ``(candidate, info)``; ``info`` carries an abstention reason and the
    tied or unranked members when no single member stands out.
    """
    if not eligible:
        return None, {
            "abstain": "no roster member for this lane remains after excluding the author, "
            "automation, existing reviewers, pending requests, and the other lane's suggestion"
        }
    scored = []
    for m in eligible:
        h = history.get(m["login"].lower())
        if h and h["bot"]:
            continue
        files = len(h["files"]) if h else 0
        commits = len(h["shas"]) if h else 0
        scored.append((files, commits, m["login"], h))
    scored.sort(key=lambda t: (-t[0], -t[1], t[2].lower()))
    names = [t[2] for t in scored]
    if not scored:
        return None, {"abstain": "every remaining roster member is automation by API type"}
    if scored[0][1] == 0:
        why = "history does not rank the eligible roster members (no attributed commits on this lane's files)"
        if history_partial:
            why += "; history was partly unreadable, so this is not confirmed absence"
        return None, {"abstain": why, "eligible_unranked": names[:MAX_LISTED]}
    if len(scored) > 1 and scored[0][:2] == scored[1][:2]:
        tied = [t[2] for t in scored if t[:2] == scored[0][:2]]
        return None, {
            "abstain": "top roster members are tied on files and commits; history does not separate them",
            "tied": tied[:MAX_LISTED],
        }
    files, commits, login, h = scored[0]
    cand = {
        "login": login,
        "rank_basis": "commit history on this lane's changed paths (ranking only; lane comes from the roster)",
        "paths_touched": files,
        "paths": sorted(clean(x) for x in h["files"]),
        "commits": commits,
        "evidence": h["links"],
        "others_on_roster": names[1:MAX_LISTED],
    }
    info: dict[str, Any] = {}
    if history_partial:
        info["caveat"] = "history partly unreadable; ranking may change with complete data"
    return cand, info


# --------------------------------------------------------------------------
# Report


def lane_status(
    lane: str, cov: dict[str, Any], roster: dict[str, dict[str, Any]]
) -> dict[str, Any]:
    """Lane coverage comes only from explicit single-lane roster scope.

    Touching shared source paths, or being listed for both lanes, is not
    evidence that a review covered a particular lane.
    """
    single: list[str] = []
    unscoped: list[str] = []
    off_roster: list[str] = []
    for login in cov["covering"]:
        m = roster.get(login.lower())
        if not m:
            off_roster.append(login)
        elif m["lanes"] == frozenset({lane}):
            single.append(m["login"])
        elif lane in m["lanes"]:
            unscoped.append(m["login"])
        # A roster member listed only for the other lane says nothing about this one.
    out: dict[str, Any] = {}
    if single:
        out["status"] = "covered on head (reviewer's roster scope is this lane only)"
        out["covered_by"] = single
    elif not cov["head_known"]:
        out["status"] = "unknown (head commit not in API data)"
    elif unscoped:
        out["status"] = "reviewed on head; scope not explicit (roster lists the reviewer for both lanes)"
    elif off_roster:
        out["status"] = "reviewed on head by off-roster account; lane not attributable"
    elif not cov["reviews_complete"]:
        out["status"] = "unknown (review listing incomplete; no head review found in the part read)"
    else:
        out["status"] = "no current-head review in this lane"
    if unscoped:
        out["reviewed_scope_unspecified"] = unscoped
    if off_roster:
        out["off_roster_head_reviews"] = off_roster
    return out


def route(
    api: Any,
    repo: str,
    number: int,
    roster: dict[str, dict[str, Any]],
    roster_excluded: list[str] | None = None,
) -> dict[str, Any]:
    if not roster:
        raise RosterError("roster has no eligible human reviewers")
    pr = api.get(f"repos/{repo}/pulls/{number}")
    if not isinstance(pr, dict):
        raise ApiError(f"GET repos/{repo}/pulls/{number}: expected an object")
    files, files_gap = get_paged(api, f"repos/{repo}/pulls/{number}/files", MAX_PAGES_FILES)
    reviews, reviews_gap = get_paged(api, f"repos/{repo}/pulls/{number}/reviews", MAX_PAGES_REVIEWS)
    author = login_of(pr.get("user"))
    files = [x for x in files if isinstance(x, dict)]
    data_gaps: list[str] = []
    if files_gap:
        data_gaps.append(f"changed-file listing incomplete ({files_gap})")
    elif isinstance(pr.get("changed_files"), int) and pr["changed_files"] > len(files):
        files_gap = f"API listed {len(files)} of {pr['changed_files']} files"
        data_gaps.append(f"changed-file listing incomplete ({files_gap})")
    if reviews_gap:
        data_gaps.append(f"review listing incomplete ({reviews_gap})")
    cov = review_state(pr, reviews, reviews_gap)
    if not cov["head_known"]:
        data_gaps.append("head commit missing: current versus stale cannot be told apart")
    if not cov["pending_known"]:
        data_gaps.append("requested reviewers missing from PR data: pending requests unknown")
    report: dict[str, Any] = {
        "repo": repo,
        "pr": number,
        "url": pr.get("html_url"),
        "state": "merged" if pr.get("merged_at") else pr.get("state"),
        "draft": bool(pr.get("draft")),
        "author": author,
        "head": str((pr.get("head") or {}).get("sha") or "")[:12],
        "changed_files": len(files),
        "data_gaps": data_gaps,
        "roster": {
            "size": len(roster),
            "excluded_automation": list(roster_excluded or []),
        },
        "review_policy_note": POLICY_NOTE,
        "ignored_generated": [],
        "unrouted_files": [],
        "lanes": {},
        "coverage": cov,
        "disclaimer": DISCLAIMER,
    }
    lane_ev: dict[str, list[dict[str, str]]] = {lane: [] for lane in LANES}
    lane_paths: dict[str, dict[str, int]] = {lane: {} for lane in LANES}
    for f in files:
        reason = is_generated(f)
        if reason:
            report["ignored_generated"].append({"file": clean(f.get("filename")), "reason": reason})
            continue
        ev, note = classify_file(f)
        if note:
            report["unrouted_files"].append({"file": clean(f.get("filename")), "note": note})
        for item in ev:
            lane_ev[item["lane"]].append(item)
            raw = str(f.get("filename"))
            lane_paths[item["lane"]][raw] = lane_paths[item["lane"]].get(raw, 0) + 1

    rereview = rereview_suggestions(cov, roster)
    report["rereview"] = rereview
    pending_keys = {x.lower() for x in cov["pending_users"]}
    report["rereview_already_requested"] = sorted(
        {
            i["login"]
            for i in cov["stale_approvals"] + cov["stale_changes_requested"]
            if i["login"].lower() in pending_keys
        },
        key=str.lower,
    )
    reviewed = {
        i["login"].lower()
        for k in (
            "current_approvals",
            "current_changes_requested",
            "stale_approvals",
            "stale_changes_requested",
            "unknown_commit",
            "dismissed",
        )
        for i in cov[k]
    } | {x.lower() for x in cov["commented_only"]}
    exclude = reviewed | {x.lower() for x in cov["pending_users"]} | ({author.lower()} if author else set())
    exclude |= {x["login"].lower() for x in rereview}
    shortlisted: set[str] = set()
    active = [lane for lane in LANES if lane_ev[lane]]
    if not active:
        if files_gap:
            report["abstain"] = (
                "no lane evidence in the files that were read, but the listing is incomplete: "
                "absence of evidence is not confirmed"
            )
        else:
            report["abstain"] = "no statement, definition, or API evidence in non-generated changes"
    for lane in active:
        ranked = sorted(lane_paths[lane], key=lambda p: (-lane_paths[lane][p], p))
        hist_files = ranked[:MAX_HISTORY_FILES]
        entry: dict[str, Any] = {
            "evidence": lane_ev[lane],
            "evidence_partial": bool(files_gap),
        }
        entry.update(lane_status(lane, cov, roster))
        if "covered_by" not in entry:
            eligible = [
                m
                for key, m in sorted(roster.items())
                if lane in m["lanes"] and key not in exclude and key not in shortlisted
            ]
            history: dict[str, dict[str, Any]] = {}
            errors: list[str] = []
            unattributed = 0
            if eligible:
                history, errors, unattributed = lane_history(api, repo, hist_files, pr.get("created_at"))
            entry.update(
                {
                    "history_files": [clean(p) for p in hist_files],
                    "history_until": pr.get("created_at"),
                    "history_errors": errors,
                    "unattributed_commits": unattributed,
                }
            )
            cand, info = pick_candidate(eligible, history, bool(errors))
            entry["candidate"] = cand
            entry.update(info)
            if cand:
                shortlisted.add(cand["login"].lower())
        report["lanes"][lane] = entry
    return report


def render_md(r: dict[str, Any]) -> str:
    out = [f"## Reviewer routing for {r['repo']}#{r['pr']}", ""]
    out.append(
        f"State: {r['state']}{' (draft)' if r['draft'] else ''}; author `{r['author']}`; "
        f"head `{r['head']}`; {r['changed_files']} changed files read; "
        f"explicit roster of {r['roster']['size']} eligible reviewers."
    )
    out.append("")
    if r["roster"]["excluded_automation"]:
        out += [f"Roster entries dropped as automation: {', '.join(f'`{x}`' for x in r['roster']['excluded_automation'])}", ""]
    if r["data_gaps"]:
        out.append("### Data gaps (partial data is not confirmed absence)")
        out += [f"- {g}" for g in r["data_gaps"]]
        out.append("")
    cov = r["coverage"]

    def names(items: list[Any]) -> str:
        if not items:
            return "none"
        return ", ".join(
            f"`{i['login']}` (at `{i['commit']}`)" if isinstance(i, dict) else f"`{i}`" for i in items
        )

    out += [
        "### Human review state",
        f"- Current head, approved: {names(cov['current_approvals'])}",
        f"- Current head, changes requested: {names(cov['current_changes_requested'])}",
        f"- Stale (older head, not counted): approved {names(cov['stale_approvals'])}; "
        f"changes requested {names(cov['stale_changes_requested'])}",
    ]
    if cov["unknown_commit"]:
        out.append(f"- Commit unknown: {names(cov['unknown_commit'])}")
    if cov["dismissed"]:
        out.append(f"- Dismissed: {names(cov['dismissed'])}")
    out += [
        f"- Comment-only reviews: {names(cov['commented_only'])}",
        f"- Pending requests (not coverage): users {names(cov['pending_users'])}; "
        f"teams {names(cov['pending_teams'])}" + ("" if cov["pending_known"] else " (unknown: field missing)"),
        "",
    ]
    if cov["excluded_bots_or_author"]:
        out += [f"Excluded reviews from automation or the author: {names(cov['excluded_bots_or_author'])}", ""]
    out.append("### Re-review suggestions (roster reviewers whose decision is on an older head)")
    if r["rereview"]:
        for x in r["rereview"]:
            line = (
                f"- `{x['login']}` ({', '.join(x['lanes'])}): {x['prior_state']} at `{x['reviewed_commit']}`, "
                f"head is now `{r['head']}`"
            )
            if x["caveats"]:
                line += f" ({'; '.join(x['caveats'])})"
            out.append(line)
    else:
        out.append("- none")
    if r["rereview_already_requested"]:
        out.append(f"- Stale and already re-requested (pending, not repeated): {names(r['rereview_already_requested'])}")
    out.append("")
    out.append("### Lanes (new-reviewer suggestions)")
    if r.get("abstain"):
        out.append(f"Abstain: {r['abstain']}.")
    for lane, e in r["lanes"].items():
        out.append(f"#### {lane}: {e['status']}")
        for item in e["evidence"][:12]:
            out.append(f"- `{item['file']}`: {item['kind']}: `{item['detail']}`")
        if len(e["evidence"]) > 12:
            out.append(f"- ... {len(e['evidence']) - 12} more evidence items (see --format json)")
        if e.get("covered_by"):
            out.append(f"- Covered by: {names(e['covered_by'])}")
        if e.get("reviewed_scope_unspecified"):
            out.append(f"- Head review without explicit lane scope: {names(e['reviewed_scope_unspecified'])}")
        if e.get("off_roster_head_reviews"):
            out.append(f"- Head review by off-roster account: {names(e['off_roster_head_reviews'])}")
        cand = e.get("candidate")
        if cand:
            links = ", ".join(cand["evidence"])
            out.append(
                f"- Candidate (roster, lane `{lane}`): `{cand['login']}`; ranked by {cand['commits']} commits "
                f"before {e['history_until']} on {', '.join(cand['paths'])} "
                f"(a trailing / marks directory fallback): {links}"
            )
        elif e.get("abstain"):
            out.append(f"- Candidate: abstain ({e['abstain']})")
        if e.get("tied"):
            out.append(f"- Tied roster members: {names(e['tied'])}")
        if e.get("eligible_unranked"):
            out.append(f"- Eligible roster members, unranked: {names(e['eligible_unranked'])}")
        if e.get("caveat"):
            out.append(f"- Caveat: {e['caveat']}")
        for err in e.get("history_errors", []):
            out.append(f"- History read error: {err}")
        out.append("")
    if r["ignored_generated"]:
        out.append("### Ignored generated churn")
        out += [f"- `{i['file']}`: {i['reason']}" for i in r["ignored_generated"]]
        out.append("")
    if r["unrouted_files"]:
        out.append("### Files without lane evidence")
        out += [f"- `{i['file']}`: {i['note']}" for i in r["unrouted_files"][:20]]
        if len(r["unrouted_files"]) > 20:
            out.append(f"- ... {len(r['unrouted_files']) - 20} more")
        out.append("")
    out.append(f"_{r['review_policy_note']}_")
    out.append("")
    out.append(f"_{r['disclaimer']}_")
    return "\n".join(out) + "\n"


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("pr", type=int)
    p.add_argument("--repo", default=DEFAULT_REPO)
    p.add_argument("--format", choices=("md", "json"), default="md")
    p.add_argument(
        "--roster",
        help="JSON file listing eligible human reviewers and their lanes (required; "
        "see docs/reviewer-roster.sample.json for the format)",
    )
    p.add_argument(
        "--allow-synthetic-roster",
        action="store_true",
        help="accept a roster marked synthetic (demonstrations and tests only)",
    )
    src = p.add_mutually_exclusive_group()
    src.add_argument("--replay", help="read API responses from a recorded JSON file")
    src.add_argument("--record", help="save API responses to a JSON file for later replay")
    args = p.parse_args(argv)
    if args.pr < 1 or not re.fullmatch(rf"{_SEG}/{_SEG}", args.repo):
        p.error("invalid PR number or --repo")
    # Fail closed before any API call: no roster, no report.
    try:
        roster, roster_excluded = read_roster_file(args.roster, args.allow_synthetic_roster)
    except RosterError as err:
        print(f"No roster: {clean(str(err), 400)}", file=sys.stderr)
        return EXIT_NO_ROSTER
    if args.replay:
        with open(args.replay, encoding="utf-8") as fh:
            api: Any = ReplayApi(json.load(fh))
    else:
        api = GhApi()
    recorder = RecordingApi(api) if args.record else None
    try:
        report = route(recorder or api, args.repo, args.pr, roster, roster_excluded)
    except ApiError as err:
        print(f"Blocked: could not read {args.repo}#{args.pr}: {clean(str(err), 400)}", file=sys.stderr)
        return EXIT_BLOCKED
    finally:
        if recorder:
            with open(args.record, "w", encoding="utf-8") as fh:
                json.dump(recorder.responses, fh, indent=1, sort_keys=True)
    sys.stdout.write(json.dumps(report, indent=2) + "\n" if args.format == "json" else render_md(report))
    return EXIT_OK


if __name__ == "__main__":
    sys.exit(main())
