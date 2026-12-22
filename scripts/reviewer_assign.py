#!/usr/bin/env python3
"""Route one pull request or design issue: decide who should review it, then ask them.

This is the only reviewer-routing script with a write path. It is meant to run
from ``.github/workflows/reviewer_router.yaml`` on events that run the default
branch's workflow, so the code, the configuration, and the roster all come
from the default branch and nothing from a pull request is checked out or
executed.

What it reads (GET only, on an allowlist):

* ``.github/reviewer-router.json`` and ``docs/ReviewerExpertise.md`` from the
  default branch at one recorded commit. No roster there means nothing happens.
* the item, through ``reviewer_collect``: a pull request's changed paths,
  reviews, and request history; a design issue's labels, assignees, and
  timeline;
* the request history of recent pull requests, for "least recently requested".

What it may write, in ``live`` mode only, on that one item:

* on a pull request, review requests for the people ``reviewer_policy.route``
  named (``GhWrite``);
* on a design issue, assignments for those people, where GitHub allows them
  (``GhIssueWrite``). The request itself is the mention in the comment;
* one comment, updated in place, saying who was asked in which role and what
  needs a maintainer. On a design issue it is the ``Reviewers`` checklist. The
  comment also carries the routing record: the item and the revision assessed,
  the subject and its evidence, who holds each role, verdicts, and reopened
  roles. Later passes read it back so that roles stay with the people recorded.
  The record is saved with the plan before anything is sent, so a pass that
  stops half way is finished by the next one.

The printed summary and the comment contain no reviewer pools, no availability,
and no text from the item apart from changed paths and declaration names in
code formatting and, when the classifier is on, its one-line rationale in a
fixed alphabet.
"""

from __future__ import annotations

import argparse
import base64
import datetime
import json
import os
import re
import subprocess
import sys
from typing import Any, Callable

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # siblings, also under python -I
import reviewer_classify as rk  # noqa: E402
import reviewer_collect as rc  # noqa: E402
import reviewer_policy as rp  # noqa: E402
import reviewer_router as rr  # noqa: E402

ApiError = rr.ApiError

CONFIG_PATH = ".github/reviewer-router.json"
CODEOWNERS_PATH = ".github/CODEOWNERS"
CONFIG_SCHEMA = "reviewer-router-config/v1"
MODES = ("off", "dry-run", "live")
MARKER = "<!-- reviewer-router:v1 -->"  # a finished live pass; counts as an earlier routing
MARKER_INCOMPLETE = "<!-- reviewer-router:v1 incomplete -->"  # inputs were missing or the pass was abandoned
_MARKER_PREFIX = "<!-- reviewer-router:v1 "
BOT = "github-actions[bot]"
ROLES = rp.ROLES  # subject, second_reader, architecture
REOPEN_CHOICES = ROLES + ("all",)
KINDS = ("pr", "design_issue")
RECORD_SCHEMA = 1
ARCH_SCOPES_ENV = "REVIEWER_ROUTER_ARCH_SCOPES"
_RECORD = re.compile(r"^<!-- reviewer-router:record (\{[^\n]*\}) -->$", re.M)
_REASON = re.compile(r"[a-z][a-z0-9:_ -]{0,79}")
_TIME = re.compile(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ")
# A note a maintainer gives with a reopen: what the reviewer should look at again.
# It is shown on a public comment, so it is plain text with no mentions, markup or
# HTML, and the only links it may hold are to this repository's pull requests and
# issues (a review thread, say).
REOPEN_NOTE_CHARS = 200
_NOTE_TEXT = re.compile(r"[A-Za-z0-9 .,;:!?()'\"/#&+=%_-]*")
_URL = re.compile(r"[a-z][a-z0-9+.-]*://\S*", re.I)
_AREA = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+){0,15}")
# A checklist line of the Reviewers comment on a design issue.
_CHECK = re.compile(r"^- \[([ xX])\] (@|`)([A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?)(?![A-Za-z0-9-])", re.M)
LEDGER_TIMELINE_PAGES = rc.MAX_PAGES["timeline"]
# Read gaps that do not stop a pass from counting as finished: they affect only the
# declaration scan and the co-committer flag, never who is named.
NON_BLOCKING_GAPS = frozenset({"patch", "commits"})

_SEG = r"[A-Za-z0-9_.-]+"
_REPO = re.compile(rf"{_SEG}/{_SEG}")
_LOGIN = re.compile(r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?")
_SHA = re.compile(r"[0-9a-f]{40}")
# What a round or a reopen is noted against: a pull request's head commit, or the
# digest of a design issue's title and body.
_REV = re.compile(r"[0-9a-f]{40}|[0-9a-f]{64}")
_EXTRA_READ = re.compile(
    rf"^repos/{_SEG}/{_SEG}(?:"
    rf"|/branches/{_SEG}"
    r"|/contents/(?:\.github/reviewer-router\.json|\.github/CODEOWNERS|docs/ReviewerExpertise\.md)\?ref=[0-9a-f]{40}"
    r"|/issues/[1-9][0-9]*/comments\?per_page=100&page=[1-9][0-9]?"
    # Whether the person who marked a design issue ready is a maintainer.
    r"|/collaborators/[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?/permission"
    r")$"
)


class ConfigError(Exception):
    """The routing configuration on the default branch is not usable."""


# --------------------------------------------------------------------------
# Transport


def check_read(path: str) -> str:
    if isinstance(path, str) and (rc._ALLOWED_PATH.match(path) or _EXTRA_READ.match(path)):
        return path
    raise ApiError(f"refused non-allowlisted API path: {path!r}")


class GhRead(rc.GhGet):
    """``gh api --method GET`` on the collector's allowlist plus the base-branch files."""

    @staticmethod
    def argv(path: str) -> list[str]:
        return ["gh", "api", "--method", "GET", check_read(path)]


class _GhSend:
    """Shared by the two write clients: one item, and the one comment on it."""

    def __init__(self, repo: str, number: int, runner: Callable[..., Any] = subprocess.run):
        if not _REPO.fullmatch(repo) or not isinstance(number, int) or isinstance(number, bool) or number < 1:
            raise ApiError("invalid repository or item number")
        self._repo, self._number, self._runner = repo, number, runner

    def _send(self, method: str, path: str, payload: dict[str, Any]) -> Any:
        argv = ["gh", "api", "--method", method, path, "--input", "-"]
        try:
            proc = self._runner(argv, input=json.dumps(payload), capture_output=True, text=True, timeout=120, check=False)
        except (subprocess.TimeoutExpired, OSError) as err:
            # Reported like any other failed write, so the rest of the pass still runs.
            raise ApiError(f"{method} {path} failed: {type(err).__name__}") from None
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout or "").strip().splitlines()
            raise ApiError(f"{method} {path} failed: {detail[0][:200] if detail else 'no output'}")
        try:
            return json.loads(proc.stdout) if proc.stdout else None
        except ValueError:
            return None

    def create_comment(self, body: str) -> int | None:
        """Post the comment and return its id when GitHub's answer gives one."""
        made = self._send("POST", f"repos/{self._repo}/issues/{self._number}/comments", {"body": body})
        made_id = made.get("id") if isinstance(made, dict) else None
        return made_id if isinstance(made_id, int) and not isinstance(made_id, bool) and made_id > 0 else None

    def update_comment(self, comment_id: int, body: str) -> None:
        if not isinstance(comment_id, int) or isinstance(comment_id, bool) or comment_id < 1:
            raise ApiError("refused: not a comment id")
        self._send("PATCH", f"repos/{self._repo}/issues/comments/{comment_id}", {"body": body})


class GhWrite(_GhSend):
    """The write path for a pull request: review requests and one comment."""

    def request_reviewer(self, login: str) -> None:
        if not isinstance(login, str) or not _LOGIN.fullmatch(login):
            raise ApiError("refused: not a user login")
        self._send("POST", f"repos/{self._repo}/pulls/{self._number}/requested_reviewers", {"reviewers": [login]})


class GhIssueWrite(_GhSend):
    """The write path for a design issue: assignments and one comment. No review requests."""

    def _assignees(self, method: str, login: str) -> list[str]:
        if not isinstance(login, str) or not _LOGIN.fullmatch(login):
            raise ApiError("refused: not a user login")
        issue = self._send(method, f"repos/{self._repo}/issues/{self._number}/assignees", {"assignees": [login]})
        people = issue.get("assignees") if isinstance(issue, dict) else None
        return [str(u.get("login") or "").lower() for u in people or [] if isinstance(u, dict)]

    def add_assignee(self, login: str) -> bool:
        """Assign one person. False when GitHub does not allow it (it ignores such a request)."""
        people = self._assignees("POST", login)
        return login.lower() in people

    def remove_assignee(self, login: str) -> None:
        self._assignees("DELETE", login)


# --------------------------------------------------------------------------
# Inputs from the default branch


def parse_config(text: str) -> dict[str, Any]:
    try:
        cfg = json.loads(text)
    except json.JSONDecodeError as err:
        raise ConfigError(f"{CONFIG_PATH} is not valid JSON") from err
    if not isinstance(cfg, dict) or cfg.get("schema") != CONFIG_SCHEMA:
        raise ConfigError(f"{CONFIG_PATH} must be an object with schema {CONFIG_SCHEMA!r}")
    known = {"schema", "mode", "accept", "ledger_window", "max_new_requests", "tiebreak_salt", "tiebreak_salt_id",
             "classifier"}
    if set(cfg) - known:
        raise ConfigError("unknown configuration key: " + ", ".join(sorted(set(cfg) - known)))
    if cfg.get("mode") not in MODES:
        raise ConfigError("mode must be one of " + ", ".join(MODES))
    accept = cfg.get("accept", [])
    if not isinstance(accept, list) or set(map(str, accept)) - rp.ACCEPTABLE_ASSUMPTIONS:
        raise ConfigError("accept may only list: " + ", ".join(sorted(rp.ACCEPTABLE_ASSUMPTIONS)))

    def integer(key: str, default: int, lo: int, hi: int) -> int:
        value = cfg.get(key, default)
        if not isinstance(value, int) or isinstance(value, bool) or not lo <= value <= hi:
            raise ConfigError(f"{key} must be an integer from {lo} to {hi}")
        return value

    salt, salt_id = cfg.get("tiebreak_salt"), cfg.get("tiebreak_salt_id")
    if salt is not None and not (isinstance(salt, str) and 8 <= len(salt) <= 200):
        raise ConfigError("tiebreak_salt must be a string of 8 to 200 characters")
    if salt_id is not None and not (isinstance(salt_id, str) and re.fullmatch(r"[A-Za-z0-9_.-]{1,40}", salt_id)):
        raise ConfigError("tiebreak_salt_id must be a short identifier")
    try:
        classifier = rk.parse_settings(cfg.get("classifier"))
    except ValueError as err:
        raise ConfigError(str(err)) from err
    return {
        "mode": cfg["mode"],
        "classifier": classifier,
        "accept": sorted(set(map(str, accept))),
        "ledger_window": integer("ledger_window", 30, 0, 50),
        "max_new_requests": integer("max_new_requests", 8, 1, 12),
        "tiebreak_salt": salt,
        "tiebreak_salt_id": salt_id,
    }


def load_base(api: Any, repo: str) -> tuple[str, str]:
    """The default branch and the commit it points at right now."""
    meta = api.get(f"repos/{repo}")
    branch = meta.get("default_branch") if isinstance(meta, dict) else None
    if not isinstance(branch, str) or not re.fullmatch(_SEG, branch):
        raise ApiError("could not determine the default branch")
    info = api.get(f"repos/{repo}/branches/{branch}")
    sha = ((info.get("commit") or {}) if isinstance(info, dict) else {}).get("sha")
    if not isinstance(sha, str) or not _SHA.fullmatch(sha):
        raise ApiError("could not determine the default branch commit")
    return branch, sha


def read_base_file(api: Any, repo: str, path: str, sha: str) -> tuple[str, str] | None:
    """(text, blob sha) of a file on the default branch, or None when it does not exist."""
    try:
        obj = api.get(f"repos/{repo}/contents/{path}?ref={sha}")
    except ApiError as err:
        if "HTTP 404" in str(err):
            return None
        raise
    if not isinstance(obj, dict) or obj.get("type") != "file" or obj.get("encoding") != "base64":
        raise ApiError(f"{path} on the default branch is not a readable file")
    try:
        text = base64.b64decode(str(obj.get("content") or ""), validate=False).decode("utf-8")
    except (ValueError, UnicodeDecodeError) as err:
        raise ApiError(f"{path} on the default branch is not UTF-8 text") from err
    return text, str(obj.get("sha") or "")


def local_layer_graph(root: str) -> dict[str, Any] | None:
    """Layer-to-layer imports in the trusted checkout, for the cross-layer flag."""
    lib = os.path.join(root, "MathEconLib")
    if not os.path.isdir(lib):
        return None
    layers: set[str] = set()
    edges: set[tuple[str, str]] = set()
    for dirpath, _dirs, files in os.walk(lib):
        for name in files:
            if not name.endswith(".lean"):
                continue
            full = os.path.join(dirpath, name)
            path = os.path.relpath(full, root).replace(os.sep, "/")
            layer = rc._layer(path)
            if not layer or "/" not in path[len(rp.LIB):]:
                continue
            layers.add(layer)
            with open(full, encoding="utf-8", errors="replace") as fh:
                for line in fh:
                    m = rc._IMPORT_TARGET.match(line.strip())
                    if m and m.group(1) != layer:
                        edges.add((layer, m.group(1)))
    return {"layers": sorted(layers), "edges": sorted(edges), "ref": "checkout"}


# --------------------------------------------------------------------------
# Inputs the policy needs to name a person


def review_events(timeline: list[Any]) -> list[dict[str, Any]]:
    """Reviews by people, as the ledger needs them: who and when."""
    out = []
    for e in timeline:
        if isinstance(e, dict) and e.get("event") == "reviewed" and not rr.is_bot(e.get("user")):
            login = rc._login(e.get("user"))
            if login and e.get("submitted_at"):
                out.append({"login": login, "submitted_at": e["submitted_at"]})
    return out


def request_events(timeline: list[Any]) -> list[dict[str, Any]]:
    out = []
    for e in timeline:
        if isinstance(e, dict) and e.get("event") in ("review_requested", "review_request_removed"):
            reviewer = rc._login(e.get("requested_reviewer"))
            if reviewer:
                out.append({"event": e["event"], "reviewer": reviewer, "actor": rc._login(e.get("actor")) or "",
                            "at": e.get("created_at")})
    return out


DESIGN_LISTING = "issues?labels=design&state=all&sort=updated&direction=desc&per_page=100"


def design_request_events(rec: dict[str, Any]) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """(request events, finished reviews) of a design issue, from the router's record on it.

    A design issue has no review requests on GitHub: the comment that mentions a
    reviewer is the request, and the record keeps when each was made, whose review is
    finished, and whose request was removed.
    """
    events = [{"event": "review_requested", "reviewer": m, "actor": BOT, "at": at} for m, at in rec["requests"].items()]
    events += [{"event": "review_requested", "reviewer": m, "actor": "", "at": at} for m, at in rec["manual"].items()]
    # A removed reviewer's request and finished review still count as history.
    events += [{"event": "review_requested", "reviewer": m, "actor": BOT, "at": r["asked"]}
               for m, r in rec["removed"].items() if r.get("asked")]
    events += [{"event": "review_request_removed", "reviewer": m, "actor": m if r["by"] == "self" else "", "at": r["at"]}
               for m, r in rec["removed"].items()]
    events.sort(key=lambda e: str(e["at"]))
    reviews = [{"login": m, "submitted_at": d["at"]} for m, d in rec["done"].items()]
    reviews += [{"login": m, "submitted_at": r["done"]} for m, r in rec["removed"].items() if r.get("done")]
    return events, reviews


def build_ledger(api: Any, repo: str, snap: dict[str, Any], window: int) -> tuple[dict[str, Any] | None, str | None]:
    """Request history of the most recently updated pull requests and design issues. (None, why) when unreadable.

    The pull requests are the ones updated most recently, not the ones opened most
    recently: a request updates a pull request, so one made today on a pull request
    opened weeks ago still counts, and drafts opened since then do not push it out.
    Requests on design issues count in the same rotation: they are read from the
    router's record on each of the most recently updated issues labelled `design`
    (up to ``window`` of them), since a design issue's request is a mention, which
    no timeline lists as one.
    """
    try:
        recent = api.get(f"repos/{repo}/pulls?state=all&sort=updated&direction=desc&per_page=100")
    except ApiError:
        return None, "the recent pull request list was unreadable"
    if not isinstance(recent, list):
        return None, "the recent pull request list was unreadable"
    numbers = [
        p["number"]
        for p in recent
        if isinstance(p, dict) and isinstance(p.get("number"), int)
        and not (snap["kind"] == "pr" and p["number"] == snap["number"])
    ][:window]
    items = [{"repo": repo, "kind": snap["kind"], "number": snap["number"], "request_events": snap.get("request_events") or [],
              "reviews": snap.get("reviews") or [], "automation": snap.get("automation") or []}]
    for n in numbers:
        timeline, gap = rr.get_paged(api, f"repos/{repo}/issues/{n}/timeline", LEDGER_TIMELINE_PAGES)
        if gap:  # unreadable or cut off at the page cap: later requests could be missing
            return None, f"the request history of pull request {n} could not be read in full"
        items.append({"repo": repo, "kind": "pr", "number": n, "request_events": request_events(timeline),
                      "reviews": review_events(timeline)})
    try:
        listed = api.get(f"repos/{repo}/{DESIGN_LISTING}")
    except ApiError:
        return None, "the recent design issue list was unreadable"
    if not isinstance(listed, list):
        return None, "the recent design issue list was unreadable"
    issues = [
        i["number"]
        for i in listed
        if isinstance(i, dict) and isinstance(i.get("number"), int) and "pull_request" not in i
        and not (snap["kind"] != "pr" and i["number"] == snap["number"])
    ][:window]
    for n in issues:
        comments, complete = list_comments(api, repo, n)
        if not complete:
            return None, f"the comments of design issue {n} could not be read in full"
        found = router_comment(comments)
        rec = parse_record(found[1] if found else None)
        if rec["kind"] != "design_issue":
            continue  # never routed
        events, reviews = design_request_events(rec)
        items.append({"repo": repo, "kind": "design_issue", "number": n, "request_events": events, "reviews": reviews})
    ledger = rc.public_ledger(items)
    ledger.update(window=len(numbers), design_window=len(issues))
    return ledger, None


def availability_from_roster(roster: rp.Roster, away: set[str], now: str) -> dict[str, Any]:
    """Everyone on the approved roster or its Architecture list is available unless a maintainer marked them away."""
    return {
        "source": "roster-default",
        "as_of": now,
        "valid_for_hours": 1,
        "reviewers": {m: {"available": m not in away} for m in sorted(set(roster.members) | set(roster.architecture))},
    }


def reopen_note_text(text: Any, repo: str) -> tuple[str | None, str | None]:
    """(the note as it is kept and shown, or None; why it was not used, or None).

    Spaces are collapsed. A note longer than ``REOPEN_NOTE_CHARS``, with a character
    outside plain text, or with a link anywhere but this repository's pull requests
    and issues, is not used, and the reason says why.
    """
    if not isinstance(text, str):
        return None, None
    note = " ".join(text.split())
    if not note:
        return None, None
    if len(note) > REOPEN_NOTE_CHARS:
        return None, f"it is longer than {REOPEN_NOTE_CHARS} characters"
    own = re.compile(rf"https://github\.com/{re.escape(repo)}/(?:pull|issues)/[1-9][0-9]{{0,6}}"
                     r"(?:/files|/commits)?(?:#[A-Za-z0-9_-]{1,80})?")
    if any(not own.fullmatch(u.rstrip(".,;:!?)'\"")) for u in _URL.findall(note)):
        return None, "a link in it is not to a pull request or an issue of this repository"
    if not _NOTE_TEXT.fullmatch(note):
        return None, "it has a character other than letters, digits, spaces and plain punctuation"
    return note, None


def reopened_roles(reopen: bool | str | None, core_docs_group: bool = False) -> list[str]:
    """The roles a maintainer reopened for this pass.

    ``reopen`` names one role or "all" (``True`` also means "all"). Confirming a
    policy change reopens the core docs group and nothing else.
    """
    role = "all" if reopen is True else reopen if reopen in REOPEN_CHOICES else None
    roles = [role] if role else []
    if core_docs_group and role != "all":
        roles.append("core_docs")
    return roles


def parse_record(body: str | None) -> dict[str, Any]:
    """The routing record an earlier pass left in the router's comment.

    Only the parts a later pass acts on are read, and each is checked: a login must
    look like one, a time like a time. Anything else is dropped. Whether a recorded
    person may still hold a role is the policy's decision, not this function's.
    """
    out: dict[str, Any] = {"holders": {}, "core_docs": [], "core_docs_confirmed_head": None, "rounds": {},
                           "round_heads": {}, "pending_reopen": {}, "reopen_notes": {}, "line": None, "kind": None, "subject": None,
                           "head": None, "revision": None, "subject_set": None, "classifier": None, "carryover": None,
                           "sending": False, "at": None, "requests": {}, "manual": {}, "done": {}, "removed": {},
                           "assigned": [], "unassignable": [], "ready_by": None}
    m = _RECORD.search(body or "")
    if not m:
        return out
    try:
        raw = json.loads(m.group(1))
    except ValueError:
        return out
    if not isinstance(raw, dict) or raw.get("schema") != RECORD_SCHEMA:
        return out

    def login(x: Any) -> str | None:
        return x.lower() if isinstance(x, str) and _LOGIN.fullmatch(x) else None

    def mapping(key: str) -> dict[str, Any]:
        return raw[key] if isinstance(raw.get(key), dict) else {}

    out["line"] = m.group(0)
    for role in ROLES:
        if login(mapping("roles").get(role)):
            out["holders"][role] = login(mapping("roles")[role])
        at = mapping("rounds").get(role)
        if isinstance(at, str) and _TIME.fullmatch(at):
            out["rounds"][role] = at
            head = mapping("round_heads").get(role)
            if isinstance(head, str) and _REV.fullmatch(head):
                out["round_heads"][role] = head
    core = raw["core_docs"] if isinstance(raw.get("core_docs"), list) else []
    out["core_docs"] = sorted({login(x) for x in core[:100] if login(x)})
    for role in ROLES:
        entry = mapping("pending_reopen").get(role)
        if isinstance(entry, dict) and isinstance(entry.get("head"), str) and _REV.fullmatch(entry["head"]):
            reason, at = entry.get("reason"), entry.get("at")
            out["pending_reopen"][role] = {
                "head": entry["head"], "empty": entry.get("empty") is True,
                "reason": reason if isinstance(reason, str) and _REASON.fullmatch(reason) else "not-sent",
                # When the reopen was asked for. Without it nothing on the pull request
                # can be shown to be later, so the reopen is simply retried.
                "at": at if isinstance(at, str) and _TIME.fullmatch(at) else None,
            }
    for role, entry in list(mapping("reopen_notes").items())[:4]:
        if role in ROLES and isinstance(entry, dict) and isinstance(entry.get("head"), str) and _REV.fullmatch(entry["head"]):
            note = entry.get("note")
            if isinstance(note, str) and note and len(note) <= REOPEN_NOTE_CHARS and _NOTE_TEXT.fullmatch(note):
                out["reopen_notes"][role] = {"note": note, "head": entry["head"]}
    confirmed_at = raw.get("core_docs_confirmed_head")
    if isinstance(confirmed_at, str) and _SHA.fullmatch(confirmed_at):
        out["core_docs_confirmed_head"] = confirmed_at

    def time(x: Any) -> str | None:
        return x if isinstance(x, str) and _TIME.fullmatch(x) else None

    def area(x: Any) -> str | None:
        return x if isinstance(x, str) and len(x) <= 80 and _AREA.fullmatch(x) else None

    def times(key: str) -> dict[str, str]:
        return {login(k): v for k, v in list(mapping(key).items())[:100] if login(k) and time(v)}

    def logins(key: str) -> list[str]:
        value = raw[key] if isinstance(raw.get(key), list) else []
        return sorted({login(x) for x in value[:100] if login(x)})

    out["kind"] = raw.get("kind") if raw.get("kind") in KINDS else None
    out["subject"], out["subject_set"] = area(raw.get("subject")), area(raw.get("subject_set"))
    out["sending"], out["at"] = raw.get("sending") is True, time(raw.get("at"))
    head = raw.get("head")
    out["head"] = head if isinstance(head, str) and _SHA.fullmatch(head) else None
    revision = raw.get("revision")
    out["revision"] = revision if isinstance(revision, str) and _REV.fullmatch(revision) else None
    out["classifier"] = _classifier_answer(mapping("classifier"))
    carry = mapping("carryover")
    if isinstance(carry.get("issue"), int) and not isinstance(carry["issue"], bool) and carry["issue"] > 0:
        why = carry.get("reason")
        out["carryover"] = {"issue": carry["issue"], "applied": carry.get("applied") is True,
                            "reason": why if isinstance(why, str) and _REASON.fullmatch(why) else None,
                            "set": carry.get("set") is True}
        by = carry.get("by")
        if out["carryover"]["set"] and isinstance(by, str) and _LOGIN.fullmatch(by):
            out["carryover"]["by"] = by.lower()
    # A design issue has no review requests or reviews on GitHub: who was asked, whose
    # review is finished, and whom the router assigned are kept here.
    out["requests"], out["manual"] = times("requests"), times("manual")
    for who, entry in list(mapping("done").items())[:100]:
        if login(who) and isinstance(entry, dict) and time(entry.get("at")):
            rev = entry.get("revision")
            out["done"][login(who)] = {"at": entry["at"], "revision": rev if isinstance(rev, str) and _REV.fullmatch(rev) else None}
    for who, entry in list(mapping("removed").items())[:100]:
        if login(who) and isinstance(entry, dict) and time(entry.get("at")):
            out["removed"][login(who)] = {"at": entry["at"], "by": "self" if entry.get("by") == "self" else "other"}
            for k in ("asked", "done"):
                if time(entry.get(k)):
                    out["removed"][login(who)][k] = entry[k]
    out["assigned"], out["unassignable"] = logins("assigned"), logins("unassignable")
    out["ready_by"] = login(raw.get("ready_by"))
    return out


def _classifier_answer(block: dict[str, Any]) -> dict[str, Any] | None:
    """The classifier's recorded answer, in the shape the policy reads, or None.

    It is used again only while the request it answered is unchanged (same digest),
    and the policy checks it against the item again each time.
    """
    digest, answer = block.get("input"), block.get("answer")
    if not (isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest) and isinstance(answer, str)
            and (_AREA.fullmatch(answer) and len(answer) <= 80)):
        return None

    def text(x: Any, limit: int) -> str | None:
        return x if isinstance(x, str) and 0 < len(x) <= limit else None

    def rows(key: str, field: str, limit: int) -> list[dict[str, Any]]:
        value = block[key] if isinstance(block.get(key), list) else []
        return [
            {field: x[field], "path": x["path"], "declaration": text(x.get("declaration"), 80)}
            for x in value[:limit]
            if isinstance(x, dict) and text(x.get(field), 80) and text(x.get("path"), 300)
        ]

    secondary = block["secondary"] if isinstance(block.get("secondary"), list) else []
    model = block.get("model")
    return {
        "primary": answer,
        "evidence": rows("evidence", "area_id", 30),
        "secondary": [{"area_id": x, "changes_review_because": ""} for x in secondary[:6] if text(x, 80)],
        "architecture_flags": rows("flags", "trigger", 6),
        "rationale": text(block.get("rationale"), 200) or "",
        "input_sha256": digest,
        "model": model if isinstance(model, str) and rk._MODEL.fullmatch(model) else "",
        "truncated": block.get("truncated") is True,
    }


def classifier_block(answer: dict[str, Any], snap: dict[str, Any], roster: rp.Roster) -> dict[str, Any] | None:
    """What the record keeps of a classifier answer: only what the policy confirmed against the item."""
    checked = rp.validate_classifier(answer, rp.normalize_snapshot(snap), roster)
    if checked is None:
        return None
    cited = [x["path"] for x in checked["evidence"] + checked["architecture_flags"]]
    cited += [x["declaration"] for x in checked["evidence"] + checked["architecture_flags"] if x["declaration"]]
    if any(rp.clean(x, 300) != x for x in cited):
        # A path that would have to be rewritten to be shown safely cannot be matched
        # against the item again, so this answer is not kept: the next pass asks anew.
        return None
    token = str(answer.get("primary"))
    return {
        "input": str(answer.get("input_sha256") or ""), "model": str(answer.get("model") or ""),
        "truncated": answer.get("truncated") is True,
        # The answer itself, so that reading it again gives the same subject or the same reason.
        "answer": token if token in roster.area_ids or token in ("unclear", "none-listed") else "unclear",
        "evidence": [{"area_id": e["area_id"], "path": e["path"], "declaration": e["declaration"]} for e in checked["evidence"]],
        "secondary": [x["area_id"] for x in checked["secondary"]],
        "flags": [{"trigger": f["trigger"], "path": f["path"], "declaration": f["declaration"]}
                  for f in checked["architecture_flags"]],
        "rationale": rk.scrub_rationale(checked["rationale"], {}),
    }


def format_record(record: dict[str, Any]) -> str:
    # A branch name may contain "-->", which would end the hidden line early and
    # show the rest as comment text. Escaped, it reads back as the same JSON.
    text = json.dumps(record, sort_keys=True, separators=(",", ":"))
    text = text.replace("<", "\\u003c").replace(">", "\\u003e").replace("@", "\\u0040")
    return "<!-- reviewer-router:record " + text + " -->"


def reopen_notes_after(
    earlier: dict[str, Any], decision: dict[str, Any], reopened: list[str], revision: Any,
) -> dict[str, dict[str, str]]:
    """What each reopened role's reviewer is to look at again, per role.

    A reopen sets the note of each role it names (a reopen without a note clears it,
    since the old note was for an earlier round), and leaves the other roles' notes
    alone. A note is kept while its reopen is retried and through the round it opens.
    """
    notes = {r: dict(v) for r, v in earlier["reopen_notes"].items()}
    note = decision.get("reopen_note")
    if isinstance(revision, str) and _REV.fullmatch(revision):
        for role in ROLES:
            if role in reopened or "all" in reopened:
                if note:
                    notes[role] = {"note": note, "head": revision}
                else:
                    notes.pop(role, None)
    return notes


def next_record(
    decision: dict[str, Any], earlier: dict[str, Any], *, requested: list[str], failed: list[str], reopened: list[str],
    now: str, extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """The routing record after this pass, for a pull request or a design issue. No diff text.

    It holds the item and the revision assessed, the subject with its evidence, who
    holds each role and where their review stands, roles that need a maintainer, and
    reopened roles. ``extra`` adds what only the caller knows: the classifier's answer,
    a subject a maintainer set, carryover, and a design issue's requests and ticks.
    """
    slots, key = decision["slots"], decision["key"]
    is_pr = key.get("kind") == "pr"
    revision = key.get("head_sha") if is_pr else key.get("revision")
    dropped = decision.get("recorded_dropped") or {}
    sent = set(requested) | set(failed)
    roles: dict[str, str] = {}
    status: dict[str, str] = {}
    rounds = dict(earlier["rounds"])
    round_heads = dict(earlier["round_heads"])
    waiting: dict[str, dict[str, Any]] = {}
    for role in ROLES:
        slot = slots[role]
        login = slot.get("login")
        if slot.get("state") == rp.HELD or (slot.get("state") == rp.SELECT and login in sent):
            roles[role] = login
            again = slot.get("rerequest") and login in requested
            verdict = slot.get("verdict") if is_pr or not slot.get("verdict") else "finished"
            status[role] = "awaiting" if again else verdict or "awaiting"
        elif role in earlier["holders"] and role not in dropped:
            roles[role], status[role] = earlier["holders"][role], "awaiting"
        # A reopened role starts a new round once its request has gone out, or once the
        # request already outstanding is confirmed. A reopen that was not carried out
        # (the request failed or was held back, or nobody could be named for an empty
        # role) stays on record with the role, the head it was reopened at and the
        # reason, and the next pass that is not for other roles takes it up. The policy
        # sets "reopen" only on a role this pass acted on.
        how = slot.get("reopen")
        before = earlier["pending_reopen"].get(role)
        if how == "filled":
            continue  # someone holds the role that was to be filled: nothing is pending
        if how == "sent" and before:
            # The request went out on the pass that recorded the reopen: its round starts there.
            rounds[role] = before["at"] or now
            round_heads[role] = before["head"]
        elif how == "group":
            # The core docs group is the subject review: the reopen is done once every
            # group reviewer on the pull request has been asked (or already was).
            explicit = role in reopened or "all" in reopened
            fresh = explicit or not before
            asked_now = [x for x in slots["core_docs"] if x.get("reopen")]
            if slot.get("reopen_self"):
                # The reviewer recorded for the subject role is not in the group: asked like the rest.
                asked_now.append({"login": login, "reopen": slot["reopen_self"]})
            undone = [
                x for x in asked_now
                if x["reopen"] == "withheld" or (x["reopen"] == "rerequest" and x["login"] not in requested)
            ]
            if not undone:
                # A retry keeps the time the reopen was recorded: a review that answers
                # a request sent since then belongs to this round.
                rounds[role] = now if fresh else before["at"] or now
                round_heads[role] = revision if fresh else before["head"]
            else:
                if any(x["login"] in failed for x in undone):
                    why = "request-failed"
                elif any(x["reopen"] == "withheld" for x in undone):
                    why = str((decision.get("strength_capped_by") or ["not-sent"])[0])
                else:
                    why = "not-sent"
                waiting[role] = {
                    "head": revision if fresh else before["head"],
                    "reason": why if _REASON.fullmatch(why) else "not-sent", "empty": False,
                    "at": now if fresh else before["at"],
                }
        elif how == "outstanding" or (how in ("rerequest", "fill") and login in requested):
            rounds[role] = now
            round_heads[role] = revision
        elif how in ("rerequest", "withheld", "fill"):
            explicit = role in reopened or "all" in reopened
            if login in failed:
                why = "request-failed"
            elif how == "fill" and slot.get("state") != rp.SELECT:
                why = str((slot.get("withheld") or [slot.get("reason")])[0] or "no-reviewer-named")
            elif how == "withheld":
                why = str((decision.get("strength_capped_by") or ["not-sent"])[0])
            else:
                why = "not-sent"
            fresh = explicit or not before
            waiting[role] = {
                "head": revision if fresh else before["head"],
                "reason": why if _REASON.fullmatch(why) else "not-sent", "empty": how == "fill",
                "at": now if fresh else before["at"],
            }
            if role in status:
                status[role] = "awaiting"  # reopened: the earlier verdict is not for this round
        elif how is None and before:
            waiting[role] = dict(before)
            if role in status:
                status[role] = "awaiting"
    core = list(earlier["core_docs"])
    # The group's confirmation is for one head. On another head it is not carried on.
    confirmed_head = earlier["core_docs_confirmed_head"] if earlier["core_docs_confirmed_head"] == key.get("head_sha") else None
    if (slots.get("core_docs_group") or {}).get("state") == "CONFIRMED":
        confirmed_head = key.get("head_sha")
        # Everyone the confirmed group run names is recorded, whether the request went
        # out, failed, or was held back (request history unreadable, say). A later run
        # on this head makes the ones that are missing.
        core = sorted(x["login"] for x in slots["core_docs"] if x["state"] in (rp.HELD, rp.SELECT, rp.POOL_ONLY))
    subjects = decision.get("subjects") or {}
    # Roles left to a maintainer, with the reason.
    triage = {}
    for role in ROLES:
        slot = slots[role]
        if slot.get("state") in (rp.TRIAGE, rp.POOL_ONLY):
            why = str((slot.get("withheld") or [slot.get("reason")])[0] or "no-reviewer-named")
            triage[role] = why if _REASON.fullmatch(why) else "needs-a-maintainer"
    if (slots.get("core_docs_group") or {}).get("state") == rp.TRIAGE:
        triage["core_docs"] = "core-docs-change-unconfirmed"
    arch = slots["architecture"]
    item = (
        {"kind": "pr", "pr": key.get("number"), "head": key.get("head_sha"),
         "base": {"ref": key.get("base_ref"), "sha": key.get("base_sha")}}
        if is_pr else {"kind": "design_issue", "issue": key.get("number"), "revision": key.get("revision")}
    )
    record = dict(
        item, schema=RECORD_SCHEMA,
        # The version of the title and description the subject was read from.
        text=key.get("text_sha256"),
        roster_commit=key.get("roster_commit_sha"), policy=key.get("policy_version"),
        subject=subjects.get("primary"), material=sorted(subjects.get("material") or []),
        classification={
            "source": subjects.get("source"), "secondary": list(subjects.get("secondary") or []),
            "evidence": [
                dict({"area": e.get("area_id"), "path": rp.clean(e.get("path"), 160),
                      "declaration": rp.clean(e["declaration"], 80) if e.get("declaration") else None,
                      "proposed": bool(e.get("proposed"))},
                     # On a design issue: a path the classifier proposes, not one the text names.
                     **({"suggested": True} if e.get("suggested") else {}))
                for e in (subjects.get("evidence") or [])[:8]
            ],
            "rationale": rk.scrub_rationale(subjects.get("rationale") or "", {}),
        },
        architecture=[
            {"trigger": t.get("trigger"), "path": t.get("path"), "declaration": t.get("declaration"),
             "clear": bool(t.get("clear"))}
            for t in (arch.get("triggers") or [])[:4]
        ],
        roles=roles, status=status, triage=triage, core_docs=core, core_docs_confirmed_head=confirmed_head,
        rounds=rounds, round_heads=round_heads, pending_reopen=waiting, failed=sorted(failed), at=now,
    )
    reopen_notes = reopen_notes_after(earlier, decision, reopened, revision)
    if reopen_notes:
        record["reopen_notes"] = reopen_notes
    carry = decision.get("carryover") or {}
    if carry.get("design_issue"):
        record["carryover"] = {"issue": carry["design_issue"], "applied": bool(carry.get("applied")),
                               "reason": carry.get("reason")}
    for k, v in (extra or {}).items():
        if v is not None:
            record[k] = dict(record.get(k) or {}, **v) if k == "carryover" and isinstance(v, dict) else v
    return record


def record_with_pending(
    earlier: dict[str, Any], decision: dict[str, Any], reopened: list[str], reason: str, now: str,
) -> str | None:
    """The earlier record, plus the roles a pass that decided nothing was asked to reopen."""
    roles = [r for r in ROLES if r in reopened or "all" in reopened]
    key = decision.get("key") or {}
    head = key.get("head_sha") if key.get("kind") == "pr" else key.get("revision")
    if not roles or not isinstance(head, str) or not _REV.fullmatch(head):
        return earlier["line"]
    try:
        raw = json.loads(_RECORD.search(earlier["line"]).group(1)) if earlier["line"] else {"schema": RECORD_SCHEMA}
    except (ValueError, AttributeError):
        raw = {"schema": RECORD_SCHEMA}
    waiting = {r: dict(v) for r, v in earlier["pending_reopen"].items()}
    slots = decision.get("slots") or {}
    for role in roles:
        # A pass blocked before it decided anything has no slots: the record says who holds the role.
        empty = (slots[role].get("state") != rp.HELD) if isinstance(slots.get(role), dict) else not earlier["holders"].get(role)
        waiting[role] = {"head": head, "reason": reason, "at": now, "empty": empty}
    raw["pending_reopen"] = waiting
    notes = reopen_notes_after(earlier, decision, roles, head)
    if notes:
        raw["reopen_notes"] = notes
    else:
        raw.pop("reopen_notes", None)
    return format_record(raw)


def add_pending(body: str, decision: dict[str, Any], reopened: list[str], reason: str, now: str) -> str | None:
    """``body`` as it was found, with the roles an abandoned pass was asked to reopen on its record.

    Nothing else in the comment changes: it may hold a tick or a record that this pass
    never read. None if there is nothing to add.
    """
    earlier = parse_record(body)
    line = record_with_pending(earlier, decision, reopened, reason, now)
    if not line or line == earlier["line"]:
        return None
    after = parse_record(line)
    said = [x for x in reopen_lines(decision, (), after["pending_reopen"], after["reopen_notes"]) if x not in body]
    block = "\n".join(([""] + said if said else []) + [line])
    if earlier["line"]:
        return body.replace(earlier["line"], block, 1)
    return body.rstrip("\n") + "\n" + block + "\n"


def item_record(
    snap: dict[str, Any], reopen: bool | str | None, routed_before: bool = False, core_docs_group: bool = False,
    unfinished: bool = False, record: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Earlier routing of this item.

    Two traces count: requests made by the router's account (on a design issue, the
    ones its record lists), and the
    router's own comment, which a live pass leaves even when it requests nobody.
    ``unfinished`` says that comment marks the earlier pass as incomplete: the
    requests it made stay, but they do not close the pull request to this pass.
    ``record`` is the routing record read from that comment.
    """
    asked = sorted(
        {e["reviewer"] for e in snap.get("request_events") or [] if e.get("event") == "review_requested" and e.get("actor") == BOT}
    )
    record = record or parse_record(None)
    return {"routed_once": (bool(asked) and not unfinished) or routed_before, "ever_proposed": asked,
            "reopened_roles": reopened_roles(reopen, core_docs_group), "holders": dict(record["holders"]),
            "core_docs": list(record["core_docs"]), "core_docs_confirmed_head": record["core_docs_confirmed_head"],
            "rounds": dict(record["rounds"]),
            "pending_reopen": {r: {"empty": v["empty"], "at": v["at"]} for r, v in record["pending_reopen"].items()}}


# --------------------------------------------------------------------------
# A design issue: the checklist comment is the request, and it is where a review is marked finished


def checklist(body: str | None) -> dict[str, dict[str, bool]]:
    """login -> {"ticked", "asked"} for each line of a ``Reviewers`` checklist.

    ``asked`` is true for a line that mentions the reviewer. A name in code
    formatting is a line the router wrote without asking anyone.
    """
    out: dict[str, dict[str, bool]] = {}
    for box, how, login in _CHECK.findall(body or ""):
        out.setdefault(login.lower(), {"ticked": box != " ", "asked": how == "@"})
    return out


def issue_view(
    snap: dict[str, Any], earlier: dict[str, Any], comment: tuple[int, str, Any] | None, comments: list[dict[str, Any]],
    now: str,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """A design issue as the routing rules read it, and the router's notes about it.

    GitHub has no review requests or reviews on an issue, so they are read from the
    router's record and its ``Reviewers`` comment:

    * a request is a reviewer the record lists as asked, or a line a maintainer added
      to the checklist by hand;
    * a ticked box is a finished review, and a comment the reviewer wrote after being
      asked is partial feedback;
    * a deliberate removal is a person unassigning a reviewer the router assigned, or
      deleting the reviewer's line;
    * an assignee the router did not assign is responsible for implementing the design.
    """
    lines = checklist(comment[1]) if comment else {}
    stamp = comment[2] if comment and isinstance(comment[2], str) and _TIME.fullmatch(comment[2]) else now
    requests, manual = dict(earlier["requests"]), dict(earlier["manual"])
    done, removed = dict(earlier["done"]), dict(earlier["removed"])
    last: dict[str, dict[str, Any]] = {}
    by_bot: dict[str, bool] = {}
    for e in snap.get("assignment_events") or []:
        last[e["assignee"]] = e
        if e["event"] == "assigned":
            by_bot[e["assignee"]] = e.get("actor") == BOT
    timeline_gap = any(g.get("kind") == "timeline" for g in snap.get("data_gaps") or [])
    # The router assigns only reviewers its record asks, and records each assignment it
    # made; one whose closing update failed is still among the record's requests. Other
    # workflows also act as the Actions bot, so the bot's name alone does not make an
    # assignment the router's. Without the timeline, the record is the fallback.
    ours = set(earlier["assigned"]) | set(earlier["requests"])
    by_router = (({m for m, yes in by_bot.items() if yes} & ours) | (set(earlier["assigned"]) if timeline_gap else set())) & set(
        snap.get("assignees") or [])

    gone: set[str] = set()
    for login in sorted(set(requests) | set(manual)):
        asked_at = requests.get(login) or manual.get(login) or ""
        e = last.get(login)
        if (login in requests and e and e["event"] == "unassigned" and by_bot.get(login)
                and e.get("actor") not in ("", BOT) and str(e.get("at") or "") > asked_at):
            at = e["at"] if isinstance(e.get("at"), str) and _TIME.fullmatch(e["at"]) else now
            removed[login] = {"at": at, "by": "self" if e["actor"] == login else "other"}
        elif comment and login not in lines:
            removed[login] = {"at": stamp if stamp > asked_at else now, "by": "other"}
        else:
            continue
        # The request, and the finished review if any, stay in the history for the rotation
        # ("least recently requested"); the issue itself reads only the removal.
        if _TIME.fullmatch(asked_at):
            removed[login]["asked"] = asked_at
            finished = (done.get(login) or {}).get("at")
            if isinstance(finished, str) and _TIME.fullmatch(finished):
                removed[login]["done"] = finished
        gone.add(login)
        for table in (requests, manual, done):
            table.pop(login, None)
    for login, line in lines.items():
        if line["asked"] and login not in requests and login not in manual and login not in gone:
            manual[login] = stamp  # a maintainer added (or put back) this line
            removed.pop(login, None)
    for login in list(done):
        if not lines.get(login, {}).get("ticked"):
            del done[login]  # the box was cleared again
    asked = dict(manual, **requests)
    for login, line in lines.items():
        if line["ticked"] and login in asked and login not in done:
            done[login] = {"at": stamp if stamp > asked[login] else now, "revision": snap.get("text_sha256")}

    events = [{"event": "review_requested", "reviewer": m, "actor": BOT, "at": at} for m, at in requests.items()]
    events += [{"event": "review_requested", "reviewer": m, "actor": "", "at": at} for m, at in manual.items()]
    events += [{"event": "review_request_removed", "reviewer": m, "actor": m if r["by"] == "self" else "", "at": r["at"]}
               for m, r in removed.items()]
    reviews = [{"login": m, "state": "APPROVED", "submitted_at": d["at"], "commit_id": d.get("revision"), "id": 1}
               for m, d in sorted(done.items())]
    for c in comments:
        who, at = rc._login(c.get("user")), c.get("created_at")
        if who in asked and not rr.is_bot(c.get("user")) and isinstance(at, str) and at > asked[who]:
            reviews.append({"login": who, "state": "COMMENTED", "submitted_at": at, "commit_id": None, "id": 0})
    view = dict(
        snap, request_events=events, reviews=reviews, pending=sorted(m for m in asked if m not in done),
        # A finished review is for the revision it was ticked at.
        head_sha=snap.get("text_sha256"),
        implementers=sorted(set(snap.get("assignees") or []) - by_router),
    )
    return view, {"requests": requests, "manual": manual, "done": done, "removed": removed, "by_router": sorted(by_router)}


def issue_after(notes: dict[str, Any], decision: dict[str, Any], requested: list[str], now: str) -> dict[str, Any]:
    """The router's notes about a design issue once this pass's requests are in its comment."""
    slots = decision.get("slots") or {}
    listed = {s["login"] for s in (slots.get(r) or {} for r in ROLES) if s.get("state") == rp.HELD}
    listed |= set(requested) | set(decision.get("extra_engaged") or []) | set(decision.get("offroster_engaged") or [])
    requests = {m: at for m, at in notes["requests"].items() if m in listed}
    manual = {m: at for m, at in notes["manual"].items() if m in listed and m not in requested}
    done = {m: d for m, d in notes["done"].items() if m in listed and m not in requested}
    for m in requested:
        requests[m] = now
    return dict(notes, requests=requests, manual=manual, done=done)


def assignment_plan(after: dict[str, Any], decision: dict[str, Any], snap: dict[str, Any]) -> tuple[list[str], list[str]]:
    """(whom to add as an assignee, whose assignment to remove) on a design issue.

    A reviewer the router asked is assigned while a review role of theirs is
    outstanding. An assignment is removed only if the router made it and the
    reviewer has no outstanding role left. Nobody else's assignment is touched.
    """
    holding = decision.get("roles") or {}
    outstanding = {m for m in after["requests"] if m in holding and m not in after["done"]}
    assignees = set(snap.get("assignees") or [])
    add = sorted(m for m in outstanding if m not in assignees and m not in set(after.get("unassignable") or []))
    drop = sorted(m for m in after.get("by_router") or [] if m in assignees and m not in outstanding)
    return add, drop


def routable(snap: dict[str, Any]) -> bool:
    """Whether the rules would route this item at all (before any cost is spent on it)."""
    gaps = {g.get("kind") for g in snap.get("data_gaps") or []}
    if gaps & {"item", "head-moved"} or snap.get("state") != "open":
        return False
    labels = set(snap.get("labels") or [])
    if rp.BACKLOG_LABEL in labels:
        return False
    if snap.get("kind") == "pr":
        return not snap.get("draft")
    return rp.DESIGN_LABEL in labels and rp.READY_LABEL in labels


def design_link(
    read: Any, repo: str, snap: dict[str, Any], forced: int | None, confirmed_by: str | None = None,
) -> tuple[dict[str, Any] | None, list[str], str | None, dict[str, Any] | None]:
    """The design issue a pull request implements, when a maintainer confirmed that.

    Returns (links for the policy, maintainers, the issue's current text digest, a
    note for the record). Marking a design issue ready for review and confirming that
    a pull request implements it are separate decisions, so only the second carries
    the issue's subject reviewer over: a maintainer runs the router with
    ``carryover_from`` (``forced``), and ``confirmed_by`` is who did. The issue must
    be one the router routed, with a recorded subject reviewer who was asked.

    Without that, a routed design issue that the description names with a closing
    keyword is only a candidate, noted on the comment for a maintainer to confirm.
    It is "link-not-confirmed" when the pull request's author is the issue's author or
    one of its implementers, and "link-not-corroborated" otherwise.
    """
    numbers = [forced] if forced else [c.get("issue") for c in (snap.get("link_candidates") or [])[:3]]
    found: list[tuple[int, dict[str, Any], dict[str, Any]]] = []
    uncorroborated: int | None = None

    def note(n: int, reason: str) -> dict[str, Any]:
        return {"issue": n, "applied": False, "reason": reason, "set": bool(forced)}

    for n in numbers:
        if not isinstance(n, int) or isinstance(n, bool) or n < 1 or n == snap.get("number"):
            continue
        comment, _complete = find_comment(read, repo, n)
        rec = parse_record(comment[1] if comment else None)
        reviewer = rec["holders"].get("subject")
        if rec["kind"] != "design_issue" or not rec["subject"] or not reviewer or reviewer not in rec["requests"]:
            if forced:
                return None, [], None, note(n, "design-issue-has-no-recorded-subject-reviewer")
            continue
        issue = rc.build_issue_snapshot(read, repo, n)
        if any(g.get("kind") == "item" for g in issue.get("data_gaps") or []):
            if forced:
                return None, [], None, note(n, "design-issue-unreadable")
            continue
        if not forced:
            implementers = set(issue.get("assignees") or []) - set(rec["assigned"])
            if not snap.get("author") or snap["author"] not in ({issue.get("author")} | implementers):
                uncorroborated = n
                continue
        found.append((n, rec, issue))
    if not forced:
        # Candidates only: a maintainer confirms a link with ``carryover_from``.
        if len(found) > 1:
            return None, [], None, note(found[0][0], "several-linked-design-issues")
        if found:
            return None, [], None, note(found[0][0], "link-not-confirmed")
        if uncorroborated:
            return None, [], None, note(uncorroborated, "link-not-corroborated")
        return None, [], None, None
    if len(found) == 1:
        n, rec, issue = found[0]
        by = confirmed_by or "maintainer"  # a local run that names nobody
        link = {"pr": snap["number"], "confirmed_by": by, "confirmed_subject_reviewer": rec["holders"]["subject"],
                "confirmed_area_id": rec["subject"], "design": {"issue": n, "title_body_sha256": rec["revision"]}}
        return ({"records": [link], "revision": f"{n}:{rec['revision']}"}, [by], issue.get("text_sha256"),
                dict({"issue": n, "set": True}, **({"by": confirmed_by} if confirmed_by else {})))
    if len(found) > 1:
        return None, [], None, note(found[0][0], "several-linked-design-issues")
    if uncorroborated:
        return None, [], None, note(uncorroborated, "link-not-corroborated")
    return None, [], None, None


def parse_away(text: str | None) -> set[str]:
    return {t.lower() for t in re.split(r"[\s,;]+", text or "") if _LOGIN.fullmatch(t)}


# --------------------------------------------------------------------------
# Public report: no pools, no availability, no text from the item

_SAFE = re.compile(r"[^A-Za-z0-9_./ >-]")
_PLAIN = {
    "area-has-no-reviewers": "no reviewer is listed for this area",
    "area-exhausted": "no listed reviewer for this area is eligible",
    "no-eligible-second-reader": "nobody is eligible",
    "material-areas-unknown": "the subject is not decided yet",
    "subject-unclear: multiple-areas-no-classifier": "the changed paths fall in several areas",
    "subject-unclear: subject-unmapped": "the changed library paths are not in any listed area",
    "subject-unclear: partly-unmapped": "some changed library paths are not in any listed area",
    "no-eligible-core-reviewer": "no core docs reviewer is eligible",
    "core-docs-change-unconfirmed": "a maintainer decides whether this change needs the core docs group",
    "only-topic-limited-reviewers": "the only eligible reviewers for this area have a topic limit",
    "subject-unclear: no-mapped-area": "the changed paths are not in any listed area",
    "subject-unclear: no-paths-no-classifier": "no changed paths",
    "subject-unclear: changed-file-listing-incomplete": "the changed-file list could not be read in full",
    "tie-break-salt-missing": "a tie could not be broken",
    "ledger-missing": "request history was unreadable",
    "removals-unknown": "removed requests could not be read",
    "reviewers-unknown": "existing reviews could not be read",
    "pending-unknown": "pending requests could not be read",
    "subject-unclear: classifier-unclear": "the classifier could not tell which area is the subject",
    "subject-unclear: classifier-none-listed": "the classifier found no listed area that fits",
    "subject-unclear: classifier-disagrees-with-paths": "the classifier's subject is not an area of the changed paths",
    "subject-unclear: classifier-primary-without-valid-evidence": "the classifier cited no changed path for its subject",
    "no-eligible-architecture-reviewer": "no eligible Architecture-list reviewer has an approved scope for this",
    "not-a-design-issue": "the issue does not have the `design` label",
    "not-marked-ready-for-review": "the issue does not have the `ready for review` label",
    "backlog": "the pull request is in the backlog",
    "ready-label-not-set-by-a-maintainer": "the `ready for review` label was not set by a person with triage access or above",
}
# The same reasons, worded for a design issue, which has text and no changed paths.
_ISSUE_PLAIN = {
    "backlog": "the issue is in the backlog",
    "subject-unclear: no-paths-no-classifier":
        "the issue text names no library path; a maintainer can set the subject with `subject`",
    "subject-unclear: no-mapped-area":
        "the paths the issue names are not in any listed area; a maintainer can set the subject with `subject`",
    "subject-unclear: subject-unmapped":
        "the library paths the issue names are not in any listed area; a maintainer can set the subject with `subject`",
    "subject-unclear: partly-unmapped":
        "some library paths the issue names are not in any listed area; a maintainer can set the subject with `subject`",
    "subject-unclear: multiple-areas-no-classifier":
        "the paths the issue names fall in several areas; a maintainer can set the subject with `subject`",
    "subject-unclear: classifier-primary-without-valid-evidence":
        "the classifier cited no path that the issue names or the roster lists for its subject; a maintainer can set "
        "the subject with `subject`",
}
_CARRY = {
    "topic-no-longer-fits": "this PR's subject is not the design's subject",
    "not-on-roster-for-area": "the design's subject reviewer is not listed for this area",
    "is-author-or-implementer": "the design's subject reviewer is this PR's author",
    "request-removed-on-this-item": "the request to the design's subject reviewer was removed",
    "subject-slot-already-held": "the subject review already has a reviewer",
    "reviewer-holds-the-second-reader-role": "the design's subject reviewer already holds the second reader role on this PR",
    "subject-unclear": "the subject is not decided yet",
    "several-linked-design-issues": "the PR names more than one routed design issue",
    "link-not-corroborated": "the PR's author is neither the design issue's author nor its implementer; a maintainer "
                             "can confirm the link by running the router with `carryover_from`",
    "design-issue-has-no-recorded-subject-reviewer": "that issue has no recorded subject reviewer",
    "design-issue-unreadable": "that issue could not be read",
}
_GONE = {
    "request-removed": "the request to the reviewer recorded for this role was removed",
    "not-on-roster": "the reviewer recorded for this role is no longer on the roster",
    "is-author-or-automation": "the reviewer recorded for this role can no longer review this PR",
    # Availability is private (it comes from a secret): give no reason for these.
    "unavailable": "the reviewer recorded for this role no longer holds it",
    "topic-limited": "the reviewer recorded for this role no longer holds it",
    "out-of-scope": "the reviewer recorded for this role no longer holds it",  # scopes are private too
}
_ROLE_NAMES = {"subject": "subject review", "second_reader": "second reader", "architecture": "architecture review",
               "all": "subject review and second reader"}


_PENDING = {
    "request-failed": "the request failed",
    "not-sent": "the request was not sent",
    "no-reviewer-named": "no reviewer could be named",
    "pull-request-changed": "the pull request kept changing",
    "issue-changed": "the issue kept changing",
    "record-not-saved": "the routing record could not be saved",
}


def code(text: Any, limit: int = 120) -> str:
    """Backticked text from a fixed safe alphabet, so nothing renders or notifies."""
    return "`" + _SAFE.sub("?", str(text))[:limit] + "`"


def plain(reason: Any) -> str:
    return _PLAIN.get(str(reason), _SAFE.sub("?", str(reason))[:80])


def uncovered_lines(arch: dict[str, Any], attention: list[bool]) -> list[str]:
    """For a maintainer: triggers outside the scope of the architecture reviewer asked."""
    left = arch.get("uncovered") or []
    if not left or arch.get("state") not in (rp.SELECT, rp.HELD):
        return []
    attention[0] = True
    return trigger_lines({"triggers": left, "trigger_count": len(left), "reason": "outside-scope"})


def trigger_lines(arch: dict[str, Any]) -> list[str]:
    """For a maintainer: the architecture triggers found, each with its evidence."""
    lead = "a maintainer decides whether to ask for a review."
    if arch.get("reason") == "outside-scope":
        lead = "this is outside the approved scope of the reviewer asked. A maintainer decides whether to ask someone else."
    elif arch.get("reason") == "no-eligible-architecture-reviewer":
        lead = "no eligible reviewer on the Architecture list has an approved scope for this. A maintainer decides whom to ask."
    out = []
    for t in arch["triggers"][:4]:
        extra = f" ({_SAFE.sub('?', str(t['detail']))[:60]})" if t.get("detail") else ""
        decl = f", declaration {code(t['declaration'])}" if t.get("declaration") else ""
        out.append(f"- Architecture: {lead} Trigger: {code(t['trigger'])} at {code(t['path'])}{decl}{extra}")
    if arch.get("trigger_count", 0) > 4:
        out.append(f"- Architecture: {arch['trigger_count'] - 4} more trigger(s)")
    if arch.get("reason") == "trigger-not-clear":
        out.append(
            "- Architecture: to ask a reviewer on the Architecture list about these, run the router with `reopen` "
            "set to `architecture`."
        )
    return out


def subject_lines(decision: dict[str, Any]) -> list[str]:
    """Where the subject came from, when it is not simply the area of the paths."""
    subjects = decision.get("subjects") or {}
    if subjects.get("source") == "maintainer":
        return ["- Subject: set by a maintainer."]
    if subjects.get("source") != "classifier":
        return []
    cited = [
        code(e["path"]) + (f" ({code(e['declaration'])})" if e.get("declaration") else "")
        + (" (where it proposes the work belongs)" if e.get("suggested") else "")
        for e in subjects.get("evidence") or [] if e.get("area_id") == subjects.get("primary")
    ][:2]
    # The model's one line, cut to the classifier's own plain alphabet (no backtick, mention, link or markup).
    said = rk.scrub_rationale(subjects.get("rationale") or "", {})
    why = f", because `{said}`" if said else ""
    return ["- Subject: suggested by the classifier from " + (" and ".join(cited) or "the description") + why + "."]


def reopen_lines(
    decision: dict[str, Any], reopened: tuple[str, ...] | list[str], pending: dict[str, dict[str, Any]] | None,
    notes: dict[str, dict[str, str]] | None = None,
) -> list[str]:
    key = decision["key"]
    at = f"head `{str(key.get('head_sha'))[:7]}`" if key.get("kind") == "pr" else f"revision `{str(key.get('revision'))[:7]}`"
    names = dict(_ROLE_NAMES)
    if ((decision.get("slots") or {}).get("architecture") or {}).get("reopen"):
        names["all"] = "subject review, second reader and architecture review"
    out = [f"- Reopened: {names[role]}, at {at}." for role in reopened if role in names]
    for role, entry in sorted((pending or {}).items()):
        where = "head" if key.get("kind") == "pr" else "revision"
        out.append(
            f"- Reopen not carried out yet: {names[role]}, reopened at {where} `{entry['head'][:7]}` "
            f"({plain(_PENDING.get(entry['reason'], entry['reason']))}). The next run retries it."
        )
    where = "head" if key.get("kind") == "pr" else "revision"
    for role, entry in sorted((notes or {}).items()):
        if role in names:
            # Checked when it was given and when the record was read: plain text, no markup.
            out.append(f"- To look at again ({names[role]}, reopened at {where} `{entry['head'][:7]}`): {entry['note']}")
    return out


def issue_report(
    decision: dict[str, Any], roster: rp.Roster, *, mode: str, planned: list[str], requested: list[str],
    notes: list[str], after: dict[str, Any] | None = None, show_names: bool = False, complete: bool = True,
    record_line: str | None = None, reopened: tuple[str, ...] | list[str] = (),
    pending: dict[str, dict[str, Any]] | None = None, mention: bool = False,
) -> tuple[str, bool]:
    """The ``Reviewers`` comment of a design issue. Return (Markdown body, whether a maintainer needs to look).

    One checklist line per reviewer, with every role they cover and whether their
    review is outstanding, then the roles that need a maintainer. With ``mention``
    each reviewer asked is mentioned, which is the request; without it (the job
    summary, a dry run) names are in code formatting and notify nobody.
    """
    live = mode == "live"
    attention = [bool(notes)]
    lines = [MARKER if complete else MARKER_INCOMPLETE, "**Reviewers**" + ("" if live else " (dry run: nobody was asked)"), ""]
    if decision.get("status") != rp.ROUTED:
        reason = decision.get("reason")
        lines.append(f"Not routed: {_ISSUE_PLAIN.get(str(reason)) or plain(reason)}.")
        lines += [f"- Note: {n}" for n in notes]
        return "\n".join(lines) + "\n", attention[0]
    slots, subjects, key = decision["slots"], decision["subjects"], decision["key"]
    after = after or {}
    primary = subjects.get("primary")
    area = f" ({_SAFE.sub('?', roster.area(primary).title)})" if primary else ""
    labels = {"subject": "subject review" + area, "second_reader": "second reader", "architecture": "architecture review"}
    left = set(decision.get("left_for_next_run") or [])
    rerun = bool(decision.get("would_add_after_reopen"))
    dropped = decision.get("recorded_dropped") or {}

    def name(login: str, new: bool) -> str:
        if new and not live and not show_names:
            return "a reviewer (name withheld)"  # a dry run's output is public
        shown = roster.show(login)
        return "@" + shown if mention and live and _LOGIN.fullmatch(shown) else code(shown)

    people: dict[str, list[str]] = {}
    for role in ROLES:
        s = slots[role]
        if s.get("state") == rp.HELD or (
            s.get("state") == rp.SELECT and (s["login"] in requested or (not live and s["login"] in planned))
        ):
            people.setdefault(s["login"], []).append(role)
    for login in list(decision.get("extra_engaged") or []) + list(decision.get("offroster_engaged") or []):
        people.setdefault(login, [])
    for login, roles in people.items():
        mine = [slots[r] for r in roles]
        new = any(x["state"] == rp.SELECT for x in mine)
        finished = all(x.get("verdict") for x in mine) if mine else login in (after.get("done") or {})
        if finished:
            standing = "review finished" + (
                " (on an earlier revision)" if any(x.get("holder_state") == "stale" for x in mine) else "")
        elif any(x.get("holder_state") == "partial" for x in mine):
            standing = "awaiting review (commented so far)"
        else:
            standing = "awaiting review"
        ticked = finished
        if new:
            # A live pass words a new request as later passes do: "awaiting review".
            status = standing if live else "would be asked"
        elif any(x.get("rerequest") for x in mine) and login in requested:
            status, ticked = "another look requested", False
        elif any(x.get("rerequest") for x in mine) and not live and login in planned:
            status = standing + "; would be asked for another look"
        elif any(x.get("rerequest") or x.get("reopen") == "withheld" for x in mine):
            attention[0] = True
            status = standing + "; another look was not requested, the next run asks"
        elif any(x.get("reopen") in ("not-requestable", "topic-limited") for x in mine):
            attention[0] = True
            status = standing + "; the router does not ask this reviewer, a maintainer can ask for another look"
        else:
            status = standing
        what = " and ".join(labels[r] for r in roles) or (
            "added by a maintainer" if login in (after.get("manual") or {}) else "no review role at present")
        if login in set(after.get("unassignable") or []) and not ticked:
            status += "; not added as an assignee (GitHub does not allow it)"
        lines.append(f"- [{'x' if ticked else ' '}] {name(login, new)}, {what}: {status}")

    covered = {r for roles in people.values() for r in roles}
    for role in ROLES:
        s = slots[role]
        st = s.get("state")
        if role in covered or st == "NONE":
            if role == "architecture":
                lines += uncovered_lines(s, attention)
            continue
        if role == "architecture" and st == rp.TRIAGE:
            attention[0] = True
            lines += trigger_lines(s)
            continue
        label = labels[role][0].upper() + labels[role][1:]
        why = f" ({_GONE[dropped[role]].replace('this PR', 'this issue')})" if dropped.get(role) in _GONE else ""
        if st == rp.SELECT:
            if s["login"] in left:
                text = "nobody asked (this run was for other roles only; run the router again to fill this)"
            else:
                text = "nobody asked" + (
                    " (already routed once; run the router with `reopen` set to this role to fill this)" if rerun else "")
        else:
            attention[0] = True
            reasons = (s.get("withheld") or [s.get("reason")]) if st == rp.POOL_ONLY else [s.get("reason")]
            text = "needs a maintainer (" + (
                ", ".join(_ISSUE_PLAIN.get(str(r)) or plain(r) for r in reasons if r) or "no reviewer could be named") + ")"
        lines.append(f"- {label}: {text}{why}")
    lines += subject_lines(decision)
    if "topic-limited-reviewer-not-requested" in (decision.get("flags") or []):
        attention[0] = True
        lines.append(
            "- Note: a listed reviewer with a topic limit was not asked. A maintainer can ask them if this "
            "design is within their topics."
        )
    if pending:
        attention[0] = True
    lines += reopen_lines(decision, reopened, pending, parse_record(record_line)["reopen_notes"] if record_line else None)
    lines += [f"- Note: {n}" for n in notes]
    lines += [
        "",
        "<sub>Reviewers: tick your box when your review is finished (a maintainer can tick it for you). "
        f"Rules: `docs/ReviewerRouting.md`. Roster: `{rp.ROSTER_DOC_PATH}` at `{str(key.get('roster_commit_sha'))[:7]}`. "
        f"Revision `{str(key.get('revision'))[:7]}` of the title and description. Review states are as of this run. "
        "A review request is not an approval requirement; maintainers decide.</sub>",
    ]
    if record_line:
        lines.append(record_line)
    return "\n".join(lines) + "\n", attention[0]


OTHER_PR_REVIEWERS = "- Also on this pull request, outside these roles: "
PR_ROLE_LABEL = {"subject": "Subject review", "second_reader": "Second reader", "architecture": "Architecture review"}


def reviewer_standing(roster: rp.Roster, reviewer: dict[str, Any]) -> str:
    """Where a reviewer already on the pull request stands in the current round."""
    verdict, state = reviewer.get("verdict"), reviewer.get("holder_state")
    who = code(roster.show(reviewer["login"]))
    if verdict:
        text = f"{who} " + ("approved" if verdict == "approved" else "requested changes")
        return text + (" (on an earlier commit)" if state == "stale" else "")
    if state == "partial":
        return f"awaiting {who} (commented so far, no verdict yet)"
    return f"awaiting {who}"


def other_pr_reviewers_line(roster: rp.Roster, reviewers: list[dict[str, Any]]) -> str:
    return OTHER_PR_REVIEWERS + "; ".join(reviewer_standing(roster, reviewer) for reviewer in reviewers)


def public_report(
    decision: dict[str, Any], roster: rp.Roster, *, mode: str, planned: list[str], requested: list[str],
    failed: list[str], notes: list[str], show_names: bool = False, complete: bool = True,
    record_line: str | None = None, reopened: tuple[str, ...] | list[str] = (),
    pending: dict[str, dict[str, Any]] | None = None, carry: dict[str, Any] | None = None,
) -> tuple[str, bool]:
    """The routing comment of a pull request. Return (Markdown body, whether a maintainer needs to look)."""
    live = mode == "live"
    attention = [bool(failed or notes)]
    rerun = bool(decision.get("would_add_after_reopen"))
    left = set(decision.get("left_for_next_run") or [])
    dropped = decision.get("recorded_dropped") or {}
    lines = [MARKER if complete else MARKER_INCOMPLETE, "**Reviewer routing**" + ("" if live else " (dry run: nothing was requested)"), ""]

    def who(login: str) -> str:
        return code(roster.show(login))

    def asked(login: str, how: str = "`reopen` set to this role") -> str:
        if login in requested:
            # Worded as a later pass shows a request still outstanding, so that the next
            # pass, with nothing changed, leaves the comment as it is.
            return f"awaiting {who(login)}"
        if login in failed:
            return f"could not request {who(login)}"
        if not live and login in planned:
            # A dry run's output is public on a public repository; #569 keeps proposals to maintainers.
            return f"would request {who(login)}" if show_names else "would request a reviewer (name withheld)"
        if login in left:
            return "no request sent (this run was for other roles only; run the router again to fill this)"
        return "no request sent" + (f" (already routed once; run the router with {how} to fill this)" if rerun else "")

    if decision.get("status") != rp.ROUTED:
        lines.append(f"Not routed: {plain(decision.get('reason'))}.")
        lines += [f"- Note: {n}" for n in notes]
        return "\n".join(lines) + "\n", attention[0]

    def on_pr(s: dict[str, Any]) -> str:
        """A reviewer already on the pull request: where they stand, and what a reopen did."""
        login = s["login"]
        standing = reviewer_standing(roster, s)
        if s.get("rerequest") and login in failed:
            attention[0] = True
            return f"could not ask {who(login)} for another look, the next run asks again; {standing}"
        how = s.get("reopen_self") or s.get("reopen")
        if how == "withheld" or (s.get("rerequest") and live and login not in requested):
            attention[0] = True
            return f"{standing}; another look was not requested, the next run asks"
        if how == "not-requestable":
            attention[0] = True
            return f"{standing}; the router does not request this reviewer, a maintainer can ask for another look"
        if s.get("rerequest") and login in requested:
            return f"asked {who(login)} for another look"
        if s.get("rerequest") and not live and login in planned:
            return f"would ask {who(login)} for another look"
        return standing

    def slot(label: str, s: dict[str, Any], role: str) -> str:
        st = s.get("state")
        why = f" ({_GONE[dropped[role]]})" if dropped.get(role) in _GONE else ""
        if st == rp.HELD:
            return f"- {label}: {on_pr(s)}"
        if st == rp.SELECT:
            if s["login"] in failed:
                attention[0] = True
            return f"- {label}: {asked(s['login'])}{why}"
        if st == "FILLED_BY_FANOUT":
            # The policy's selections are not requests: say "covered" only for someone
            # already on the PR, someone requested, or (in a dry run) someone planned.
            covered = any(
                x["state"] == rp.HELD
                or (x["state"] == rp.SELECT and (x["login"] in requested or (not live and x["login"] in planned)))
                for x in decision["slots"]["core_docs"]
            )
            if covered:
                return f"- {label}: covered by the core docs reviewers"
            attention[0] = True
            return f"- {label}: needs a maintainer (no core docs reviewer was requested)"
        attention[0] = True
        if st == rp.POOL_ONLY:
            reason = ", ".join(plain(r) for r in (s.get("withheld") or [s.get("reason")]) if r)
            return f"- {label}: needs a maintainer ({reason or 'no reviewer could be named'}){why}"
        return f"- {label}: needs a maintainer ({plain(s.get('reason'))}){why}"

    subjects, slots = decision["subjects"], decision["slots"]
    primary = subjects.get("primary")
    area = f" ({_SAFE.sub('?', roster.area(primary).title)})" if primary else ""
    carried, carry = decision.get("carryover") or {}, carry or {}
    design = carried.get("design_issue") or carry.get("issue")
    line = slot(f"{PR_ROLE_LABEL['subject']}{area}", slots["subject"], "subject")
    reason = carry.get("reason") or (carried.get("reason") if carried.get("design_issue") else None)
    if design and (carried.get("applied") or carry.get("applied")) and slots["subject"].get("state") in (rp.HELD, rp.SELECT):
        line += f" (carried over from design issue #{int(design)})"
        reason = None
    lines.append(line)
    lines += subject_lines(decision)
    if design and reason == "link-not-confirmed":
        lines.append(
            f"- Carryover candidate: design issue #{int(design)}, which this PR's description closes. If this PR "
            "implements it, a maintainer can run the router with `carryover_from` set to that issue to ask its "
            "subject reviewer.")
    elif design and reason:
        # Whether a reviewer is available is private: no reason is given for that.
        why = _CARRY.get(str(reason), "the design's subject reviewer cannot be asked for this PR")
        lines.append(f"- Carryover from design issue #{int(design)} does not apply: {why}.")
    fan = slots["core_docs"]
    if (slots.get("core_docs_group") or {}).get("state") == rp.TRIAGE:
        attention[0] = True
        held = [reviewer_standing(roster, x) for x in fan if x["state"] == rp.HELD]
        on_it = (" Already on this PR: " + "; ".join(held) + ".") if held else ""
        lines.append(
            "- Core docs: this PR changes a core process document. The core docs group is asked only when a change "
            "alters policy, key guidance, how people work, or what a template asks for. A maintainer decides; to "
            "request the group, run the router with `core_docs_group`." + on_it
        )
    elif fan:
        parts = []
        for f in fan:
            if f["state"] == rp.HELD:
                parts.append(on_pr(f))
            elif f["state"] == rp.SELECT:
                if f["login"] in failed:
                    attention[0] = True
                parts.append(asked(f["login"], "`core_docs_group`"))
        if any(f["state"] == rp.POOL_ONLY for f in fan):
            attention[0] = True
            parts.append("needs a maintainer (no reviewer could be named)")
        lines.append("- Core docs: " + ("; ".join(parts) or "nobody to request"))
    second = slots["second_reader"]
    line = slot(PR_ROLE_LABEL["second_reader"], second, "second_reader")
    if second.get("tier") == "full-roster-fallback" and second.get("state") == rp.SELECT:
        line += " (fewer than two eligible reviewers outside this PR's areas, so chosen from the full roster)"
    elif second.get("state") == rp.HELD and second.get("independence") == "in-area":
        # Someone already on the pull request keeps the role, but the guidance asks for an
        # independent read: say so, so that a maintainer can ask someone from outside.
        attention[0] = True
        line += " (also listed for this PR's subject area, so not an independent read; a maintainer can ask someone from outside it)"
    lines.append(line)
    arch = slots["architecture"]
    if arch.get("state") == rp.TRIAGE:
        attention[0] = True
        lines += trigger_lines(arch)
    elif arch.get("state") != "NONE":
        t = (arch.get("covered") or arch.get("triggers") or [None])[0]
        lines.append(slot(
            PR_ROLE_LABEL["architecture"] + (f" ({code(t['trigger'])} at {code(t['path'])})" if t else ""), arch, "architecture"))
        lines += uncovered_lines(arch, attention)
    others = decision.get("others") or []
    if others:
        # Someone else asked them, or they reviewed unasked: they hold no role, but their
        # request or verdict is shown.
        lines.append(other_pr_reviewers_line(roster, others))
    if "topic-limited-reviewer-not-requested" in (decision.get("flags") or []):
        attention[0] = True
        lines.append(
            "- Note: a listed reviewer with a topic limit was not requested. A maintainer can ask them if this "
            "change is within their topics."
        )
    key = decision["key"]
    if pending:
        attention[0] = True
    lines += reopen_lines(decision, reopened, pending, parse_record(record_line)["reopen_notes"] if record_line else None)
    for n in notes:
        lines.append(f"- Note: {n}")
    lines += [
        "",
        f"<sub>Rules: `docs/ReviewerRouting.md`. Roster: `{rp.ROSTER_DOC_PATH}` at `{str(key.get('roster_commit_sha'))[:7]}`. "
        f"Head `{str(key.get('head_sha'))[:7]}`. Review states are as of this run. "
        "A review request is not an approval requirement; maintainers decide when to merge.</sub>",
    ]
    if record_line:
        lines.append(record_line)
    return "\n".join(lines) + "\n", attention[0]


def list_comments(api: Any, repo: str, number: int) -> tuple[list[dict[str, Any]], bool]:
    """(the comments on an item, whether the listing was complete)."""
    items, gap = rr.get_paged(api, f"repos/{repo}/issues/{number}/comments", 5)
    return [c for c in items if isinstance(c, dict)], gap is None


def router_comment(items: list[dict[str, Any]]) -> tuple[int, str, Any] | None:
    """(id, body, last update) of the router's own comment among ``items``."""
    for c in items:
        if rc._login(c.get("user")) == BOT and str(c.get("body") or "").startswith(_MARKER_PREFIX):
            if isinstance(c.get("id"), int):
                return c["id"], str(c.get("body") or ""), c.get("updated_at")
    return None


def same_comment(a: str, b: str) -> bool:
    """Whether two comments differ only in the time their records were written."""
    def settled(body: str) -> str:
        found = _RECORD.search(body)
        try:
            raw = json.loads(found.group(1)) if found else None
        except ValueError:
            raw = None
        if not found or not isinstance(raw, dict):
            return body.strip()
        raw.pop("at", None)
        return body[:found.start(1)].strip() + json.dumps(raw, sort_keys=True) + body[found.end(1):].strip()
    return settled(a) == settled(b)


def find_comment(api: Any, repo: str, number: int) -> tuple[tuple[int, str] | None, bool]:
    """(the router's existing comment, whether the listing was complete)."""
    items, complete = list_comments(api, repo, number)
    found = router_comment(items)
    return (found[:2] if found else None), complete


# --------------------------------------------------------------------------
# One run


def replace_review_standing(
    line: str, roster: rp.Roster, snap: dict[str, Any], login: str, since: str | None,
) -> tuple[str, str | None]:
    """Replace a recognized standing in a bot-rendered role line."""
    state, verdict = rp.review_status(snap, login, since)
    who = re.escape(code(login))
    # Existing comments use the casing in the roster at the time of rendering.
    pattern = re.compile(
        rf"(?:(?<=: )|(?<=; ))"
        rf"(?:awaiting {who}(?: \(commented so far, no verdict yet\))?"
        rf"|{who} (?:approved|requested changes)(?: \(on an earlier commit\))?"
        rf"|asked {who} for another look)(?=$|[.;]| \()",
        re.IGNORECASE,
    )
    match = pattern.search(line)
    if match is None:
        return line, None
    if match[0].startswith("asked ") and not verdict and state != "partial":
        return line, "awaiting"
    standing = reviewer_standing(roster, {"login": login, "holder_state": state, "verdict": verdict})
    return line[:match.start()] + standing + line[match.end():], verdict or "awaiting"


def refresh_role_standings(
    lines: list[str], earlier: dict[str, Any], snap: dict[str, Any], roster: rp.Roster,
    engaged: set[str], core: set[str],
) -> None:
    """Refresh named role standings and their recorded verdicts in place."""
    record_line = earlier["line"]
    record = json.loads(_RECORD.fullmatch(record_line).group(1))
    status = record.get("status")
    if not isinstance(status, dict):
        return
    before = dict(status)
    pending = earlier["pending_reopen"]
    for role, login in earlier["holders"].items():
        if login not in engaged or role in pending:
            continue
        label = PR_ROLE_LABEL[role]
        for index, line in enumerate(lines):
            if line.startswith((f"- {label}: ", f"- {label} (")):
                lines[index], verdict = replace_review_standing(line, roster, snap, login, earlier["rounds"].get(role))
                if verdict is not None:
                    status[role] = verdict
                break

    # Confirmed Core Docs reviewers share the subject round when the group is the subject.
    group_is_subject = (
        earlier["subject"] == roster.core_area_id
        and earlier["core_docs_confirmed_head"] == snap["head_sha"]
    )
    if core and not (group_is_subject and "subject" in pending):
        since = earlier["rounds"].get("subject") if group_is_subject else None
        for index, line in enumerate(lines):
            if line.startswith("- Core docs: "):
                for login in sorted(core & engaged):
                    line, _ = replace_review_standing(line, roster, snap, login, since)
                lines[index] = line
                break

    if status != before:
        index = lines.index(record_line + "\n") if record_line + "\n" in lines else lines.index(record_line)
        lines[index] = lines[index].replace(record_line, format_record(record), 1)


def refresh_review_comment(
    repo: str, number: int, *, read: Any, write: Any, roster: rp.Roster, mode: str, verdicts: bool,
) -> tuple[int, str]:
    """Refresh review status in a completed PR comment, without routing it."""
    existing, complete = find_comment(read, repo, number)
    if not complete or not existing:
        return 0, "No completed routing comment could be read.\n"
    comment_id, body = existing
    earlier = parse_record(body)
    if not body.startswith(MARKER) or earlier["kind"] != "pr" or earlier["sending"]:
        return 0, "No completed routing comment could be read.\n"

    snap = rp.normalize_snapshot(rc.build_pr_snapshot(read, repo, number, reviews_only=True))
    if snap["data_gaps"] or not routable(snap) or snap["head_sha"] != earlier["head"]:
        return 0, "Waiting for a complete review snapshot and routing record for the current open PR.\n"

    lines = body.splitlines(keepends=True)
    core = set(earlier["core_docs"])
    # An incidental Core Docs edit can list existing reviewers before the full
    # group is confirmed and recorded. Those reviewers already appear by role.
    if roster.core_area_id:
        core_line = next((line.lower() for line in lines if line.startswith("- Core docs: ")), "")
        core.update(login for login in roster.area(roster.core_area_id).members if code(login) in core_line)
    excluded = set(snap["automation"]) | {snap["author"]} | rp.tombstoned(snap, None).keys()
    engaged = set(rp.engaged_people(snap, None)) - excluded
    if verdicts:
        refresh_role_standings(lines, earlier, snap, roster, engaged, core)
    people = engaged - core - set(earlier["holders"].values())
    others = []
    for login in sorted(people):
        if _LOGIN.fullmatch(login) and not rp.is_automation_login(login):
            state, verdict = rp.review_status(snap, login)
            others.append({"login": login, "holder_state": state, "verdict": verdict})

    updated = [other_pr_reviewers_line(roster, others) + "\n"] if others else []
    for index, line in enumerate(lines):
        if line.startswith(OTHER_PR_REVIEWERS):
            lines[index:index + 1] = updated
            break
    else:
        footer = next((i for i, line in enumerate(lines) if line.startswith("<sub>Rules: ")), None)
        if footer is None:
            return 0, "The routing comment has an unrecognized format.\n"
        index = footer - 1 if footer and lines[footer - 1] == "\n" else footer
        lines[index:index] = updated
    new_body = "".join(lines)
    if new_body == body:
        return 0, f"Mode `{mode}`. Comment: unchanged.\n"
    if mode == "dry-run":
        if verdicts:
            return 0, f"Mode `{mode}`. Comment: would update review standings.\n"
        return 0, f"Mode `{mode}`. Comment: would update the extra reviewers ({len(others)}).\n"

    again, complete = find_comment(read, repo, number)
    if not complete or again != existing:
        return 0, "The routing comment changed while reading review status.\n"
    try:
        write.update_comment(comment_id, new_body)
    except ApiError as err:
        return 1, f"Could not update the routing comment ({rp.clean(str(err), 200)}).\n"
    return 0, f"Mode `{mode}`. Comment: updated.\n"


def run(
    repo: str, number: int, *, read: Any, write: Any, env: dict[str, str], kind: str = "pr", repo_dir: str | None = None,
    mode_cap: str | None = None, reopen: bool | str | None = None, now: str | None = None,
    decision_out: str | None = None,
    show_names: bool = False, core_docs_group: bool = False, refresh: bool = False, subject: str | None = None,
    carryover_from: int | None = None, classifier: Any = None, confirmed_by: str | None = None,
    reopen_note: str | None = None, refresh_requests: bool = False, refresh_verdicts: bool = False,
) -> tuple[int, str]:
    """Route one item. Return (exit code, Markdown summary).

    ``kind`` is "pr" or "design_issue"; ``write`` is the write client for that kind.
    ``refresh`` is a pass started by a later event (a push, an edit, a review): it
    brings the record of an item already routed up to date. It routes a pull request
    that has no routing comment yet, and never routes a design issue for the first
    time. ``subject`` is an area id a maintainer sets as the primary subject
    ("auto" clears it), ``carryover_from`` a design issue a maintainer confirms this
    pull request implements, ``confirmed_by`` the login of that maintainer (the
    person who started the run), ``reopen_note`` what the reviewer of a reopened role
    is to look at again (see ``reopen_note_text``), and ``classifier`` a transport to use instead of the
    Messages API (tests).
    """
    now = now or datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    is_pr = kind == "pr"
    what = "pull request" if is_pr else "design issue"
    head = f"**Reviewer routing** for {what} {number}\n\n"
    if (refresh_requests or refresh_verdicts) and not is_pr:
        return 1, head + "Review standings are only refreshed on pull requests.\n"

    try:
        branch, sha = load_base(read, repo)
        config_file = read_base_file(read, repo, CONFIG_PATH, sha)
        if config_file is None:
            return 0, head + f"Routing is not configured: `{CONFIG_PATH}` is not on `{branch}`. Nothing was requested.\n"
        cfg = parse_config(config_file[0])
        mode = cfg["mode"]
        if mode_cap in MODES and MODES.index(mode_cap) < MODES.index(mode):
            mode = mode_cap
        if mode == "off":
            return 0, head + "Routing is switched off. Nothing was requested.\n"
        roster_file = read_base_file(read, repo, rp.ROSTER_DOC_PATH, sha)
        if roster_file is None:
            return 0, head + (
                f"There is no approved roster yet: `{rp.ROSTER_DOC_PATH}` is not on `{branch}`. Nothing was requested.\n"
            )
        if rp.roster_status_from_text(roster_file[0]) == "synthetic":
            raise rp.RosterError("the roster on the default branch declares itself a synthetic fixture")
        roster = rp.parse_roster_md(
            roster_file[0], "approved",
            {"commit_sha": sha, "blob_sha": roster_file[1], "branch": branch, "path": rp.ROSTER_DOC_PATH},
        )
        if refresh_requests or refresh_verdicts:
            status, summary = refresh_review_comment(
                repo, number, read=read, write=write, roster=roster, mode=mode, verdicts=refresh_verdicts)
            return status, head + summary
        owners_file = read_base_file(read, repo, CODEOWNERS_PATH, sha)
    except (ConfigError, rp.RosterError) as err:
        return 1, head + f"Configuration problem on the default branch: {rp.clean(str(err), 300)}. Nothing was requested.\n"
    except ApiError as err:
        return 0, head + f"Could not read the routing inputs ({rp.clean(str(err), 200)}). Nothing was requested.\n"
    if subject not in (None, "auto") and subject not in roster.area_ids:
        return 1, head + (
            "`subject` must be `auto` or one of the roster's area ids: "
            + ", ".join(code(a) for a in roster.area_ids) + ". Nothing was requested.\n"
        )

    # A maintainer's reopen says what needs another look. Without a note that can be used,
    # the reopen is not carried out: nothing is read or written, so the role keeps its
    # reviewer and its round.
    if reopen not in (None, False, ""):
        given, problem = reopen_note_text(reopen_note, repo)
        if given is None:
            why = problem or "no note was given"
            return 1, head + (
                f"The reopen was not carried out: {why}. A reopen needs `reopen_note`, saying what to look at again: "
                f"plain text of up to {REOPEN_NOTE_CHARS} characters, which may link to a review thread, pull request or "
                "issue in this repository. Nothing was requested, and the routing comment was not changed.\n"
            )

    codeowners = rc.parse_codeowners(owners_file[0]) if owners_file else None
    layers = local_layer_graph(repo_dir) if repo_dir else None
    away = parse_away(env.get("REVIEWER_ROUTER_AWAY"))
    salt, salt_id = env.get("REVIEWER_ROUTER_SALT") or None, "secret"
    if not salt:
        salt, salt_id = cfg["tiebreak_salt"], f"config:{cfg['tiebreak_salt_id'] or 'unnamed'}"
    standing_notes: list[str] = []
    # Whom maintainers approved for which architecture scope is private: it comes from a secret.
    scopes: dict[str, tuple[str, ...]] | None = None
    if env.get(ARCH_SCOPES_ENV):
        try:
            scopes = rp.parse_arch_scopes(json.loads(env[ARCH_SCOPES_ENV]))
        except ValueError:
            scopes = {}
        if not scopes:
            standing_notes.append("the architecture scopes setting could not be read, so architecture triggers go to a maintainer")
    transport = None
    if cfg["classifier"]["enabled"]:
        transport = classifier
        if transport is None and env.get(rk.KEY_ENV):
            transport = rk.AnthropicMessages(env[rk.KEY_ENV], cfg["classifier"]["model"])
        if transport is None:
            standing_notes.append("the classifier is switched on but has no API key, so the subject is read from the paths")

    def snapshot(raw: dict[str, Any] | None = None) -> dict[str, Any]:
        if is_pr:
            return rc.build_pr_snapshot(read, repo, number, codeowners=codeowners, layers=layers, raw=raw)
        return rc.build_issue_snapshot(read, repo, number, raw=raw, library_dirs=roster.library_dirs)

    notes: list[str] = []
    decision: dict[str, Any] = {}
    additions: list[str] = []
    snap: dict[str, Any] = {}
    view: dict[str, Any] = {}
    existing: tuple[int, str] | None = None
    comments_complete = False
    aborted = False
    unsaved = False
    created = False
    orphaned = False
    first_marker = ""
    earlier = parse_record(None)
    issue_notes: dict[str, Any] | None = None
    answer: dict[str, Any] | None = None
    answers: dict[str, dict[str, Any]] = {}  # by request digest: a second attempt does not ask twice
    carry_note: dict[str, Any] | None = None
    subject_override: str | None = None
    ready_by: str | None = None
    roles_reopened = reopened_roles(reopen, core_docs_group)
    # What the reviewer of a reopened role is to look at again.
    note_given, note_problem = reopen_note_text(reopen_note, repo) if roles_reopened else (None, None)
    if note_problem:
        standing_notes.append(f"the reopen note was not used: {note_problem}")
    elif reopen_note and reopen_note.strip() and not roles_reopened:
        standing_notes.append("the reopen note was not used: no role was reopened")
    for attempt in (1, 2):
        notes = list(standing_notes)
        comments, comments_complete = list_comments(read, repo, number)
        found = router_comment(comments)
        existing = found[:2] if found else None
        earlier = parse_record(existing[1] if existing else None)
        if refresh:
            # A later event keeps the record of a routed item up to date. On a design
            # issue it never starts a first routing: that is for the label. A pull
            # request with no routing comment is routed now, so that one opened before
            # the router went live, reopened, or taken out of the backlog is not left
            # out; the usual checks (open, not a draft, not in the backlog) still decide.
            if not existing and not (is_pr and comments_complete):
                if is_pr:
                    return 0, head + (
                        "The comments could not all be read, so whether this pull request was routed is not known. "
                        "Nothing was requested.\n"
                    )
                return 0, head + f"This {what} has not been routed, so there is nothing to refresh. Nothing was requested.\n"
            if earlier["sending"] and earlier["at"] and 0 <= rp._hours_between(earlier["at"], now) < 0.25:
                return 0, head + "A routing run is sending requests for this item, so this refresh did nothing.\n"
        raw: dict[str, Any] = {}
        snap = snapshot(raw)
        view = snap
        maintainers: list[str] = []
        if not is_pr:
            view, issue_notes = issue_view(snap, earlier, found, comments, now)
            # A design issue is routed when a person who may label it marked it ready for review.
            marker = str(snap.get("ready_marked_by") or "")
            if marker and marker == earlier["ready_by"]:
                maintainers = [marker]  # checked when the record was written
            elif marker and _LOGIN.fullmatch(marker) and routable(snap):
                try:
                    level = read.get(f"repos/{repo}/collaborators/{marker}/permission")
                    # Anyone GitHub lets label issues: triage access or above. The check
                    # is for a label applied through an app or a workflow.
                    if isinstance(level, dict) and (
                        level.get("permission") in ("admin", "write") or level.get("role_name") in ("maintain", "triage")
                    ):
                        maintainers = [marker]
                except ApiError:
                    notes.append("who set the `ready for review` label could not be checked")
            ready_by = maintainers[0] if maintainers else None
        # A stacked pull request is routed against its own base branch: the changed
        # files GitHub lists are already the diff against that base. The roster and
        # the configuration always come from the default branch.
        ledger, ledger_gap = build_ledger(read, repo, view, cfg["ledger_window"])
        if ledger_gap:
            notes.append(f"nobody was named because {ledger_gap}")
        first_marker = MARKER if existing and existing[1].startswith(MARKER) else ""
        if not comments_complete and not (existing and existing[1].startswith(MARKER)):
            notes.append("the comments could not be read in full, so this is treated as a rerun and nobody new is added")
        # Carryover: the subject reviewer of the design issue this pull request implements.
        links, carry_note = None, earlier["carryover"]
        if is_pr and routable(snap):
            forced = carryover_from or (carry_note["issue"] if carry_note and carry_note["set"] else None)
            # Who confirmed the link: the maintainer running the router now, or the one on record.
            by = (confirmed_by if carryover_from else (carry_note or {}).get("by")) or None
            if forced or "subject" not in earlier["holders"]:
                links, maintainers, linked_text, carry_note = design_link(read, repo, snap, forced, by)
                if linked_text:
                    view = dict(view, linked_design_sha256=linked_text)
        # The classifier, when it is switched on. An answer on record is used again
        # while the head, base, title, description and diff it was given are unchanged.
        answer = None
        if transport is not None and routable(snap):
            request = rk.build_request(view, raw, roster, model=transport.model,
                                       max_input_chars=cfg["classifier"]["max_input_chars"])
            digest = request["input_sha256"]
            if digest in answers:
                answer = answers[digest]
            elif earlier["classifier"] and earlier["classifier"]["input_sha256"] == digest:
                answer = earlier["classifier"]
            else:
                try:
                    answer = rk.classify(view, raw, roster, transport, request=request)
                except rk.ClassifierError as err:
                    notes.append(f"the classifier gave no answer ({rp.clean(str(err), 80)}), so the subject is read from the paths")
            if answer:
                answers[digest] = answer
        subject_override = None if subject == "auto" else subject or earlier["subject_set"]
        if subject_override not in roster.area_ids:
            subject_override = None  # an area that has since left the roster
        before = item_record(
            view, reopen,
            routed_before=bool(existing and existing[1].startswith(MARKER)) or not comments_complete,
            core_docs_group=core_docs_group,
            unfinished=bool(comments_complete and existing and existing[1].startswith(MARKER_INCOMPLETE)),
            record=earlier)
        if subject not in (None, "auto"):
            # A maintainer who sets the subject wants its reviewers asked: the subject and
            # second reader roles are filled if nobody holds them, as a reopen would.
            empty = [r for r in ("subject", "second_reader") if r not in earlier["holders"]]
            before["reopened_roles"] = [r for r in ROLES if r in before["reopened_roles"] or r in empty] + [
                r for r in before["reopened_roles"] if r not in ROLES]
        decision = rp.route(
            view, roster, availability=availability_from_roster(roster, away, now), ledger=ledger, mode=mode, now=now,
            tiebreak_salt=salt, tiebreak_salt_id=salt_id if salt else None,
            item_record=before,
            accept=cfg["accept"], core_docs_group=core_docs_group, classifier=answer, links=links,
            maintainers=maintainers, arch_scopes=scopes, subject_override=subject_override,
        )
        if note_given:
            decision["reopen_note"] = note_given
        moved = decision.get("status") == rp.BLOCKED and decision.get("reason") == "head-moved"
        additions = []
        if decision.get("status") == rp.ROUTED:
            # New requests, then reviewers of a reopened role who are asked for another look.
            additions = list(decision.get("additions") or [])
            additions += [m for m in decision.get("rerequests") or [] if m not in additions]
        if not moved and decision.get("status") == rp.ROUTED and mode == "live":
            # Read the item again just before writing anything. Any difference from the
            # snapshot the decision used (head, base, state, labels, pending requests,
            # request and removal events, reviews, files; on an issue its text and
            # assignees) discards the decision. So does a change to the router's own
            # comment, which holds the record and, on an issue, the ticks: another run
            # may have written it since this one read it.
            moved = snapshot() != snap
            if not moved and (comments_complete or existing):
                # Also after a partial listing that found the comment: a tick made since
                # must not be overwritten. If the comment cannot be found again in a
                # partial listing, its state is unknown, which counts as a change.
                items, complete = list_comments(read, repo, number)
                now_there = router_comment(items)
                moved = (now_there is None and not complete) or (now_there[:2] if now_there else None) != existing
        if not moved:
            break
        if attempt == 2:
            aborted = True
            additions = []
            notes.append(f"the {what} kept changing while it was being routed, so nobody was requested; run the router again")

    over_limit = len(additions) > cfg["max_new_requests"]
    if over_limit:
        notes.append(f"the rules asked for {len(additions)} requests, above the limit of {cfg['max_new_requests']}, so nobody was requested")
        additions = []

    requested: list[str] = []
    failed: list[str] = []
    live_routed = mode == "live" and decision.get("status") == rp.ROUTED
    extra: dict[str, Any] = {
        "subject_set": subject_override if (decision.get("subjects") or {}).get("source") == "maintainer" else None,
        "classifier": classifier_block(answer, view, roster) if answer else None,
        "carryover": carry_note,
    }
    after: dict[str, Any] | None = None
    if not is_pr and issue_notes is not None:
        after = issue_after(issue_notes, decision, additions if live_routed else [], now)
        after["unassignable"] = sorted(m for m in earlier["unassignable"] if m in after["requests"])
        after["assigned"] = list(after["by_router"])

    def compose(requested: list[str], failed: list[str], mention: bool = False) -> str:
        """The comment for the state of this pass, with the routing record."""
        # A pass counts as finished only if it was not abandoned and no missing input
        # stopped it from naming people. Only a finished pass blocks additions on a rerun.
        unread = {g.get("kind") for g in decision.get("data_gaps") or []} - NON_BLOCKING_GAPS
        # A slot left as a pool (an unbroken tie, for one) named nobody for a reason that a
        # later run can clear, so that pass is not finished either.
        slots = decision.get("slots") or {}
        unnamed = any(
            (s or {}).get("state") == rp.POOL_ONLY
            for s in [slots.get("subject"), slots.get("second_reader"), slots.get("architecture"),
                      *(slots.get("core_docs") or [])]
        )
        # Nor is a pass that could not read the whole comment list (it added nobody only
        # because it could not rule out an earlier routing), or a core docs group run on a
        # pull request not routed before, which leaves the other roles to an ordinary run.
        # A request that failed is made again by the next pass, so this one is not finished.
        # Nor is a pass that requested nobody because the rules asked for more requests than
        # the configured limit: once the limit is corrected, an ordinary run routes.
        complete = (
            decision.get("status") == rp.ROUTED and not aborted and decision.get("strength") == rp.SELECT
            and not unread and not unnamed and comments_complete and not decision.get("left_for_next_run")
            and not failed and not unsaved and not over_limit
        )
        # An incomplete rerun must not erase the record of an earlier finished pass.
        complete = complete or bool(first_marker)
        record_line = None
        pending: dict[str, dict[str, Any]] = {}
        if live_routed and (aborted or unsaved):
            # A pass that requested nobody decided nothing: the earlier record stands as it
            # was, plus any role this pass was asked to reopen, so that the reopen is not lost.
            record_line = record_with_pending(
                earlier, decision, roles_reopened,
                ("pull-request-changed" if is_pr else "issue-changed") if aborted else "record-not-saved", now)
            pending = parse_record(record_line)["pending_reopen"]
        elif live_routed:
            more = dict(extra)
            if after is not None:
                more.update({k: after[k] for k in ("requests", "manual", "done", "removed", "assigned", "unassignable")},
                            ready_by=ready_by)
            record = next_record(decision, earlier, requested=requested, failed=failed, reopened=roles_reopened, now=now,
                                 extra=more)
            record_line, pending = format_record(record), record["pending_reopen"]
        shown = () if aborted or unsaved or mode != "live" else roles_reopened
        if is_pr:
            return public_report(
                decision, roster, mode=mode, planned=additions, requested=requested, failed=failed, notes=notes,
                show_names=show_names, complete=complete, record_line=record_line, reopened=shown, pending=pending,
                carry=carry_note)[0]
        return issue_report(
            decision, roster, mode=mode, planned=additions, requested=requested, notes=notes, after=after,
            show_names=show_names, complete=complete, record_line=record_line, reopened=shown, pending=pending,
            mention=mention)[0]

    def abandoned(body: str | None) -> str:
        """What a pass that was given up leaves behind; the state of the comment.

        It decided nothing, and the item or the router's comment changed while it ran,
        so a comment that is there is not rewritten: it may hold a tick, a reviewer line
        or a record this pass has not read. Only a role this pass was asked to reopen is
        added to the record of the comment as it stands now, so that the reopen is not
        lost. Where there is no comment yet, ``body`` is posted to say what happened
        (unless it is None: a pass that decided nothing to route posts nothing new).
        """
        try:
            there, listed = find_comment(read, repo, number)
            if there:
                merged = add_pending(
                    there[1], decision, roles_reopened, "pull-request-changed" if is_pr else "issue-changed", now,
                ) if roles_reopened else None
                if merged is None:
                    return "left as it was"
                write.update_comment(there[0], merged)
                return "updated"
            if listed and body is not None:
                write.create_comment(body)
                return "posted"
            return "not posted"
        except ApiError:
            return "failed"

    # The item kept changing between the collector's own reads, so the last decision is
    # blocked and nothing was routed. A reopen a maintainer asked for is still kept.
    abandoned_unrouted = mode == "live" and aborted and not live_routed and bool(roles_reopened)

    comment_state = "not posted"
    counts = ""
    if is_pr:
        if live_routed and additions:
            # Save the intended roles before any request goes out. If this pass then stops
            # half way, or its closing comment cannot be written, the next pass finds who
            # was meant to hold each role and makes the requests that are missing. Without
            # a saved record nobody is requested.
            intended = format_record(dict(
                next_record(decision, earlier, requested=[], failed=additions, reopened=roles_reopened, now=now,
                            extra=extra),
                sending=True))
            # The marker of an earlier finished pass is kept, so that a pass cut short here
            # still reads as a rerun: the next one makes the recorded requests and adds nobody.
            opening = "\n".join([
                first_marker or MARKER_INCOMPLETE, "**Reviewer routing**", "",
                "Requests are being sent. This comment is updated when they are done; if it stays like this, "
                "run the router again.", intended]) + "\n"
            try:
                if existing:
                    write.update_comment(existing[0], opening)
                    existing = (existing[0], opening)
                elif comments_complete:
                    orphaned = True  # until the id is known, the post may or may not be there
                    made = write.create_comment(opening)
                    if made is None:
                        made = (find_comment(read, repo, number)[0] or (None, ""))[0]
                    if made is None:
                        raise ApiError("the saved record could not be found again")
                    existing, created, orphaned = (made, opening), True, False
                else:
                    raise ApiError("the comments could not be read in full")
            except ApiError:
                notes.append("the routing record could not be saved, so nobody was requested; run the router again")
                unsaved, additions = True, []
        if mode == "live":
            for login in additions:
                try:
                    write.request_reviewer(roster.show(login))
                    requested.append(login)
                except ApiError:
                    failed.append(login)
            if failed:
                notes.append("some requests failed; the person may not have access to this repository")
        body = compose(requested, failed)
        if abandoned_unrouted:
            comment_state = abandoned(None)
        elif live_routed and aborted:
            comment_state = abandoned(body)
        elif live_routed:
            # Always leave the comment after a live pass. With the finished marker it is the
            # record that this pull request was routed, including when nobody was requested.
            try:
                if existing and not same_comment(existing[1], body):
                    write.update_comment(existing[0], body)
                    comment_state = "posted" if created else "updated"
                elif existing:
                    comment_state = "unchanged"
                elif orphaned:
                    # The opening post failed or gave no id. It may still have been saved (a
                    # timeout after GitHub stored it), and a second comment would shadow it:
                    # complete it if it can be found now, and otherwise post nothing. The
                    # next pass finds whatever is there.
                    found_now = find_comment(read, repo, number)[0]
                    if found_now:
                        write.update_comment(found_now[0], body)
                        comment_state = "posted"
                    else:
                        comment_state = "not completed"
                elif comments_complete:
                    write.create_comment(body)
                    comment_state = "posted"
            except ApiError:
                comment_state = "failed"
        counts = f"Requests sent: {len(requested)}."
    else:
        added: list[str] = []
        dropped: list[str] = []
        if abandoned_unrouted:
            comment_state = abandoned(None)
        elif live_routed and aborted:
            comment_state = abandoned(compose([], [], mention=True))
        elif live_routed:
            # On a design issue the comment is the request: it mentions each reviewer asked
            # and carries the record, so the plan is saved by the same write that asks.
            # Assignments follow, and a later pass makes any that are missing.
            body = compose(additions, [], mention=True)
            try:
                if existing and not same_comment(existing[1], body):
                    write.update_comment(existing[0], body)
                    comment_state = "updated"
                elif existing:
                    comment_state = "unchanged"
                elif comments_complete:
                    made = write.create_comment(body)
                    if made is None:
                        made = (find_comment(read, repo, number)[0] or (None, ""))[0]
                    existing, comment_state = ((made, body) if made else None), "posted"
                elif additions:
                    raise ApiError("the comments could not be read in full")
                requested = list(additions)
            except ApiError:
                comment_state = "failed"
                if additions:
                    notes.append("the Reviewers comment could not be saved, so nobody was asked; run the router again")
                    unsaved, additions = True, []
                    if after is not None and issue_notes is not None:
                        after.update(issue_after(issue_notes, decision, [], now))
            if comment_state != "failed" and after is not None:
                add, drop = assignment_plan(after, decision, snap)
                refused: list[str] = []
                stuck = False
                for login in add:
                    try:
                        (added if write.add_assignee(roster.show(login)) else refused).append(login)
                    except ApiError:
                        stuck = True
                for login in drop:
                    try:
                        write.remove_assignee(roster.show(login))
                        dropped.append(login)
                    except ApiError:
                        stuck = True
                if add or drop:
                    after["assigned"] = sorted((set(after["by_router"]) | set(added)) - set(dropped))
                    after["unassignable"] = sorted(set(after["unassignable"]) | set(refused))
                    if stuck:
                        notes.append("an assignment could not be changed; the next run tries again")
                    final = compose(requested, [], mention=True)
                    if existing and final.strip() != body.strip():
                        # A reviewer may have ticked a box, or a maintainer edited a line,
                        # while the assignments were changed. Read the comment again, and
                        # update it only if it is still what this pass left. If it changed,
                        # the edit stands, and the refresh that the edit queued updates the
                        # comment. If it cannot be read back, it is left too: the next run
                        # finds the assignments from the recorded requests.
                        left = body if comment_state in ("updated", "posted") else existing[1]
                        try:
                            there = find_comment(read, repo, number)[0]
                            if there is None or there[0] != existing[0]:
                                comment_state = "left for the next run (it could not be read back)"
                            elif not same_comment(there[1], left):
                                comment_state = "left for the next run (it changed during this one)"
                            else:
                                write.update_comment(existing[0], final)
                        except ApiError:
                            comment_state = "failed"
        body = compose(requested, [])
        counts = f"Reviewers asked: {len(requested)}. Assignments added: {len(added)}, removed: {len(dropped)}."

    if decision_out:
        with open(decision_out, "w", encoding="utf-8") as fh:
            json.dump(decision, fh, indent=2, sort_keys=True)
    key = decision.get("key") or {}
    summary = (
        head + _RECORD.sub("", body.split("\n", 1)[1]).rstrip("\n") + "\n\n"
        f"Mode `{mode}`. Policy `{key.get('policy_version')}`. Accepted assumptions: "
        f"{', '.join(decision.get('accepted_assumptions') or []) or 'none'}. "
        f"{counts} Comment: {comment_state}.\n"
    )
    return 0, summary


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--repo", required=True)
    item = p.add_mutually_exclusive_group(required=True)
    item.add_argument("--pr", type=int, help="the pull request to route")
    item.add_argument("--issue", type=int, help="the design issue to route")
    p.add_argument("--repo-dir", help="trusted default-branch checkout, read for the layer graph only")
    p.add_argument("--mode-cap", choices=MODES, help="never run in a stronger mode than this")
    p.add_argument("--reopen", nargs="?", const="all", choices=REOPEN_CHOICES + ("none",), default=None,
                   help="reopen one review role (or all) after a substantive change: its reviewer is asked for "
                        "another look, or the role is filled if it is empty. Reopening architecture also confirms "
                        "the triggers reported")
    p.add_argument("--core-docs-group", action="store_true",
                   help="a maintainer confirms the change alters policy or guidance: request the core docs group")
    refresh = p.add_mutually_exclusive_group()
    refresh.add_argument("--refresh", action="store_true", help="refresh an item on a later event")
    refresh.add_argument("--refresh-review-requests", action="store_true",
                         help="update extra reviewers in an existing pull request routing comment")
    refresh.add_argument("--refresh-review-verdicts", action="store_true",
                         help="update review standings in an existing pull request routing comment")
    p.add_argument("--subject", help="a maintainer sets the primary subject: an area id of the roster, or auto to clear it")
    p.add_argument("--carryover-from", type=int,
                   help="a maintainer confirms that the pull request implements this design issue")
    p.add_argument("--reopen-note",
                   help=f"with --reopen: what to look at again, at most {REOPEN_NOTE_CHARS} characters of plain text "
                        "or a link to a pull request or issue of this repository (a review thread, say)")
    p.add_argument("--confirmed-by", help="the maintainer who confirmed --carryover-from (the person who started the run)")
    p.add_argument("--decision-out", help="write the full decision JSON here (contains pools; keep it private)")
    p.add_argument("--show-names", action="store_true",
                   help="print proposed names in a dry run (local use; the workflow never passes this)")
    args = p.parse_args(argv)
    number = args.pr if args.pr is not None else args.issue
    if number < 1 or not _REPO.fullmatch(args.repo):
        p.error("invalid item number or --repo")
    if args.issue is not None and (args.carryover_from is not None or args.core_docs_group):
        p.error("--carryover-from and --core-docs-group are for pull requests")
    if args.carryover_from is not None and args.carryover_from < 1:
        p.error("invalid --carryover-from")
    if args.confirmed_by is not None and not _LOGIN.fullmatch(args.confirmed_by):
        p.error("invalid --confirmed-by")
    kind = "pr" if args.pr is not None else "design_issue"
    status, summary = run(
        args.repo, number, read=GhRead(), write=(GhWrite if kind == "pr" else GhIssueWrite)(args.repo, number),
        env=dict(os.environ), kind=kind,
        repo_dir=args.repo_dir, mode_cap=args.mode_cap, reopen=None if args.reopen in (None, "none") else args.reopen,
        decision_out=args.decision_out,
        show_names=args.show_names, core_docs_group=args.core_docs_group, refresh=args.refresh,
        refresh_requests=args.refresh_review_requests, refresh_verdicts=args.refresh_review_verdicts,
        subject=args.subject or None, carryover_from=args.carryover_from,
        confirmed_by=args.confirmed_by.lower() if args.confirmed_by else None, reopen_note=args.reopen_note,
    )
    sys.stdout.write(summary)
    return status


if __name__ == "__main__":
    sys.exit(main())
