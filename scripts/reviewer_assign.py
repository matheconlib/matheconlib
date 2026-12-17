#!/usr/bin/env python3
"""Route one pull request: decide who should review it, then request them.

This is the only reviewer-routing script with a write path. It is meant to run
from ``.github/workflows/reviewer_router.yaml`` on ``pull_request_target``, so
the code, the configuration, and the roster all come from the default branch
and nothing from the pull request is checked out or executed.

What it reads (GET only, on an allowlist):

* ``.github/reviewer-router.json`` and ``docs/ReviewerExpertise.md`` from the
  default branch at one recorded commit. No roster there means nothing happens.
* the pull request's changed paths, reviews, and request history, through
  ``reviewer_collect``;
* the request history of recent pull requests, for "least recently requested".

What it may write, in ``live`` mode only, on that one pull request:

* review requests for the people ``reviewer_policy.route`` named;
* one comment, updated in place, saying who was asked in which role and what
  needs a maintainer. The comment also carries the routing record: who holds
  each role, the core docs confirmation, and when a role was last reopened.
  Later passes read it back so that roles stay with the people recorded.

The printed summary and the comment contain no reviewer pools, no availability,
and no text from the pull request.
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
ROLES = ("subject", "second_reader")
REOPEN_CHOICES = ROLES + ("all",)
RECORD_SCHEMA = 1
_RECORD = re.compile(r"^<!-- reviewer-router:record (\{[^\n]*\}) -->$", re.M)
_REASON = re.compile(r"[a-z][a-z0-9:_ -]{0,79}")
_TIME = re.compile(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ")
LEDGER_TIMELINE_PAGES = rc.MAX_PAGES["timeline"]
# Read gaps that do not stop a pass from counting as finished: they affect only the
# declaration scan and the co-committer flag, never who is named.
NON_BLOCKING_GAPS = frozenset({"patch", "commits"})

_SEG = r"[A-Za-z0-9_.-]+"
_REPO = re.compile(rf"{_SEG}/{_SEG}")
_LOGIN = re.compile(r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?")
_SHA = re.compile(r"[0-9a-f]{40}")
_EXTRA_READ = re.compile(
    rf"^repos/{_SEG}/{_SEG}(?:"
    rf"|/branches/{_SEG}"
    r"|/contents/(?:\.github/reviewer-router\.json|\.github/CODEOWNERS|docs/ReviewerExpertise\.md)\?ref=[0-9a-f]{40}"
    r"|/issues/[1-9][0-9]*/comments\?per_page=100&page=[1-9][0-9]?"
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


class GhWrite:
    """The only write path: review requests and one comment, on one pull request."""

    def __init__(self, repo: str, number: int, runner: Callable[..., Any] = subprocess.run):
        if not _REPO.fullmatch(repo) or not isinstance(number, int) or isinstance(number, bool) or number < 1:
            raise ApiError("invalid repository or pull request number")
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

    def request_reviewer(self, login: str) -> None:
        if not isinstance(login, str) or not _LOGIN.fullmatch(login):
            raise ApiError("refused: not a user login")
        self._send("POST", f"repos/{self._repo}/pulls/{self._number}/requested_reviewers", {"reviewers": [login]})

    def create_comment(self, body: str) -> int | None:
        """Post the comment and return its id when GitHub's answer gives one."""
        made = self._send("POST", f"repos/{self._repo}/issues/{self._number}/comments", {"body": body})
        made_id = made.get("id") if isinstance(made, dict) else None
        return made_id if isinstance(made_id, int) and not isinstance(made_id, bool) and made_id > 0 else None

    def update_comment(self, comment_id: int, body: str) -> None:
        if not isinstance(comment_id, int) or isinstance(comment_id, bool) or comment_id < 1:
            raise ApiError("refused: not a comment id")
        self._send("PATCH", f"repos/{self._repo}/issues/comments/{comment_id}", {"body": body})


# --------------------------------------------------------------------------
# Inputs from the default branch


def parse_config(text: str) -> dict[str, Any]:
    try:
        cfg = json.loads(text)
    except json.JSONDecodeError as err:
        raise ConfigError(f"{CONFIG_PATH} is not valid JSON") from err
    if not isinstance(cfg, dict) or cfg.get("schema") != CONFIG_SCHEMA:
        raise ConfigError(f"{CONFIG_PATH} must be an object with schema {CONFIG_SCHEMA!r}")
    known = {"schema", "mode", "accept", "ledger_window", "max_new_requests", "tiebreak_salt", "tiebreak_salt_id"}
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
    return {
        "mode": cfg["mode"],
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


def build_ledger(api: Any, repo: str, snap: dict[str, Any], window: int) -> tuple[dict[str, Any] | None, str | None]:
    """Request history of the most recent pull requests. (None, why) when unreadable."""
    try:
        recent = api.get(f"repos/{repo}/pulls?state=all&sort=created&direction=desc&per_page=100")
    except ApiError:
        return None, "the recent pull request list was unreadable"
    if not isinstance(recent, list):
        return None, "the recent pull request list was unreadable"
    numbers = [
        p["number"]
        for p in recent
        if isinstance(p, dict) and isinstance(p.get("number"), int) and p["number"] != snap["number"]
    ][:window]
    items = [{"repo": repo, "kind": "pr", "number": snap["number"], "request_events": snap.get("request_events") or [],
              "reviews": snap.get("reviews") or [], "automation": snap.get("automation") or []}]
    for n in numbers:
        timeline, gap = rr.get_paged(api, f"repos/{repo}/issues/{n}/timeline", LEDGER_TIMELINE_PAGES)
        if gap:  # unreadable or cut off at the page cap: later requests could be missing
            return None, f"the request history of pull request {n} could not be read in full"
        items.append({"repo": repo, "kind": "pr", "number": n, "request_events": request_events(timeline),
                      "reviews": review_events(timeline)})
    ledger = rc.public_ledger(items)
    ledger.update(window=len(numbers))
    return ledger, None


def availability_from_roster(roster: rp.Roster, away: set[str], now: str) -> dict[str, Any]:
    """Everyone on the approved roster is available unless a maintainer marked them away."""
    return {
        "source": "roster-default",
        "as_of": now,
        "valid_for_hours": 1,
        "reviewers": {m: {"available": m not in away} for m in roster.members},
    }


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
                           "round_heads": {}, "pending_reopen": {}, "line": None}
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
            if isinstance(head, str) and _SHA.fullmatch(head):
                out["round_heads"][role] = head
    core = raw["core_docs"] if isinstance(raw.get("core_docs"), list) else []
    out["core_docs"] = sorted({login(x) for x in core[:100] if login(x)})
    for role in ROLES:
        entry = mapping("pending_reopen").get(role)
        if isinstance(entry, dict) and isinstance(entry.get("head"), str) and _SHA.fullmatch(entry["head"]):
            reason, at = entry.get("reason"), entry.get("at")
            out["pending_reopen"][role] = {
                "head": entry["head"], "empty": entry.get("empty") is True,
                "reason": reason if isinstance(reason, str) and _REASON.fullmatch(reason) else "not-sent",
                # When the reopen was asked for. Without it nothing on the pull request
                # can be shown to be later, so the reopen is simply retried.
                "at": at if isinstance(at, str) and _TIME.fullmatch(at) else None,
            }
    confirmed_at = raw.get("core_docs_confirmed_head")
    if isinstance(confirmed_at, str) and _SHA.fullmatch(confirmed_at):
        out["core_docs_confirmed_head"] = confirmed_at
    return out


def format_record(record: dict[str, Any]) -> str:
    # A branch name may contain "-->", which would end the hidden line early and
    # show the rest as comment text. Escaped, it reads back as the same JSON.
    text = json.dumps(record, sort_keys=True, separators=(",", ":"))
    text = text.replace("<", "\\u003c").replace(">", "\\u003e")
    return "<!-- reviewer-router:record " + text + " -->"


def next_record(
    decision: dict[str, Any], earlier: dict[str, Any], *, requested: list[str], failed: list[str], reopened: list[str],
    now: str,
) -> dict[str, Any]:
    """The routing record after this pass: selections, verdicts, and reopened roles. No diff text."""
    slots, key = decision["slots"], decision["key"]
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
            status[role] = "awaiting" if again else slot.get("verdict") or "awaiting"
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
            undone = [
                x for x in asked_now
                if x["reopen"] == "withheld" or (x["reopen"] == "rerequest" and x["login"] not in requested)
            ]
            if not undone:
                # A retry keeps the time the reopen was recorded: a review that answers
                # a request sent since then belongs to this round.
                rounds[role] = now if fresh else before["at"] or now
                round_heads[role] = key.get("head_sha") if fresh else before["head"]
            else:
                if any(x["login"] in failed for x in undone):
                    why = "request-failed"
                elif any(x["reopen"] == "withheld" for x in undone):
                    why = str((decision.get("strength_capped_by") or ["not-sent"])[0])
                else:
                    why = "not-sent"
                waiting[role] = {
                    "head": key.get("head_sha") if fresh else before["head"],
                    "reason": why if _REASON.fullmatch(why) else "not-sent", "empty": False,
                    "at": now if fresh else before["at"],
                }
        elif how == "outstanding" or (how in ("rerequest", "fill") and login in requested):
            rounds[role] = now
            round_heads[role] = key.get("head_sha")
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
                "head": key.get("head_sha") if fresh else before["head"],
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
    return {
        "schema": RECORD_SCHEMA, "pr": key.get("number"), "head": key.get("head_sha"),
        "base": {"ref": key.get("base_ref"), "sha": key.get("base_sha")},
        "roster_commit": key.get("roster_commit_sha"), "policy": key.get("policy_version"),
        "subject": subjects.get("primary"), "material": sorted(subjects.get("material") or []),
        "roles": roles, "status": status, "core_docs": core, "core_docs_confirmed_head": confirmed_head,
        "rounds": rounds, "round_heads": round_heads, "pending_reopen": waiting, "failed": sorted(failed), "at": now,
    }


def record_with_pending(
    earlier: dict[str, Any], decision: dict[str, Any], reopened: list[str], reason: str, now: str,
) -> str | None:
    """The earlier record, plus the roles a pass that decided nothing was asked to reopen."""
    roles = [r for r in ROLES if r in reopened or "all" in reopened]
    head = (decision.get("key") or {}).get("head_sha")
    if not roles or not isinstance(head, str) or not _SHA.fullmatch(head):
        return earlier["line"]
    try:
        raw = json.loads(_RECORD.search(earlier["line"]).group(1)) if earlier["line"] else {"schema": RECORD_SCHEMA}
    except (ValueError, AttributeError):
        raw = {"schema": RECORD_SCHEMA}
    waiting = {r: dict(v) for r, v in earlier["pending_reopen"].items()}
    slots = decision.get("slots") or {}
    for role in roles:
        waiting[role] = {"head": head, "reason": reason, "at": now,
                         "empty": (slots.get(role) or {}).get("state") != rp.HELD}
    raw["pending_reopen"] = waiting
    return format_record(raw)


def item_record(
    snap: dict[str, Any], reopen: bool | str | None, routed_before: bool = False, core_docs_group: bool = False,
    unfinished: bool = False, record: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Earlier routing of this pull request.

    Two traces count: review requests made by the router's account, and the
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


def parse_away(text: str | None) -> set[str]:
    return {t.lower() for t in re.split(r"[\s,;]+", text or "") if _LOGIN.fullmatch(t)}


# --------------------------------------------------------------------------
# Public report: no pools, no availability, no pull request text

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
}


_PENDING = {
    "request-failed": "the request failed",
    "not-sent": "the request was not sent",
    "no-reviewer-named": "no reviewer could be named",
    "pull-request-changed": "the pull request kept changing",
    "record-not-saved": "the routing record could not be saved",
}


def code(text: Any) -> str:
    """Backticked text from a fixed safe alphabet, so nothing renders or notifies."""
    return "`" + _SAFE.sub("?", str(text))[:120] + "`"


def plain(reason: Any) -> str:
    return _PLAIN.get(str(reason), _SAFE.sub("?", str(reason))[:80])


def public_report(
    decision: dict[str, Any], roster: rp.Roster, *, mode: str, planned: list[str], requested: list[str],
    failed: list[str], notes: list[str], show_names: bool = False, complete: bool = True,
    record_line: str | None = None, reopened: tuple[str, ...] | list[str] = (),
    pending: dict[str, dict[str, Any]] | None = None,
) -> tuple[str, bool]:
    """Return (Markdown body, whether a maintainer needs to look)."""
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
            return f"requested {who(login)}"
        if login in failed:
            return f"could not request {who(login)}"
        if not live and login in planned:
            # A dry run's output is public on a public repository; #569 keeps proposals to maintainers.
            return f"would request {who(login)}" if show_names else "would request a reviewer (name withheld)"
        if login in left:
            return "no request sent (this run was for other roles only; run the router again to fill this)"
        return "no request sent" + (f" (already routed once; run the router with {how} to fill this)" if rerun else "")

    def standing(s: dict[str, Any]) -> str:
        """Where a reviewer already on the pull request stands in the current round."""
        verdict, state = s.get("verdict"), s.get("holder_state")
        if verdict:
            text = f"{who(s['login'])} " + ("approved" if verdict == "approved" else "requested changes")
            return text + (" (on an earlier commit)" if state == "stale" else "")
        if state == "partial":
            return f"awaiting {who(s['login'])} (commented so far, no verdict yet)"
        return f"awaiting {who(s['login'])}"

    if decision.get("status") != rp.ROUTED:
        lines.append(f"Not routed: {plain(decision.get('reason'))}.")
        lines += [f"- Note: {n}" for n in notes]
        return "\n".join(lines) + "\n", attention[0]

    _GONE = {
        "request-removed": "the request to the reviewer recorded for this role was removed",
        "not-on-roster": "the reviewer recorded for this role is no longer on the roster",
        "is-author-or-automation": "the reviewer recorded for this role can no longer review this PR",
        # Availability is private (it comes from a secret): give no reason for these.
        "unavailable": "the reviewer recorded for this role no longer holds it",
        "topic-limited": "the reviewer recorded for this role no longer holds it",
    }

    def on_pr(s: dict[str, Any]) -> str:
        """A reviewer already on the pull request: where they stand, and what a reopen did."""
        login = s["login"]
        if s.get("rerequest") and login in failed:
            attention[0] = True
            return f"could not ask {who(login)} for another look, the next run asks again; {standing(s)}"
        if s.get("reopen") == "withheld" or (s.get("rerequest") and live and login not in requested):
            attention[0] = True
            return f"{standing(s)}; another look was not requested, the next run asks"
        if s.get("reopen") == "not-requestable":
            attention[0] = True
            return f"{standing(s)}; the router does not request this reviewer, a maintainer can ask for another look"
        if s.get("rerequest") and login in requested:
            return f"asked {who(login)} for another look"
        if s.get("rerequest") and not live and login in planned:
            return f"would ask {who(login)} for another look"
        return standing(s)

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
    lines.append(slot(f"Subject review{area}", slots["subject"], "subject"))
    fan = slots["core_docs"]
    if (slots.get("core_docs_group") or {}).get("state") == rp.TRIAGE:
        attention[0] = True
        held = [standing(x) for x in fan if x["state"] == rp.HELD]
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
    line = slot("Second reader", second, "second_reader")
    if second.get("tier") == "full-roster-fallback" and second.get("state") == rp.SELECT:
        line += " (fewer than two eligible reviewers outside this PR's areas, so chosen from the full roster)"
    lines.append(line)
    arch = slots["architecture"]
    if arch.get("state") == rp.TRIAGE:
        attention[0] = True
        for t in arch["triggers"][:4]:
            extra = f" ({_SAFE.sub('?', str(t['detail']))[:60]})" if t.get("detail") else ""
            lines.append(f"- Architecture: a maintainer decides whether to ask for a review. Trigger: {code(t['trigger'])} at {code(t['path'])}{extra}")
        if arch.get("trigger_count", 0) > 4:
            lines.append(f"- Architecture: {arch['trigger_count'] - 4} more trigger(s)")
    if "topic-limited-reviewer-not-requested" in (decision.get("flags") or []):
        attention[0] = True
        lines.append(
            "- Note: a listed reviewer with a topic limit was not requested. A maintainer can ask them if this "
            "change is within their topics."
        )
    key = decision["key"]
    names = {"subject": "subject review", "second_reader": "second reader", "all": "subject review and second reader"}
    for role in reopened:
        if role in names:
            lines.append(f"- Reopened: {names[role]}, at head `{str(key.get('head_sha'))[:7]}`.")
    for role, entry in sorted((pending or {}).items()):
        attention[0] = True
        lines.append(
            f"- Reopen not carried out yet: {names[role]}, reopened at head `{entry['head'][:7]}` "
            f"({plain(_PENDING.get(entry['reason'], entry['reason']))}). The next run retries it."
        )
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


def find_comment(api: Any, repo: str, number: int) -> tuple[tuple[int, str] | None, bool]:
    """(the router's existing comment, whether the listing was complete)."""
    items, gap = rr.get_paged(api, f"repos/{repo}/issues/{number}/comments", 5)
    for c in items:
        if isinstance(c, dict) and rc._login(c.get("user")) == BOT and str(c.get("body") or "").startswith(_MARKER_PREFIX):
            if isinstance(c.get("id"), int):
                return (c["id"], str(c.get("body") or "")), gap is None
    return None, gap is None


# --------------------------------------------------------------------------
# One run


def run(
    repo: str, number: int, *, read: Any, write: Any, env: dict[str, str], repo_dir: str | None = None,
    mode_cap: str | None = None, reopen: bool | str | None = None, now: str | None = None,
    decision_out: str | None = None,
    show_names: bool = False, core_docs_group: bool = False,
) -> tuple[int, str]:
    """Return (exit code, Markdown summary)."""
    now = now or datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    head = f"**Reviewer routing** for pull request {number}\n\n"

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
        owners_file = read_base_file(read, repo, CODEOWNERS_PATH, sha)
    except (ConfigError, rp.RosterError) as err:
        return 1, head + f"Configuration problem on the default branch: {rp.clean(str(err), 300)}. Nothing was requested.\n"
    except ApiError as err:
        return 0, head + f"Could not read the routing inputs ({rp.clean(str(err), 200)}). Nothing was requested.\n"

    codeowners = rc.parse_codeowners(owners_file[0]) if owners_file else None
    layers = local_layer_graph(repo_dir) if repo_dir else None
    away = parse_away(env.get("REVIEWER_ROUTER_AWAY"))
    salt, salt_id = env.get("REVIEWER_ROUTER_SALT") or None, "secret"
    if not salt:
        salt, salt_id = cfg["tiebreak_salt"], f"config:{cfg['tiebreak_salt_id'] or 'unnamed'}"

    notes: list[str] = []
    decision: dict[str, Any] = {}
    additions: list[str] = []
    existing: tuple[int, str] | None = None
    comments_complete = False
    aborted = False
    unsaved = False
    created = False
    orphaned = False
    first_marker = ""
    earlier = parse_record(None)
    roles_reopened = reopened_roles(reopen, core_docs_group)
    for attempt in (1, 2):
        notes = []
        snap = rc.build_pr_snapshot(read, repo, number, codeowners=codeowners, layers=layers)
        # A stacked pull request is routed against its own base branch: the changed
        # files GitHub lists are already the diff against that base. The roster and
        # the configuration always come from the default branch.
        ledger, ledger_gap = build_ledger(read, repo, snap, cfg["ledger_window"])
        if ledger_gap:
            notes.append(f"nobody was named because {ledger_gap}")
        existing, comments_complete = find_comment(read, repo, number)
        earlier = parse_record(existing[1] if existing else None)
        first_marker = MARKER if existing and existing[1].startswith(MARKER) else ""
        if not comments_complete and not (existing and existing[1].startswith(MARKER)):
            notes.append("the comments could not be read in full, so this is treated as a rerun and nobody new is added")
        decision = rp.route(
            snap, roster, availability=availability_from_roster(roster, away, now), ledger=ledger, mode=mode, now=now,
            tiebreak_salt=salt, tiebreak_salt_id=salt_id if salt else None,
            item_record=item_record(
                snap, reopen,
                routed_before=bool(existing and existing[1].startswith(MARKER)) or not comments_complete,
                core_docs_group=core_docs_group,
                unfinished=bool(comments_complete and existing and existing[1].startswith(MARKER_INCOMPLETE)),
                record=earlier),
            accept=cfg["accept"], core_docs_group=core_docs_group,
        )
        moved = decision.get("status") == rp.BLOCKED and decision.get("reason") == "head-moved"
        additions = []
        if decision.get("status") == rp.ROUTED:
            # New requests, then reviewers of a reopened role who are asked for another look.
            additions = list(decision.get("additions") or [])
            additions += [m for m in decision.get("rerequests") or [] if m not in additions]
        if not moved and decision.get("status") == rp.ROUTED and mode == "live":
            # Read the pull request again just before writing anything, the comment
            # included. Any difference from the snapshot the decision used (head, base,
            # state, pending requests, request and removal events, reviews, files)
            # discards the decision.
            moved = rc.build_pr_snapshot(read, repo, number, codeowners=codeowners, layers=layers) != snap
        if not moved:
            break
        if attempt == 2:
            aborted = True
            additions = []
            notes.append("the pull request kept changing while it was being routed, so nobody was requested; run the router again")

    over_limit = len(additions) > cfg["max_new_requests"]
    if over_limit:
        notes.append(f"the rules asked for {len(additions)} requests, above the limit of {cfg['max_new_requests']}, so nobody was requested")
        additions = []

    requested: list[str] = []
    failed: list[str] = []
    live_routed = mode == "live" and decision.get("status") == rp.ROUTED
    if live_routed and additions:
        # Save the intended roles before any request goes out. If this pass then stops
        # half way, or its closing comment cannot be written, the next pass finds who
        # was meant to hold each role and makes the requests that are missing. Without
        # a saved record nobody is requested.
        intended = format_record(dict(
            next_record(decision, earlier, requested=[], failed=additions, reopened=roles_reopened, now=now),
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

    # A pass counts as finished only if it was not abandoned and no missing input
    # stopped it from naming people. Only a finished pass blocks additions on a rerun.
    unread = {g.get("kind") for g in decision.get("data_gaps") or []} - NON_BLOCKING_GAPS
    # A slot left as a pool (an unbroken tie, for one) named nobody for a reason that a
    # later run can clear, so that pass is not finished either.
    slots = decision.get("slots") or {}
    unnamed = any(
        (s or {}).get("state") == rp.POOL_ONLY
        for s in [slots.get("subject"), slots.get("second_reader"), *(slots.get("core_docs") or [])]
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
            earlier, decision, roles_reopened, "pull-request-changed" if aborted else "record-not-saved", now)
        pending = parse_record(record_line)["pending_reopen"]
    elif live_routed:
        record = next_record(decision, earlier, requested=requested, failed=failed, reopened=roles_reopened, now=now)
        record_line, pending = format_record(record), record["pending_reopen"]
    body, _attention = public_report(
        decision, roster, mode=mode, planned=additions, requested=requested, failed=failed, notes=notes,
        show_names=show_names, complete=complete, record_line=record_line,
        reopened=() if aborted or unsaved or mode != "live" else roles_reopened, pending=pending)
    comment_state = "not posted"
    if mode == "live" and decision.get("status") == rp.ROUTED:
        # Always leave the comment after a live pass. With the finished marker it is the
        # record that this pull request was routed, including when nobody was requested.
        try:
            if existing and existing[1].strip() != body.strip():
                write.update_comment(existing[0], body)
                comment_state = "posted" if created else "updated"
            elif existing:
                comment_state = "unchanged"
            elif orphaned:
                # The opening post failed or gave no id. It may still have been saved (a
                # timeout after GitHub stored it), and a second comment would shadow it:
                # complete it if it can be found now, and otherwise post nothing. The
                # next pass finds whatever is there.
                found = find_comment(read, repo, number)[0]
                if found:
                    write.update_comment(found[0], body)
                    comment_state = "posted"
                else:
                    comment_state = "not completed"
            elif comments_complete:
                write.create_comment(body)
                comment_state = "posted"
        except ApiError:
            comment_state = "failed"

    if decision_out:
        with open(decision_out, "w", encoding="utf-8") as fh:
            json.dump(decision, fh, indent=2, sort_keys=True)
    key = decision.get("key") or {}
    summary = (
        head + _RECORD.sub("", body.split("\n", 1)[1]).rstrip("\n") + "\n\n"
        f"Mode `{mode}`. Policy `{key.get('policy_version')}`. Accepted assumptions: "
        f"{', '.join(decision.get('accepted_assumptions') or []) or 'none'}. "
        f"Requests sent: {len(requested)}. Comment: {comment_state}.\n"
    )
    return 0, summary


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--repo", required=True)
    p.add_argument("--pr", type=int, required=True)
    p.add_argument("--repo-dir", help="trusted default-branch checkout, read for the layer graph only")
    p.add_argument("--mode-cap", choices=MODES, help="never run in a stronger mode than this")
    p.add_argument("--reopen", nargs="?", const="all", choices=REOPEN_CHOICES + ("none",), default=None,
                   help="reopen one review role (or all) after a substantive change: its reviewer is asked for "
                        "another look, or the role is filled if it is empty")
    p.add_argument("--core-docs-group", action="store_true",
                   help="a maintainer confirms the change alters policy or guidance: request the core docs group")
    p.add_argument("--decision-out", help="write the full decision JSON here (contains pools; keep it private)")
    p.add_argument("--show-names", action="store_true",
                   help="print proposed names in a dry run (local use; the workflow never passes this)")
    args = p.parse_args(argv)
    if args.pr < 1 or not _REPO.fullmatch(args.repo):
        p.error("invalid --pr or --repo")
    status, summary = run(
        args.repo, args.pr, read=GhRead(), write=GhWrite(args.repo, args.pr), env=dict(os.environ),
        repo_dir=args.repo_dir, mode_cap=args.mode_cap, reopen=None if args.reopen == "none" else args.reopen,
        decision_out=args.decision_out,
        show_names=args.show_names, core_docs_group=args.core_docs_group,
    )
    sys.stdout.write(summary)
    return status


if __name__ == "__main__":
    sys.exit(main())
