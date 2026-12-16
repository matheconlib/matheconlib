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
  needs a maintainer.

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
        return None

    def request_reviewer(self, login: str) -> None:
        if not isinstance(login, str) or not _LOGIN.fullmatch(login):
            raise ApiError("refused: not a user login")
        self._send("POST", f"repos/{self._repo}/pulls/{self._number}/requested_reviewers", {"reviewers": [login]})

    def create_comment(self, body: str) -> None:
        self._send("POST", f"repos/{self._repo}/issues/{self._number}/comments", {"body": body})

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


def item_record(
    snap: dict[str, Any], reopen: bool, routed_before: bool = False, core_docs_group: bool = False,
    unfinished: bool = False,
) -> dict[str, Any]:
    """Earlier routing of this pull request.

    Two traces count: review requests made by the router's account, and the
    router's own comment, which a live pass leaves even when it requests nobody.
    ``unfinished`` says that comment marks the earlier pass as incomplete: the
    requests it made stay, but they do not close the pull request to this pass.
    """
    asked = sorted(
        {e["reviewer"] for e in snap.get("request_events") or [] if e.get("event") == "review_requested" and e.get("actor") == BOT}
    )
    # Confirming a policy change reopens the core docs group and nothing else.
    reopened = ["all"] if reopen else ["core_docs"] if core_docs_group else []
    return {"routed_once": (bool(asked) and not unfinished) or routed_before, "ever_proposed": asked,
            "reopened_roles": reopened}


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


def code(text: Any) -> str:
    """Backticked text from a fixed safe alphabet, so nothing renders or notifies."""
    return "`" + _SAFE.sub("?", str(text))[:120] + "`"


def plain(reason: Any) -> str:
    return _PLAIN.get(str(reason), _SAFE.sub("?", str(reason))[:80])


def public_report(
    decision: dict[str, Any], roster: rp.Roster, *, mode: str, planned: list[str], requested: list[str],
    failed: list[str], notes: list[str], show_names: bool = False, complete: bool = True,
) -> tuple[str, bool]:
    """Return (Markdown body, whether a maintainer needs to look)."""
    live = mode == "live"
    attention = [bool(failed or notes)]
    rerun = bool(decision.get("would_add_after_reopen"))
    left = set(decision.get("left_for_next_run") or [])
    lines = [MARKER if complete else MARKER_INCOMPLETE, "**Reviewer routing**" + ("" if live else " (dry run: nothing was requested)"), ""]

    def who(login: str) -> str:
        return code(roster.show(login))

    def asked(login: str) -> str:
        if login in requested:
            return f"requested {who(login)}"
        if login in failed:
            return f"could not request {who(login)}"
        if not live and login in planned:
            # A dry run's output is public on a public repository; #569 keeps proposals to maintainers.
            return f"would request {who(login)}" if show_names else "would request a reviewer (name withheld)"
        if login in left:
            return "no request sent (this run was for the core docs group only; run the router again to fill this)"
        return "no request sent" + (" (already routed once; run the router with reopen to fill this)" if rerun else "")

    if decision.get("status") != rp.ROUTED:
        lines.append(f"Not routed: {plain(decision.get('reason'))}.")
        lines += [f"- Note: {n}" for n in notes]
        return "\n".join(lines) + "\n", attention[0]

    def slot(label: str, s: dict[str, Any]) -> str:
        st = s.get("state")
        if st == rp.HELD:
            return f"- {label}: {who(s['login'])} is already on this PR"
        if st == rp.SELECT:
            if s["login"] in failed:
                attention[0] = True
            return f"- {label}: {asked(s['login'])}"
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
            why = ", ".join(plain(r) for r in (s.get("withheld") or [s.get("reason")]) if r)
            return f"- {label}: needs a maintainer ({why or 'no reviewer could be named'})"
        return f"- {label}: needs a maintainer ({plain(s.get('reason'))})"

    subjects, slots = decision["subjects"], decision["slots"]
    primary = subjects.get("primary")
    area = f" ({_SAFE.sub('?', roster.area(primary).title)})" if primary else ""
    lines.append(slot(f"Subject review{area}", slots["subject"]))
    fan = slots["core_docs"]
    if (slots.get("core_docs_group") or {}).get("state") == rp.TRIAGE:
        attention[0] = True
        on_it = "".join(f" {who(x['login'])} is already on this PR." for x in fan if x["state"] == rp.HELD)
        lines.append(
            "- Core docs: this PR changes a core process document. The core docs group is asked only when a change "
            "alters policy, key guidance, how people work, or what a template asks for. A maintainer decides; to "
            "request the group, run the router with `core_docs_group`." + on_it
        )
    elif fan:
        parts = []
        for f in fan:
            if f["state"] == rp.HELD:
                parts.append(f"{who(f['login'])} is already on this PR")
            elif f["state"] == rp.SELECT:
                parts.append(asked(f["login"]))
        if any(f["state"] == rp.POOL_ONLY for f in fan):
            attention[0] = True
            parts.append("needs a maintainer (no reviewer could be named)")
        lines.append("- Core docs: " + ("; ".join(parts) or "nobody to request"))
    second = slots["second_reader"]
    line = slot("Second reader", second)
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
    for n in notes:
        lines.append(f"- Note: {n}")
    key = decision["key"]
    lines += [
        "",
        f"<sub>Rules: `docs/ReviewerRouting.md`. Roster: `{rp.ROSTER_DOC_PATH}` at `{str(key.get('roster_commit_sha'))[:7]}`. "
        f"Head `{str(key.get('head_sha'))[:7]}`. A review request is not an approval requirement; maintainers decide when to merge.</sub>",
    ]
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
    mode_cap: str | None = None, reopen: bool = False, now: str | None = None, decision_out: str | None = None,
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
    for attempt in (1, 2):
        notes = []
        snap = rc.build_pr_snapshot(read, repo, number, codeowners=codeowners, layers=layers)
        if snap.get("state") == "open" and snap.get("base_ref") != branch:
            return 0, head + f"Not routed: the base branch is not `{branch}`. Nothing was requested.\n"
        ledger, ledger_gap = build_ledger(read, repo, snap, cfg["ledger_window"])
        if ledger_gap:
            notes.append(f"nobody was named because {ledger_gap}")
        existing, comments_complete = find_comment(read, repo, number)
        if not comments_complete and not (existing and existing[1].startswith(MARKER)):
            notes.append("the comments could not be read in full, so this is treated as a rerun and nobody new is added")
        decision = rp.route(
            snap, roster, availability=availability_from_roster(roster, away, now), ledger=ledger, mode=mode, now=now,
            tiebreak_salt=salt, tiebreak_salt_id=salt_id if salt else None,
            item_record=item_record(
                snap, reopen,
                routed_before=bool(existing and existing[1].startswith(MARKER)) or not comments_complete,
                core_docs_group=core_docs_group,
                unfinished=bool(comments_complete and existing and existing[1].startswith(MARKER_INCOMPLETE))),
            accept=cfg["accept"], core_docs_group=core_docs_group,
        )
        moved = decision.get("status") == rp.BLOCKED and decision.get("reason") == "head-moved"
        additions = list(decision.get("additions") or []) if decision.get("status") == rp.ROUTED else []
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

    if len(additions) > cfg["max_new_requests"]:
        notes.append(f"the rules asked for {len(additions)} requests, above the limit of {cfg['max_new_requests']}, so nobody was requested")
        additions = []

    requested: list[str] = []
    failed: list[str] = []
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
    complete = (
        decision.get("status") == rp.ROUTED and not aborted and decision.get("strength") == rp.SELECT
        and not unread and not unnamed and comments_complete and not decision.get("left_for_next_run")
    )
    # An incomplete rerun must not erase the record of an earlier finished pass.
    complete = complete or bool(existing and existing[1].startswith(MARKER))
    body, _attention = public_report(
        decision, roster, mode=mode, planned=additions, requested=requested, failed=failed, notes=notes,
        show_names=show_names, complete=complete)
    comment_state = "not posted"
    if mode == "live" and decision.get("status") == rp.ROUTED:
        # Always leave the comment after a live pass. With the finished marker it is the
        # record that this pull request was routed, including when nobody was requested.
        try:
            if existing and existing[1].strip() != body.strip():
                write.update_comment(existing[0], body)
                comment_state = "updated"
            elif existing:
                comment_state = "unchanged"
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
        head + body.split("\n", 1)[1] + "\n"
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
    p.add_argument("--reopen", action="store_true", help="let a rerun fill slots that are still empty")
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
        repo_dir=args.repo_dir, mode_cap=args.mode_cap, reopen=args.reopen, decision_out=args.decision_out,
        show_names=args.show_names, core_docs_group=args.core_docs_group,
    )
    sys.stdout.write(summary)
    return status


if __name__ == "__main__":
    sys.exit(main())
