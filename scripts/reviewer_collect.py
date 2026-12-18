#!/usr/bin/env python3
"""GET-only snapshot collector for the reviewer routing pilot.

Builds the frozen item snapshot that ``reviewer_policy.route`` consumes. It
reuses the read-only pilot's transport pattern (``gh api --method GET`` on an
allowlist, refused before ``gh`` runs) and its sanitising and declaration
helpers. It has no write path, never checks out or runs PR code, and uses no
language model.

A snapshot holds paths, counts, logins, SHAs, review states, request events,
and declaration names. It holds no patch text and no title or body text, only
a digest of them. A caller that classifies the item can ask for that text on
the side (``raw``); it is never part of the snapshot.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from typing import Any, Callable, Iterable

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # siblings, also under python -I
import reviewer_policy as rp  # noqa: E402
import reviewer_router as rr  # noqa: E402

ApiError = rr.ApiError

_SEG = r"[A-Za-z0-9_.-]+"
_ALLOWED_PATH = re.compile(
    rf"^repos/{_SEG}/{_SEG}/(?:pulls(?:/[1-9][0-9]*(?:/files|/reviews|/commits)?)?"
    r"|issues(?:/[1-9][0-9]*(?:/timeline)?)?)"
    r"(?:\?[A-Za-z0-9_.~%=&-]*)?$"
)
MAX_PAGES = {"files": 30, "reviews": 10, "commits": 5, "timeline": 10}
MAX_ARCH = 40


def check_path(path: str) -> str:
    if not isinstance(path, str) or not _ALLOWED_PATH.match(path):
        raise ApiError(f"refused non-allowlisted API path: {path!r}")
    return path


class GhGet:
    """``gh api --method GET`` for allowlisted read paths; nothing else."""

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
            # A read that timed out or could not start is a failed read like any other.
            raise ApiError(f"GET {path} failed: {type(err).__name__}") from None
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout or "").strip().splitlines()
            raise ApiError(f"GET {path} failed: {detail[0][:300] if detail else 'no output'}")
        try:
            return json.loads(proc.stdout)
        except json.JSONDecodeError as err:
            raise ApiError(f"GET {path} returned non-JSON output") from err


class Replay:
    def __init__(self, responses: dict[str, Any]):
        self._responses = responses

    def get(self, path: str) -> Any:
        check_path(path)
        if path not in self._responses:
            raise ApiError(f"GET {path}: not in replay data")
        value = self._responses[path]
        if isinstance(value, dict) and "__error__" in value:
            raise ApiError(f"GET {path} failed: {value['__error__']}")
        if isinstance(value, dict) and "__sequence__" in value:
            seq = value["__sequence__"]
            return seq.pop(0) if len(seq) > 1 else seq[0]
        return value


class Recording:
    def __init__(self, inner: Any):
        self._inner = inner
        self.responses: dict[str, Any] = {}

    def get(self, path: str) -> Any:
        try:
            value = self._inner.get(path)
        except ApiError as err:
            self.responses[path] = {"__error__": str(err)}
            raise
        if path in self.responses and self.responses[path] != value:
            prior = self.responses[path]
            seq = prior["__sequence__"] if isinstance(prior, dict) and "__sequence__" in prior else [prior]
            self.responses[path] = {"__sequence__": seq + [value]}
        else:
            self.responses[path] = value
        return value


def _gap(kind: str, detail: Any) -> dict[str, str]:
    return {"kind": kind, "detail": rr.clean(detail, 200)}


def _login(user: Any) -> str | None:
    login = rr.login_of(user)
    return login.lower() if login else None


def parse_codeowners(text: str) -> list[tuple[str, list[str]]]:
    rules = []
    for line in text.splitlines():
        line = line.split("#", 1)[0].strip()
        parts = line.split()
        if len(parts) >= 2 and parts[0].startswith("/"):
            rules.append((parts[0][1:], [p[1:].lower() for p in parts[1:] if p.startswith("@") and "/" not in p]))
    return rules


def codeowners_for(rules: list[tuple[str, list[str]]], paths: list[str]) -> set[str]:
    owners: set[str] = set()
    for path in paths:
        match: list[str] = []
        for pattern, logins in rules:  # last matching rule wins
            if (pattern.endswith("/") and path.startswith(pattern)) or path == pattern:
                match = logins
        owners |= set(match)
    return owners


def _design_first(path: str) -> bool:
    return path in rp.DESIGN_FIRST_FILES or path.startswith(rp.DESIGN_FIRST_PREFIXES)


_COMMAND = re.compile(
    r"^(?:namespace|section|end|open|variable|universe|import|attribute|set_option|macro|syntax|notation|"
    r"local|export|mutual|deriving|initialize|#\w+|@\[)(?:\s|$|\b)"
)
_OPEN, _CLOSE = "([{⦃", ")]}⦄"


def _signature_ends(s: str, depth: int) -> tuple[bool, int]:
    """Whether this line ends a declaration's signature, and the bracket depth after it.

    `:=` inside brackets is a default value, not the start of the body.
    """
    if depth == 0 and (s == "where" or s.startswith("|")):
        return True, 0
    for i, ch in enumerate(s):
        if ch in _OPEN:
            depth += 1
        elif ch in _CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0 and s.startswith(":=", i):
            return True, 0
    return depth == 0 and s.endswith(" where"), depth


def _signature_part(s: str) -> str | None:
    """A one-line declaration's text up to its top-level `:=`, spacing normalized.

    None where the line has no such `:=` (the signature goes on, or ends in ``where``):
    then the line is all signature, and any change to it counts.
    """
    depth = 0
    for i, ch in enumerate(s):
        if ch in _OPEN:
            depth += 1
        elif ch in _CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0 and s.startswith(":=", i):
            return " ".join(s[:i].split())
    return None


def signature_edits(patch: str) -> list[str]:
    """Non-private declarations whose signature changed on a line other than the header.

    A removed header is the caller's business, and a declaration whose header is added
    is new. This looks at the rest: a declaration whose header the hunk shows unchanged,
    where every changed line up to the end of the signature counts; and a hunk that
    starts below the header, where the declaration comes from the hunk context and only
    a binder-like changed line before the first `:=` counts. The second part is a
    heuristic: it can match a line of a proof, and it costs a maintainer a look.
    """
    out: list[str] = []
    current: str | None = None  # a non-private declaration whose header is unchanged
    state, depth = "body", 0

    def header(text: str) -> tuple[str, bool] | None:
        m = rr._DECL.match(text.strip())
        return (rr.clean(m.group("name"), 80), "private" in m.group("mods")) if m and m.group("name") else None

    for raw in patch.split("\n"):
        m = rr._HUNK.match(raw)
        if m:
            found = header(m.group("ctx"))
            current, state, depth = (found[0] if found and not found[1] else None), "unknown", 0
            continue
        if raw[:1] not in ("+", "-", " "):
            continue
        changed, text = raw[0] != " ", raw[1:]
        s = text.strip()
        found = header(text)
        if found:
            current = found[0] if not changed and not found[1] else None
            ended, depth = _signature_ends(s, 0)
            state = "body" if ended else "signature"
            continue
        if not s or s.startswith("--"):
            continue
        if _COMMAND.match(s) or s.startswith("/-"):
            # A command or a comment block: whatever follows belongs to no declaration yet.
            current, state, depth = None, "body", 0
            continue
        if changed and current and (state == "signature" or (state == "unknown" and rr._BINDER.match(text))):
            ended, _ = _signature_ends(s, depth if state == "signature" else 0)
            # The line that carries `:=` counts only where its signature part changed.
            if not ended or not s.startswith(":="):
                out.append(current)
        if state != "body":
            ended, depth = _signature_ends(s, depth if state == "signature" else 0)
            if ended:
                state = "body"
    return sorted(set(out))


def _layer(path: str) -> str | None:
    if not path.startswith(rp.LIB):
        return None
    rest = path[len(rp.LIB):]
    return rest.split("/", 1)[0] if "/" in rest else rest.removesuffix(".lean")


_IMPORT_TARGET = re.compile(r"^(?:(?:public|meta|private)\s+)*import\s+MathEconLib\.([A-Za-z0-9_]+)")


def scan_files(files: list[dict[str, Any]], layers: dict[str, Any] | None) -> tuple[list[dict[str, Any]], dict[str, list[str]], list[dict[str, Any]], list[str]]:
    """Return (snapshot files, declarations by path, architecture evidence, paths without a patch)."""
    out_files: list[dict[str, Any]] = []
    decls: dict[str, list[str]] = {}
    arch: list[dict[str, Any]] = []
    no_patch: list[str] = []
    known_layers = set((layers or {}).get("layers") or [])
    known_edges = {tuple(e) for e in (layers or {}).get("edges") or []}
    for f in files:
        path = str(f.get("filename", ""))
        status = str(f.get("status") or "")
        patch = f.get("patch")
        out_files.append(
            {
                "path": path,
                "status": status,
                "previous_path": f.get("previous_filename"),
                "additions": int(f.get("additions") or 0),
                "deletions": int(f.get("deletions") or 0),
                "generated": bool(rr.is_generated(f)),
                "patch_available": isinstance(patch, str),
            }
        )
        previous = f.get("previous_filename")
        previous = previous if isinstance(previous, str) else ""
        if status == "renamed" and path.startswith(rp.LIB):
            arch.append({"trigger": "module-rename", "path": path})
        elif status == "renamed" and previous.startswith(rp.LIB) and previous.endswith(".lean"):
            # Moved out of the library: for its users the module is gone.
            arch.append({"trigger": "module-removed", "path": previous})
        if status == "removed" and path.startswith(rp.LIB) and path.endswith(".lean"):
            # Decided from the listing alone: a deleted file's patch may be absent, and the
            # per-declaration check below looks only at modified files.
            arch.append({"trigger": "module-removed", "path": path})
        if path == "ApiStability.lean":
            if int(f.get("deletions") or 0) > 0:
                arch.append({"trigger": "stability-pin-change", "path": path})
            elif int(f.get("additions") or 0) > 0:
                arch.append({"trigger": "stability-pin-added", "path": path, "note_only": True})
        layer = _layer(path)
        if layers is not None and layer and "/" in path[len(rp.LIB):] and status == "added" and layer not in known_layers:
            arch.append({"trigger": "new-top-level-layer", "path": path, "detail": layer})
        if not path.endswith(".lean"):
            continue
        if not isinstance(patch, str):
            no_patch.append(path)
            continue
        names: dict[str, set[str]] = {}
        headers: dict[str, dict[str, list[str | None]]] = {"-": {}, "+": {}}
        for sign, text, _ctx in rr.changed_lines(patch):
            s = text.strip()
            m = rr._DECL.match(s)
            if m and m.group("name"):
                name = rr.clean(m.group("name"), 80)
                names.setdefault(name, set()).add(sign)
                if "private" not in m.group("mods"):
                    headers[sign].setdefault(name, []).append(_signature_part(s))
                continue
            im = _IMPORT_TARGET.match(s)
            if im and sign == "+" and layers is not None and layer and not rr.is_generated(f):
                target = im.group(1)
                if target != layer and (layer, target) not in known_edges and "/" in path[len(rp.LIB):]:
                    arch.append({"trigger": "cross-layer-import", "path": path, "detail": f"{layer} -> {target}"})
        if status == "modified" and _design_first(path):
            # A removed header is a signature change unless the same declaration's header
            # comes back with the same text before its `:=`: then only the proof changed.
            for name, parts in headers["-"].items():
                kept = [x for x in headers["+"].get(name, []) if x is not None]
                if any(x is None or x not in kept for x in parts):
                    arch.append({"trigger": "shared-api-change", "path": path, "declaration": name})
            flagged = {a.get("declaration") for a in arch if a["path"] == path and a["trigger"] == "shared-api-change"}
            for name in signature_edits(patch):
                if name not in flagged:
                    arch.append({"trigger": "shared-api-change", "path": path, "declaration": name,
                                 "detail": "signature line changed"})
        if names:
            decls[path] = sorted(names)
    seen: set[tuple[Any, ...]] = set()
    uniq = []
    for a in arch:
        key = (a["trigger"], a["path"], a.get("declaration"), a.get("detail"))
        if key not in seen:
            seen.add(key)
            uniq.append(a)
    return out_files, decls, uniq[:MAX_ARCH], no_patch


_KEYWORD = re.compile(r"(?i)\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?|implements?)\s+(?:rank\s+\d+\s+of\s+)?#(\d{1,6})\b")


def label_names(item: dict[str, Any]) -> list[str]:
    return sorted(rr.clean(label.get("name"), 40) for label in (item.get("labels") or []) if isinstance(label, dict))


def build_pr_snapshot(
    api: Any, repo: str, number: int, *, codeowners: list[tuple[str, list[str]]] | None = None,
    layers: dict[str, Any] | None = None, raw: dict[str, Any] | None = None, reviews_only: bool = False,
) -> dict[str, Any]:
    """The snapshot of one pull request.

    ``raw``, when given, receives the title, the description and the changed files
    with their patches, for a classifier. None of that text enters the snapshot.
    ``reviews_only`` skips the changed-file and commit reads for a comment-only refresh.
    """
    base = f"repos/{repo}/pulls/{number}"
    snap: dict[str, Any] = {"schema": "item-snapshot/v1", "repo": repo, "kind": "pr", "number": number, "state": "unknown",
                            "data_gaps": []}
    try:
        pr = api.get(base)
        if not isinstance(pr, dict):
            raise ApiError("expected an object")
    except ApiError as err:
        snap["data_gaps"].append(_gap("item", err))
        return snap
    files, files_gap = ([], None) if reviews_only else rr.get_paged(api, base + "/files", MAX_PAGES["files"])
    reviews, reviews_gap = rr.get_paged(api, base + "/reviews", MAX_PAGES["reviews"])
    commits, commits_gap = ([], None) if reviews_only else rr.get_paged(api, base + "/commits", MAX_PAGES["commits"])
    timeline, timeline_gap = rr.get_paged(api, f"repos/{repo}/issues/{number}/timeline", MAX_PAGES["timeline"])
    gaps: list[dict[str, str]] = []
    try:
        again = api.get(base)
    except ApiError as err:
        again = None
        gaps.append(_gap("head-moved", f"could not re-read the PR: {err}"))

    def ident(p: Any) -> tuple[Any, ...]:
        p = p if isinstance(p, dict) else {}
        return (
            (p.get("head") or {}).get("sha"), (p.get("base") or {}).get("sha"), (p.get("base") or {}).get("ref"),
            rp.canonical_text_sha256(p.get("title"), p.get("body")),
            # Readiness and pending requests too: a pull request that became a draft, closed,
            # merged, or gained or lost a request during the read must not be routed as it was.
            p.get("state"), bool(p.get("draft")), bool(p.get("merged_at")),
            tuple(label_names(p)),
            tuple(sorted(x for x in (_login(u) for u in p.get("requested_reviewers") or []) if x)),
        )

    if again is not None and ident(again) != ident(pr):
        gaps.append(_gap("head-moved", "head, base, description, state, labels, or pending requests changed during the read"))
    files = [x for x in files if isinstance(x, dict)]
    if files_gap:
        gaps.append(_gap("files", files_gap))
    elif not reviews_only and isinstance(pr.get("changed_files"), int) and pr["changed_files"] > len(files):
        gaps.append(_gap("files", f"API listed {len(files)} of {pr['changed_files']} files"))
    if reviews_gap:
        gaps.append(_gap("reviews", reviews_gap))
    if commits_gap:
        gaps.append(_gap("commits", commits_gap))
    if timeline_gap:
        gaps.append(_gap("timeline", timeline_gap))
    head = (pr.get("head") or {}).get("sha")
    if not (isinstance(head, str) and re.fullmatch(r"[0-9a-f]{40}", head)):
        gaps.append(_gap("head", "head commit missing"))
        head = None
    if not isinstance(pr.get("requested_reviewers"), list):
        gaps.append(_gap("pending", "requested_reviewers missing"))

    automation: set[str] = set()

    def person(user: Any) -> str | None:
        login = _login(user)
        if login and rr.is_bot(user):
            automation.add(login)
        return login

    author = person(pr.get("user")) or ""
    if raw is not None:
        raw.update(title=str(pr.get("title") or ""), body=str(pr.get("body") or ""), files=files)
    out_files, decls, arch, no_patch = scan_files(files, layers)
    if no_patch:
        gaps.append(_gap("patch", f"{len(no_patch)} Lean file(s) without a patch; declaration and trigger scan partial"))
    out_reviews = []
    for r in reviews:
        if not isinstance(r, dict):
            continue
        login = person(r.get("user"))
        if not login:
            continue
        commit = r.get("commit_id") if isinstance(r.get("commit_id"), str) else None
        out_reviews.append({"login": login, "state": str(r.get("state")), "commit_id": commit,
                            "submitted_at": r.get("submitted_at"), "id": r.get("id")})
    pending = [x for x in (person(u) for u in pr.get("requested_reviewers") or []) if x]
    events = []
    ready_at = None
    for e in timeline:
        if not isinstance(e, dict):
            continue
        if e.get("event") == "ready_for_review":
            ready_at = e.get("created_at")
        if e.get("event") in ("review_requested", "review_request_removed"):
            reviewer = person(e.get("requested_reviewer"))
            if reviewer:
                events.append({"event": e["event"], "reviewer": reviewer, "actor": person(e.get("actor")) or "",
                               "at": e.get("created_at")})
    # People other than the author with a non-merge commit on the PR. #569 excludes
    # only the author, so these are reported and flagged, not excluded.
    co_committers = sorted(
        {
            x
            for x in (person(c.get("author")) for c in commits if isinstance(c, dict) and len(c.get("parents") or []) <= 1)
            if x and x != author
        }
        - automation
    )
    paths = [f["path"] for f in out_files]
    owners = codeowners_for(codeowners, paths) if codeowners is not None else set()
    involved = set(pending) | {e["reviewer"] for e in events}
    body = str(pr.get("body") or "")
    snap.update(
        state="merged" if pr.get("merged_at") else str(pr.get("state")),
        draft=bool(pr.get("draft")),
        labels=label_names(pr),
        author=author,
        implementers=[],
        co_committers=co_committers,
        head_sha=head,
        base_ref=rr.clean((pr.get("base") or {}).get("ref"), 100),
        base_sha=(pr.get("base") or {}).get("sha"),
        text_sha256=rp.canonical_text_sha256(pr.get("title"), pr.get("body")),
        created_at=pr.get("created_at"),
        ready_at=ready_at or pr.get("created_at"),
        files=out_files,
        declarations=decls,
        arch_evidence=arch,
        reviews=out_reviews,
        pending=sorted(set(pending)),
        pending_teams=sorted({rr.clean(t.get("slug"), 60) for t in pr.get("requested_teams") or [] if isinstance(t, dict)}),
        request_events=events,
        request_origins={m: "codeowners" for m in sorted(involved & owners)},
        automation=sorted(automation),
        link_candidates=[{"issue": int(n), "source": "pr-body-keyword"} for n in sorted(set(_KEYWORD.findall(body)), key=int)][:5],
        data_gaps=gaps,
    )
    return snap


_TEXT_PATH = re.compile(r"\bMathEconLib(?:Test|Examples)?/[A-Za-z0-9_/.-]*[A-Za-z0-9_/]")
# A library path written without its ``MathEconLib/`` prefix: a Lean file or a
# directory under a top-level library directory, such as ``GameTheory/Strategic/Mixed.lean``.
_BARE_PATH = re.compile(r"(?<![A-Za-z0-9_./-])([A-Z][A-Za-z0-9_]*)/((?:[A-Za-z0-9_.-]+/)*(?:[A-Za-z0-9_-]+\.lean|[A-Za-z0-9_-]+/))")


def text_paths_of(text: str, library_dirs: Iterable[str] = ()) -> list[str]:
    """The library paths a design issue's text names, at most 40.

    A path written in full counts as written. One written without ``MathEconLib/`` counts
    when its first directory is one of ``library_dirs`` (the top-level library
    directories the roster lists), so that ``Mathlib/...`` or another project's path
    is not read as one of ours.
    """
    found = set(_TEXT_PATH.findall(text))
    dirs = set(library_dirs)
    for top, rest in _BARE_PATH.findall(text):
        if top in dirs:
            found.add(f"MathEconLib/{top}/{rest}")
    return sorted(found)[:40]


def build_issue_snapshot(
    api: Any, repo: str, number: int, *, raw: dict[str, Any] | None = None, library_dirs: Iterable[str] = (),
) -> dict[str, Any]:
    """The snapshot of one design issue, as GitHub shows it.

    An issue has no review requests and no reviews. Who was asked and whose review is
    finished is the router's own record, which the caller lays over this snapshot;
    here ``reviews``, ``pending`` and ``request_events`` are empty and ``implementers``
    is every assignee. ``raw`` receives the title and the body for a classifier.
    ``library_dirs`` are the top-level library directories (see ``text_paths_of``).
    """
    base = f"repos/{repo}/issues/{number}"
    snap: dict[str, Any] = {"schema": "item-snapshot/v1", "repo": repo, "kind": "design_issue", "number": number,
                            "state": "unknown", "data_gaps": []}
    try:
        issue = api.get(base)
        if not isinstance(issue, dict) or "pull_request" in issue:
            raise ApiError("not an issue")
    except ApiError as err:
        snap["data_gaps"].append(_gap("item", err))
        return snap
    timeline, timeline_gap = rr.get_paged(api, base + "/timeline", MAX_PAGES["timeline"])
    gaps = [_gap("timeline", timeline_gap)] if timeline_gap else []

    def assigned(obj: Any) -> list[str]:
        return sorted({x for x in (_login(u) for u in obj.get("assignees") or []) if x})

    def ident(obj: Any) -> tuple[Any, ...]:
        obj = obj if isinstance(obj, dict) else {}
        return (rp.canonical_text_sha256(obj.get("title"), obj.get("body")), obj.get("state"), tuple(label_names(obj)),
                tuple(assigned(obj)))

    try:
        again = api.get(base)
        if ident(again) != ident(issue):
            gaps.append(_gap("head-moved", "text, state, labels, or assignees changed during the read"))
    except ApiError as err:
        gaps.append(_gap("head-moved", f"could not re-read the issue: {err}"))
    automation: set[str] = set()

    def person(user: Any) -> str | None:
        login = _login(user)
        if login and rr.is_bot(user):
            automation.add(login)
        return login

    labels = label_names(issue)
    marked_by: dict[str, str | None] = {}
    assignments = []
    for e in timeline:
        if not isinstance(e, dict):
            continue
        if e.get("event") == "labeled":
            # The latest application of a label says who marked the issue.
            marked_by[str((e.get("label") or {}).get("name"))] = person(e.get("actor"))
        elif e.get("event") in ("assigned", "unassigned"):
            who = person(e.get("assignee"))
            if who:
                assignments.append({"event": e["event"], "assignee": who, "actor": person(e.get("actor")) or "",
                                    "at": e.get("created_at")})
    text = f"{issue.get('title') or ''}\n{issue.get('body') or ''}"
    text_paths = text_paths_of(text, library_dirs)
    if raw is not None:
        raw.update(title=str(issue.get("title") or ""), body=str(issue.get("body") or ""), files=[])
    snap.update(
        state=str(issue.get("state")),
        author=person(issue.get("user")) or "",
        assignees=assigned(issue),
        implementers=assigned(issue),
        text_sha256=rp.canonical_text_sha256(issue.get("title"), issue.get("body")),
        created_at=issue.get("created_at"),
        updated_at=issue.get("updated_at"),
        labels=labels,
        design_marked_by=marked_by.get(rp.DESIGN_LABEL) if rp.DESIGN_LABEL in labels else None,
        ready_marked_by=marked_by.get(rp.READY_LABEL) if rp.READY_LABEL in labels else None,
        text_paths=text_paths,
        # A proposal that names a design-first path is evidence for a maintainer; nothing
        # in an issue is a clear trigger, since there is no diff to read it off.
        arch_evidence=[
            {"trigger": "design-first-path-proposed", "path": p}
            for p in text_paths if _design_first(p) or _design_first(p.rstrip("/") + "/")  # a directory, slash or not
        ][:MAX_ARCH],
        assignment_events=assignments,
        automation=sorted(automation),
        files=[], reviews=[], pending=[], request_events=[], data_gaps=gaps,
    )
    return snap


def public_ledger(snaps: list[dict[str, Any]]) -> dict[str, Any]:
    """Request ledger rebuilt from the public request and review events of the given snapshots.

    Reviews are kept because a request that was reviewed and only then removed
    still counts as a request when ordering by "least recently requested".
    """
    ranked: list[tuple[str, int, float, dict[str, Any]]] = []
    for s in snaps:
        item = {"repo": s["repo"], "kind": s["kind"], "number": s["number"], "origin": "public-timeline"}
        requests = list(s.get("request_events") or [])
        # Request and removal events in the same second keep their timeline order.
        for i, e in enumerate(requests):
            name = "requested" if e["event"] == "review_requested" else (
                "removed_self" if e.get("actor") == e["reviewer"] else "removed_other")
            ranked.append((str(e.get("at")), s["number"], float(i), dict(item, login=e["reviewer"], event=name, at=e.get("at"))))
        automation = set(s.get("automation") or [])
        for r in s.get("reviews") or []:
            if r.get("login") and r["login"] not in automation and r.get("submitted_at"):
                # A review comes from another listing, so it has no place in the timeline.
                # In the same second as a removal of that reviewer it goes just before it;
                # otherwise after the request events of that second.
                at = r["submitted_at"]
                rank = next(
                    (i - 0.5 for i, e in enumerate(requests)
                     if e["event"] == "review_request_removed" and e["reviewer"] == r["login"] and e.get("at") == at),
                    float(len(requests)),
                )
                ranked.append((str(at), s["number"], rank, dict(item, login=r["login"], event="reviewed", at=at)))
    ranked.sort(key=lambda t: t[:3])
    return {"events": [t[3] for t in ranked], "public_only": True}


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("kind", choices=("pr", "issue"))
    p.add_argument("number", type=int)
    p.add_argument("--repo", default=rr.DEFAULT_REPO)
    src = p.add_mutually_exclusive_group()
    src.add_argument("--replay")
    src.add_argument("--record")
    args = p.parse_args(argv)
    if args.number < 1 or not re.fullmatch(rf"{_SEG}/{_SEG}", args.repo):
        p.error("invalid number or --repo")
    if args.replay:
        with open(args.replay, encoding="utf-8") as fh:
            api: Any = Replay(json.load(fh))
    else:
        api = GhGet()
    recorder = Recording(api) if args.record else None
    try:
        build = build_pr_snapshot if args.kind == "pr" else build_issue_snapshot
        snap = build(recorder or api, args.repo, args.number)
    finally:
        if recorder:
            with open(args.record, "w", encoding="utf-8") as fh:
                json.dump(recorder.responses, fh, indent=1, sort_keys=True)
    sys.stdout.write(json.dumps(snap, indent=2, sort_keys=True) + "\n")
    return 3 if any(g["kind"] == "item" for g in snap["data_gaps"]) else 0


if __name__ == "__main__":
    sys.exit(main())
