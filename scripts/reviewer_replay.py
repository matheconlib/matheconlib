#!/usr/bin/env python3
"""Read-only replay of the routing rules over recent items (study tool).

Collects snapshots with GET-only calls, routes each one with a local roster
in fixture mode, and prints aggregate counts. It sends nothing. Per-item
reports are written to a local directory and are not meant to be shared: they
show pools drawn from an unapproved roster.

The load simulation at the end assumes everyone is available and starts from
a ledger rebuilt from public request events. It reports counts without names.
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import copy
import json
import os
import statistics
import subprocess
import sys
from typing import Any

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # siblings, also under python -I
import reviewer_collect as rc  # noqa: E402
import reviewer_policy as rp  # noqa: E402

SALT = "replay-salt-v0"


def list_paged(api: Any, path: str, max_pages: int = 5) -> list[Any]:
    out: list[Any] = []
    for page in range(1, max_pages + 1):
        batch = api.get(f"{path}&per_page=100&page={page}")
        out.extend(batch)
        if len(batch) < 100:
            break
    return out


def git_text(repo_dir: str, spec: str) -> str:
    return subprocess.run(["git", "-C", repo_dir, "show", spec], capture_output=True, text=True, check=True).stdout


def layer_graph(repo_dir: str, ref: str) -> dict[str, Any]:
    """Layer-to-layer imports that already exist on ``ref`` (local, read-only)."""
    proc = subprocess.run(
        ["git", "-C", repo_dir, "grep", "-E", r"^((public|meta|private) +)*import +MathEconLib\.", ref, "--", "MathEconLib/"],
        capture_output=True, text=True, check=False,
    )
    edges: set[tuple[str, str]] = set()
    layers: set[str] = set()
    for line in proc.stdout.splitlines():
        _ref, path, text = line.split(":", 2)
        layer = rc._layer(path)
        m = rc._IMPORT_TARGET.match(text.strip())
        if layer and "/" in path[len(rp.LIB):]:
            layers.add(layer)
            if m and m.group(1) != layer:
                edges.add((layer, m.group(1)))
    return {"layers": sorted(layers), "edges": sorted(edges), "ref": ref}


public_ledger = rc.public_ledger


def cold(snap: dict[str, Any]) -> dict[str, Any]:
    """The item as it stood before anyone was asked."""
    out = copy.deepcopy(snap)
    out.update(reviews=[], pending=[], request_events=[], request_origins={})
    return out


def pct(n: int, d: int) -> str:
    return f"{n}/{d}" + (f" ({100 * n / d:.0f}%)" if d else "")


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--repo", default="matheconlib/matheconlib")
    p.add_argument("--repo-dir", required=True, help="local checkout, used read-only for CODEOWNERS and the layer graph")
    p.add_argument("--ref", default="origin/main")
    p.add_argument("--roster", required=True)
    p.add_argument("--since", required=True, help="created on or after this date (YYYY-MM-DD)")
    p.add_argument("--out", required=True, help="local directory for snapshots, recordings, and per-item reports")
    p.add_argument("--reuse", action="store_true", help="rebuild snapshots from recordings already in --out instead of reading GitHub")
    p.add_argument("--workers", type=int, default=6)
    args = p.parse_args(argv)
    for sub in ("snapshots", "recordings", "reports"):
        os.makedirs(os.path.join(args.out, sub), exist_ok=True)
    with open(args.roster, encoding="utf-8") as fh:
        text = fh.read()
    roster = rp.parse_roster_md(text, rp.roster_status_from_text(text), {"path": os.path.basename(args.roster)})
    codeowners = rc.parse_codeowners(git_text(args.repo_dir, f"{args.ref}:.github/CODEOWNERS"))
    layers = layer_graph(args.repo_dir, args.ref)
    api = rc.GhGet()

    index_path = os.path.join(args.out, "index.json")
    if args.reuse and os.path.exists(index_path):
        with open(index_path, encoding="utf-8") as fh:
            index = json.load(fh)
    else:
        pulls = list_paged(api, f"repos/{args.repo}/pulls?state=all&sort=created&direction=desc")
        prs = sorted(
            x["number"] for x in pulls
            if str(x.get("created_at", ""))[:10] >= args.since and not x.get("draft")
            and (x.get("state") == "open" or x.get("merged_at"))
        )
        skipped = collections.Counter(
            "draft" if x.get("draft") else "closed-unmerged"
            for x in pulls
            if str(x.get("created_at", ""))[:10] >= args.since and (x.get("draft") or not (x.get("state") == "open" or x.get("merged_at")))
        )
        issues = list_paged(api, f"repos/{args.repo}/issues?labels=design&state=open")
        design = sorted(x["number"] for x in issues if "pull_request" not in x)
        index = {"prs": prs, "design_issues": design, "skipped": dict(skipped), "since": args.since}
        with open(index_path, "w", encoding="utf-8") as fh:
            json.dump(index, fh, indent=1)

    def collect(job: tuple[str, int]) -> dict[str, Any]:
        kind, n = job
        path = os.path.join(args.out, "snapshots", f"{kind}-{n}.json")
        rec_path = os.path.join(args.out, "recordings", f"{kind}-{n}.json")
        if args.reuse and os.path.exists(rec_path):
            with open(rec_path, encoding="utf-8") as fh:
                replayed = rc.Replay(json.load(fh))  # rebuild offline from the recorded GET responses
            snap = (rc.build_pr_snapshot(replayed, args.repo, n, codeowners=codeowners, layers=layers) if kind == "pr"
                    else rc.build_issue_snapshot(replayed, args.repo, n, library_dirs=roster.library_dirs))
            with open(path, "w", encoding="utf-8") as fh:
                json.dump(snap, fh, indent=1, sort_keys=True)
            return snap
        rec = rc.Recording(rc.GhGet())
        snap = (rc.build_pr_snapshot(rec, args.repo, n, codeowners=codeowners, layers=layers) if kind == "pr"
                else rc.build_issue_snapshot(rec, args.repo, n, library_dirs=roster.library_dirs))
        with open(os.path.join(args.out, "recordings", f"{kind}-{n}.json"), "w", encoding="utf-8") as fh:
            json.dump(rec.responses, fh)
        with open(path, "w", encoding="utf-8") as fh:
            json.dump(snap, fh, indent=1, sort_keys=True)
        return snap

    jobs = [("pr", n) for n in index["prs"]] + [("issue", n) for n in index["design_issues"]]
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
        snaps = list(pool.map(collect, jobs))
    prs = [s for s in snaps if s["kind"] == "pr"]
    issues = [s for s in snaps if s["kind"] == "design_issue"]
    ledger = public_ledger(prs)
    common = dict(mode="fixture", availability={"assumed_all": True}, tiebreak_salt=SALT, tiebreak_salt_id="replay",
                  replay=True)

    C = collections.Counter
    stats: dict[str, Any] = {k: C() for k in (
        "state", "primary", "unclear", "subject", "second", "tier", "arch", "gaps", "unmapped_dirs", "status", "strength",
        "flags", "fanout_lines")}
    outside_sizes: list[int] = []
    lower_bounds: list[int] = []
    fan_new = fan_held = fan_items = 0
    offroster_items = codeowner_items = tomb_items = tomb_total = stale_items = arch_items = arch_clear_items = 0
    agree_n = agree_d = 0
    co_commit_items = 0
    hygiene = {"mentions": 0, "patch_lines": 0, "reports": 0}
    nondeterministic = 0
    cold_decisions: list[tuple[dict[str, Any], dict[str, Any]]] = []
    cold_new: list[int] = []
    for s in prs:
        d = rp.route(copy.deepcopy(s), roster, ledger=ledger, **common)
        if json.dumps(d, sort_keys=True) != json.dumps(rp.route(copy.deepcopy(s), roster, ledger=ledger, **common), sort_keys=True):
            nondeterministic += 1
        report = rp.render(d, roster)
        with open(os.path.join(args.out, "reports", f"pr-{s['number']}.txt"), "w", encoding="utf-8") as fh:
            fh.write(report)
        hygiene["reports"] += 1
        hygiene["mentions"] += "@" in report
        rec_path = os.path.join(args.out, "recordings", f"pr-{s['number']}.json")
        if os.path.exists(rec_path):
            with open(rec_path, encoding="utf-8") as fh:
                rec = json.load(fh)
            for key, value in rec.items():
                if "/files?" in key and isinstance(value, list):
                    for f in value:
                        for line in str(f.get("patch") or "").splitlines():
                            body = line[1:].strip()
                            if line[:1] in "+-" and len(body) >= 20 and body in report:
                                hygiene["patch_lines"] += 1
        stats["status"][d["status"] + (":" + d["reason"] if d["status"] != rp.ROUTED else "")] += 1
        stats["state"][s["state"]] += 1
        for g in s["data_gaps"]:
            stats["gaps"][g["kind"]] += 1
        if d["status"] != rp.ROUTED:
            continue
        sub, slots = d["subjects"], d["slots"]
        stats["strength"][d["strength"]] += 1
        stats["primary"][sub["primary"] or "(unclear)"] += 1
        if not sub["primary"]:
            stats["unclear"][sub["unclear_reason"]] += 1
        for path in sub["unmapped"]:
            stats["unmapped_dirs"]["/".join(path.split("/")[:2])] += 1
        subj = slots["subject"]
        stats["subject"][subj["state"] + (":" + subj["reason"].split(":")[0] if subj["state"] == rp.TRIAGE else "")] += 1
        sec = slots["second_reader"]
        stats["second"][sec["state"] + (":" + sec["reason"] if sec["state"] == rp.TRIAGE else "")] += 1
        if sec.get("tier"):
            stats["tier"][sec["tier"]] += 1
        for f in d["flags"]:
            stats["flags"][f] += 1
        if slots["architecture"]["state"] == rp.TRIAGE:
            arch_items += 1
            # A clear trigger is one the router would request an architecture reviewer
            # for if an approved scope covered its path. The replay has no scopes.
            arch_clear_items += any(t.get("clear") for t in slots["architecture"]["triggers"])
            for t in {t["trigger"] for t in slots["architecture"]["triggers"]}:
                stats["arch"][t] += 1
        offroster_items += bool(d["offroster_engaged"])
        codeowner_items += "codeowners-roster-mismatch" in d["flags"]
        tomb_items += bool(d["tombstoned"])
        tomb_total += len(d["tombstoned"])
        co_commit_items += bool(s.get("co_committers"))
        stale_items += bool(d["needs_refresh"]) and s["state"] == "open"

        # The same item before anyone was asked: what the rules alone would propose.
        cd = rp.route(cold(s), roster, ledger={"events": [], "public_only": True}, **common)
        cold_decisions.append((s, cd))
        cs, csl = cd["subjects"], cd["slots"]
        cold_new.append(cd["new_requests_count"])
        if cs["primary"]:
            outside_sizes.append(csl["second_reader"]["pool_sizes"]["outside_all_material"])
        else:
            lower_bounds.append(csl["second_reader"]["pool_sizes"]["outside_lib_areas_lower_bound"])
        if csl["core_docs_group"]["state"] == rp.TRIAGE:
            # The group is requested only after a maintainer confirms a policy change.
            # Count the decisions, and what confirming every one of them would request.
            fan_items += 1
            confirmed = rp.route(cold(s), roster, ledger={"events": [], "public_only": True}, core_docs_group=True, **common)
            fan_new += sum(1 for f in confirmed["slots"]["core_docs"] if f["state"] in (rp.SELECT, rp.POOL_ONLY))
            fan_held += sum(1 for f in slots["core_docs"] if f["state"] == rp.HELD)
            lines = cs["core_lines_changed"]
            stats["fanout_lines"]["1-2 lines" if lines <= 2 else "3-20 lines" if lines <= 20 else "more than 20 lines"] += 1
        engaged = {m for m in (set(s["pending"]) | {r["login"] for r in s["reviews"]})
                   if m in roster.members and m != s["author"] and m not in s["automation"]}
        if cs["primary"] and cs["primary"] != roster.core_area_id and engaged and roster.area(cs["primary"]).members:
            agree_d += 1
            agree_n += bool(engaged & set(roster.area(cs["primary"]).members))

    # Load simulation: arrival order, empty starting ledger, everyone assumed
    # available, the router making every request. Counts only, no names.
    sim_ledger: dict[str, Any] = {"events": [], "public_only": True}
    load: collections.Counter[str] = C()
    by_role = {"subject": C(), "core_docs": C(), "second_reader": C()}
    both = sim_items = 0
    for s, cd in sorted(cold_decisions, key=lambda t: (str(t[0].get("ready_at") or ""), t[0]["number"])):
        sim_items += 1
        picked: dict[str, str] = {}
        sl = cd["slots"]
        ctx = {"ledger": sim_ledger, "tiebreak_salt": SALT, "tiebreak_salt_id": "replay"}
        if sl["subject"]["state"] == rp.POOL_ONLY:
            picked[rp.pick_least_recently_requested(sl["subject"]["pool"], "subject", s, ctx)["login"]] = "subject"
        fan = [f["login"] for f in sl["core_docs"]]
        for m in fan:
            picked.setdefault(m, "core_docs")
        got_second = False
        if sl["second_reader"]["state"] == rp.POOL_ONLY:
            pool = [m for m in sl["second_reader"]["pool"] if m not in picked]
            if pool:
                picked[rp.pick_least_recently_requested(pool, "second_reader", s, ctx)["login"]] = "second_reader"
                got_second = True
        subject_filled = sl["subject"]["state"] == rp.POOL_ONLY or (sl["subject"]["state"] == "FILLED_BY_FANOUT" and fan)
        both += bool(subject_filled and got_second)
        for m, role in picked.items():
            load[m] += 1
            by_role[role][m] += 1
            sim_ledger["events"].append({"repo": s["repo"], "kind": "pr", "number": s["number"], "login": m,
                                         "event": "requested", "at": s.get("ready_at"), "origin": "shadow"})

    def spread(counter: collections.Counter[str]) -> list[int]:
        return sorted(counter.values(), reverse=True) + [0] * (len(roster.members) - len(counter))

    counts = spread(load)
    total = sum(counts)

    # Design issues. The live router routes one only once a maintainer has given it the
    # "ready for review" label; the replay routes every open one, to show what the rules
    # would say, and counts the labels separately.
    issue_states = C()
    issue_labels = C()
    issue_arch = 0
    for s in issues:
        d = rp.route(copy.deepcopy(s), roster, ledger=ledger, assume_design_marked=True, **common)
        issue_states[d["slots"]["subject"].get("reason", d["slots"]["subject"]["state"]) if d["status"] == rp.ROUTED else d["reason"]] += 1
        issue_arch += d["status"] == rp.ROUTED and d["slots"]["architecture"]["state"] == rp.TRIAGE
        labels = set(s.get("labels") or [])
        issue_labels["backlog" if rp.BACKLOG_LABEL in labels else "ready for review" if rp.READY_LABEL in labels else "neither"] += 1
    ready_by_author = sum(1 for s in issues if s.get("ready_marked_by") and s["ready_marked_by"] == s["author"])

    n = sum(v for k, v in stats["status"].items() if k == rp.ROUTED)
    result = {
        "inputs": {"repo": args.repo, "since": index["since"], "roster_status": roster.status, "policy": rp.POLICY_VERSION,
                   "classifier": "off", "architecture_scopes": "none",
                   "layer_graph_ref": layers["ref"], "prs": len(prs), "design_issues": len(issues), "skipped": index["skipped"]},
        "pr_state": dict(stats["state"]), "status": dict(stats["status"]), "strength": dict(stats["strength"]),
        "data_gaps": dict(stats["gaps"]),
        "subject": {"primary": dict(stats["primary"].most_common()), "unclear_reason": dict(stats["unclear"]),
                    "slot_now": dict(stats["subject"]), "unmapped_dirs": dict(stats["unmapped_dirs"].most_common(8)),
                    "agreement": {"with_listed_reviewer_engaged": agree_n, "of": agree_d}},
        "second_reader": {"slot_now": dict(stats["second"]), "tier_now": dict(stats["tier"]),
                          "cold_outside_pool": {"n": len(outside_sizes), "min": min(outside_sizes, default=None),
                                                "median": statistics.median(outside_sizes) if outside_sizes else None,
                                                "fewer_than_two": sum(1 for x in outside_sizes if x < 2),
                                                "histogram": dict(sorted(C(outside_sizes).items()))},
                          "cold_lower_bound_when_unclear": dict(sorted(C(lower_bounds).items()))},
        "core_docs": {"group_decisions_for_a_maintainer": fan_items, "requests_if_every_one_were_confirmed": fan_new,
                      "already_engaged_now": fan_held,
                      "lines_changed": dict(stats["fanout_lines"])},
        "architecture": {"items_flagged": arch_items, "items_with_a_clear_trigger": arch_clear_items,
                         "by_trigger": dict(stats["arch"].most_common())},
        "existing_people": {"items_with_offroster_reviewer": offroster_items, "items_codeowner_not_on_roster": codeowner_items,
                            "items_with_removed_request": tomb_items, "removed_requests": tomb_total,
                            "open_items_with_stale_review": stale_items,
                            "items_with_non_author_commit": co_commit_items},
        "flags": dict(stats["flags"].most_common()),
        "cold_new_requests_per_item": {"total": sum(cold_new), "median": statistics.median(cold_new) if cold_new else None,
                                       "max": max(cold_new, default=None), "histogram": dict(sorted(C(cold_new).items()))},
        "load_simulation": {"items": sim_items, "requests": total, "per_person_sorted": counts,
                            "busiest_two_share": round(sum(counts[:2]) / total, 3) if total else None,
                            "items_with_both_reads": both,
                            "by_role_sorted": {role: spread(c) for role, c in by_role.items()},
                            "by_role_total": {role: sum(c.values()) for role, c in by_role.items()}},
        "design_issues": {"count": len(issues), "subject": dict(issue_states), "labels": dict(issue_labels),
                          "ready_label_applied_by_author": ready_by_author, "naming_a_design_first_path": issue_arch},
        "checks": {"routed": n, "nondeterministic": nondeterministic, "reports": hygiene["reports"],
                   "reports_with_mention": hygiene["mentions"], "patch_lines_in_reports": hygiene["patch_lines"]},
    }
    with open(os.path.join(args.out, "aggregate.json"), "w", encoding="utf-8") as fh:
        json.dump(result, fh, indent=1)
    json.dump(result, sys.stdout, indent=1)
    sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
