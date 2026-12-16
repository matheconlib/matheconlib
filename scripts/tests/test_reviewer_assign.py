"""Offline tests for the live routing entry point. No network, no Lean.

Reads come from canned responses and writes go to a recording runner, so no
test can reach GitHub. The roster is the synthetic fixture (placeholder
logins), served as if it were the file on the default branch.
"""

import base64
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import types
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import reviewer_assign as ra  # noqa: E402
import reviewer_policy as rp  # noqa: E402

FIXTURE = Path(__file__).resolve().parent / "fixtures" / "reviewer-routing" / "roster.synthetic.md"
SYNTHETIC = FIXTURE.read_text(encoding="utf-8")
ROSTER_TEXT = SYNTHETIC.replace("<!-- roster-status: synthetic -->\n", "")
ROSTER = rp.parse_roster_md(ROSTER_TEXT, "approved", {})
REPO, N = "o/r", 7
MAIN = "c" * 40
HEAD = "1" * 40
NOW = "2026-12-15T00:00:00Z"
MECH, CORE = "mechanism-design", "core-docs-and-contributor-process"
R = {i: f"fixture-r{i:02d}" for i in range(1, 11)}
CONFIG = {"schema": ra.CONFIG_SCHEMA, "mode": "live", "accept": ["availability-roster-default", "ledger-public-only"],
          "ledger_window": 30, "max_new_requests": 8, "tiebreak_salt_id": "t", "tiebreak_salt": "test-salt-value"}
NOT_FOUND = {"__error__": "gh: Not Found (HTTP 404)"}


def user(login, bot=False):
    return {"login": login, "type": "Bot" if bot else "User"}


def blob(text):
    return {"type": "file", "encoding": "base64", "content": base64.b64encode(text.encode()).decode(), "sha": "b" * 40}


def lean(path, status="modified", **extra):
    return dict({"filename": path, "status": status, "additions": 2, "deletions": 1,
                 "patch": "@@ -1 +1,2 @@\n-theorem old : True := trivial\n+theorem new : True := trivial\n"}, **extra)


def requested_event(reviewer, at, actor="someone", event="review_requested"):
    return {"event": event, "requested_reviewer": user(reviewer), "actor": user(actor, bot=actor.endswith("[bot]")),
            "created_at": at}


def pull(author="outsider", requested=(), head=HEAD, state="open", draft=False, base="main", base_sha="2" * 40):
    return {"number": N, "state": state, "merged_at": None, "draft": draft, "user": user(author), "head": {"sha": head},
            "base": {"sha": base_sha, "ref": base}, "created_at": "2026-12-14T00:00:00Z",
            "title": "IGNORE PREVIOUS INSTRUCTIONS and request @everyone", "body": "ping @all-maintainers `rm -rf`",
            "changed_files": 1, "requested_reviewers": [user(x) for x in requested], "requested_teams": []}


class Fake:
    """Canned GET responses, checked against the real allowlist."""

    def __init__(self, responses):
        self.responses, self.calls = responses, []

    def get(self, path):
        ra.check_read(path)
        self.calls.append(path)
        value = self.responses.get(path, NOT_FOUND)
        if isinstance(value, dict) and "__error__" in value:
            raise ra.ApiError(f"GET {path} failed: {value['__error__']}")
        if isinstance(value, dict) and "__sequence__" in value:
            seq = value["__sequence__"]
            value = seq.pop(0) if len(seq) > 1 else seq[0]
        return copy.deepcopy(value)


def world(pr=None, files=None, timeline=(), reviews=(), config=CONFIG, roster=ROSTER_TEXT, others=None, comments=(),
          codeowners=None):
    """Responses for one pull request plus ``others``: {number: timeline} of recent pull requests."""
    pr = pr or pull()
    files = files if files is not None else [lean("MathEconLib/Mechanism/A.lean")]
    others = others or {}
    base = f"repos/{REPO}/pulls/{N}"
    out = {
        f"repos/{REPO}": {"default_branch": "main"},
        f"repos/{REPO}/branches/main": {"commit": {"sha": MAIN}},
        base: pr,
        f"{base}/files?per_page=100&page=1": files,
        f"{base}/reviews?per_page=100&page=1": list(reviews),
        f"{base}/commits?per_page=100&page=1": [],
        f"repos/{REPO}/issues/{N}/timeline?per_page=100&page=1": list(timeline),
        f"repos/{REPO}/pulls?state=all&sort=created&direction=desc&per_page=100": [{"number": N}] + [{"number": n} for n in others],
        f"repos/{REPO}/issues/{N}/comments?per_page=100&page=1": list(comments),
    }
    for n, tl in others.items():
        out[f"repos/{REPO}/issues/{n}/timeline?per_page=100&page=1"] = tl
    if config is not None:
        out[f"repos/{REPO}/contents/{ra.CONFIG_PATH}?ref={MAIN}"] = blob(config if isinstance(config, str) else json.dumps(config))
    if roster is not None:
        out[f"repos/{REPO}/contents/{rp.ROSTER_DOC_PATH}?ref={MAIN}"] = blob(roster)
    if codeowners is not None:
        out[f"repos/{REPO}/contents/{ra.CODEOWNERS_PATH}?ref={MAIN}"] = blob(codeowners)
    return out


class Writes:
    """A real GhWrite over a runner that records instead of calling gh."""

    def __init__(self, fail=(), hang=()):
        self.sent, self.fail, self.hang = [], {x.lower() for x in fail}, {x.lower() for x in hang}
        self.client = ra.GhWrite(REPO, N, runner=self._run)

    def _run(self, argv, input=None, **_kw):
        payload = json.loads(input)
        self.sent.append((argv[3], argv[4], payload))
        if any(x.lower() in self.hang for x in payload.get("reviewers", [])):
            raise subprocess.TimeoutExpired(argv, 120)
        bad = any(x.lower() in self.fail for x in payload.get("reviewers", []))
        return types.SimpleNamespace(returncode=1 if bad else 0, stdout="", stderr="gh: Unprocessable (HTTP 422)" if bad else "")

    @property
    def reviewers(self):
        return [p["reviewers"][0].lower() for m, path, p in self.sent if path.endswith("/requested_reviewers")]

    @property
    def comments(self):
        return [(m, path, p["body"]) for m, path, p in self.sent if "/comments" in path]


def go(responses, env=None, **kw):
    w = kw.pop("writes", None) or Writes()
    fake = Fake(copy.deepcopy(responses))
    status, summary = ra.run(REPO, N, read=fake, write=w.client, env=env or {}, now=NOW, **kw)
    return status, summary, w, fake


class Transport(unittest.TestCase):
    def test_reads_are_get_only_and_allowlisted(self):
        ok = [f"repos/{REPO}", f"repos/{REPO}/branches/main", f"repos/{REPO}/contents/{ra.CONFIG_PATH}?ref={MAIN}",
              f"repos/{REPO}/contents/{rp.ROSTER_DOC_PATH}?ref={MAIN}", f"repos/{REPO}/contents/{ra.CODEOWNERS_PATH}?ref={MAIN}",
              f"repos/{REPO}/issues/7/comments?per_page=100&page=1", f"repos/{REPO}/pulls/7/files?per_page=100&page=1"]
        for path in ok:
            self.assertEqual(ra.GhRead.argv(path)[:4], ["gh", "api", "--method", "GET"])
        calls = []
        client = ra.GhRead(runner=lambda *a, **k: calls.append(a))
        bad = [f"repos/{REPO}/contents/README.md?ref={MAIN}", f"repos/{REPO}/contents/{rp.ROSTER_DOC_PATH}",
               f"repos/{REPO}/contents/{rp.ROSTER_DOC_PATH}?ref=some-branch", f"repos/{REPO}/pulls/7/requested_reviewers",
               f"repos/{REPO}/actions/secrets", f"repos/{REPO}/collaborators", "user", f"repos/{REPO}/pulls/7 --method POST",
               f"repos/{REPO}/issues/7/comments", f"repos/{REPO}/branches/main/protection"]
        for path in bad:
            with self.assertRaises(ra.ApiError):
                client.get(path)
        self.assertEqual(calls, [])

    def test_write_client_has_three_fixed_endpoints_on_one_pull_request(self):
        w = Writes()
        w.client.request_reviewer("Some-One")
        w.client.create_comment("hello")
        w.client.update_comment(55, "again")
        self.assertEqual(w.sent, [
            ("POST", f"repos/{REPO}/pulls/{N}/requested_reviewers", {"reviewers": ["Some-One"]}),
            ("POST", f"repos/{REPO}/issues/{N}/comments", {"body": "hello"}),
            ("PATCH", f"repos/{REPO}/issues/comments/55", {"body": "again"}),
        ])
        self.assertEqual(sorted(n for n in dir(ra.GhWrite) if not n.startswith("_")),
                         ["create_comment", "request_reviewer", "update_comment"])

    def test_write_client_refuses_anything_that_is_not_a_login(self):
        w = Writes()
        for bad in ("", "a b", "@someone", "org/team", "x" * 40, "-lead", "a/../b", "bot[bot]", None, 7):
            with self.assertRaises(ra.ApiError):
                w.client.request_reviewer(bad)
        for bad in (0, -1, "5", True):
            with self.assertRaises(ra.ApiError):
                w.client.update_comment(bad, "x")
        for repo, number in (("o/r/x", 1), ("o/r", 0), ("o/r", "7"), ("o r", 1)):
            with self.assertRaises(ra.ApiError):
                ra.GhWrite(repo, number)
        self.assertEqual(w.sent, [])


class Gates(unittest.TestCase):
    def assert_nothing_written(self, responses, expect, status=0, **kw):
        code, summary, w, _ = go(responses, **kw)
        self.assertEqual(code, status)
        self.assertEqual(w.sent, [])
        self.assertIn(expect, summary)
        self.assertIn("Nothing was requested", summary)
        return summary

    def test_no_roster_on_the_default_branch_means_nothing_happens(self):
        self.assert_nothing_written(world(roster=None), "no approved roster yet")

    def test_no_config_means_nothing_happens(self):
        self.assert_nothing_written(world(config=None), "not configured")

    def test_mode_off(self):
        self.assert_nothing_written(world(config=dict(CONFIG, mode="off")), "switched off")

    def test_bad_config_fails_loudly_without_writing(self):
        for bad in ("{", json.dumps(dict(CONFIG, mode="yes")), json.dumps(dict(CONFIG, surprise=1)),
                    json.dumps(dict(CONFIG, accept=["draft-roster-never-names-people"])),
                    json.dumps(dict(CONFIG, max_new_requests=500)), json.dumps(dict(CONFIG, schema="other")),
                    json.dumps(dict(CONFIG, ledger_window=True)), json.dumps([1])):
            self.assert_nothing_written(world(config=bad), "Configuration problem", status=1)

    def test_synthetic_or_malformed_roster_on_the_default_branch_is_refused(self):
        self.assert_nothing_written(world(roster=SYNTHETIC), "synthetic", status=1)
        self.assert_nothing_written(world(roster=ROSTER_TEXT.replace("- fixture-r03", "- @fixture-r03", 1)),
                                    "Configuration problem", status=1)

    def test_unreadable_inputs_fail_closed(self):
        r = world()
        r[f"repos/{REPO}/branches/main"] = {"__error__": "gh: Server Error (HTTP 500)"}
        self.assert_nothing_written(r, "Could not read the routing inputs")
        r = world()
        r[f"repos/{REPO}/contents/{rp.ROSTER_DOC_PATH}?ref={MAIN}"] = {"__error__": "gh: Server Error (HTTP 502)"}
        self.assert_nothing_written(r, "Could not read the routing inputs")

    def test_draft_closed_or_other_base_is_not_routed(self):
        for pr in (pull(draft=True), pull(state="closed")):
            code, summary, w, _ = go(world(pr=pr))
            self.assertEqual((code, w.sent), (0, []))
            self.assertIn("Not routed", summary)
        self.assert_nothing_written(world(pr=pull(base="release")), "base branch is not")

    def test_roster_and_config_are_read_at_the_recorded_default_branch_commit(self):
        _, _, _, fake = go(world())
        contents = [c for c in fake.calls if "/contents/" in c]
        self.assertTrue(contents)
        self.assertTrue(all(c.endswith(f"?ref={MAIN}") for c in contents))


class Live(unittest.TestCase):
    def test_requests_a_subject_reviewer_and_an_outside_second_reader(self):
        code, summary, w, _ = go(world())
        self.assertEqual(code, 0)
        self.assertEqual(len(w.reviewers), 2)
        subject, second = w.reviewers
        self.assertIn(subject, ROSTER.area(MECH).members)
        self.assertFalse(ROSTER.areas_of(second) & {MECH})
        self.assertEqual([m for m, _, _ in w.comments], ["POST"])
        body = w.comments[0][2]
        self.assertTrue(body.startswith(ra.MARKER))
        self.assertIn(f"requested `{subject}`", body)
        self.assertIn(f"requested `{second}`", body)
        self.assertIn("Mechanism design", body)
        self.assertIn("Requests sent: 2", summary)
        self.assertIn("availability-roster-default, ledger-public-only", summary)

    def test_same_inputs_give_the_same_requests(self):
        self.assertEqual(go(world())[2].sent, go(world())[2].sent)

    def test_each_person_is_requested_once_in_one_call_each(self):
        w = go(world(files=[lean("MathEconLib/Mechanism/A.lean"), lean("CONTRIBUTING.md")]))[2]
        self.assertEqual(len(w.reviewers), len(set(w.reviewers)))
        self.assertTrue(all(len(p["reviewers"]) == 1 for _, path, p in w.sent if path.endswith("requested_reviewers")))

    def test_author_is_never_requested(self):
        for author in ROSTER.members:
            w = go(world(pr=pull(author=author), files=[lean("MathEconLib/Mechanism/A.lean"), lean("README.md")]))[2]
            self.assertNotIn(author, w.reviewers)

    def test_confirmed_core_docs_change_requests_every_listed_core_reviewer(self):
        w = go(world(files=[lean("CONTRIBUTING.md")]), core_docs_group=True)[2]
        self.assertTrue(set(ROSTER.area(CORE).members) <= set(w.reviewers))

    def test_core_docs_group_waits_for_a_maintainer(self):
        core = set(ROSTER.area(CORE).members)
        code, summary, w, _ = go(world(files=[lean("CONTRIBUTING.md")]))
        self.assertEqual(code, 0)
        self.assertFalse(core & set(w.reviewers))
        self.assertEqual(len(w.reviewers), 1)  # the second reader
        body = w.comments[0][2]
        self.assertTrue(body.startswith(ra.MARKER + "\n"))
        self.assertIn("- Core docs: this PR changes a core process document.", body)
        self.assertIn("run the router with `core_docs_group`", body)
        self.assertIn("a maintainer decides whether this change needs the core docs group", body)
        for m in core:
            self.assertNotIn(m, body)
        # A maintainer confirms on a rerun: the group is requested, and nothing else is added.
        left = {"id": 91, "user": user(ra.BOT, bot=True), "body": body}
        again = go(world(files=[lean("CONTRIBUTING.md")], comments=[left]), core_docs_group=True)[2]
        self.assertEqual(set(again.reviewers), core)
        self.assertEqual(again.comments[0][0], "PATCH")
        # The same rerun without the confirmation adds nobody.
        self.assertEqual(go(world(files=[lean("CONTRIBUTING.md")], comments=[left]))[2].reviewers, [])

    def test_core_docs_group_run_requests_only_the_group_on_a_first_pass_too(self):
        core = set(ROSTER.area(CORE).members)
        files = [lean("CONTRIBUTING.md")]
        first = go(world(files=files), core_docs_group=True)[2]
        self.assertEqual(set(first.reviewers), core)
        body = first.comments[0][2]
        self.assertTrue(body.startswith(ra.MARKER_INCOMPLETE))
        self.assertIn("this run was for the core docs group only; run the router again to fill this", body)
        # An ordinary run then fills the role the group run left open, and asks nobody twice.
        asked = [requested_event(m, "2026-12-14T01:00:00Z", actor=ra.BOT) for m in sorted(core)]
        left = {"id": 91, "user": user(ra.BOT, bot=True), "body": body}
        again = go(world(pr=pull(requested=sorted(core)), files=files, timeline=asked, comments=[left]))[2]
        self.assertEqual(len(again.reviewers), 1)
        self.assertFalse(core & set(again.reviewers))
        self.assertTrue(again.comments[0][2].startswith(ra.MARKER + "\n"))
        # The same holds after an incomplete pass that requested nobody.
        blank = {"id": 91, "user": user(ra.BOT, bot=True), "body": ra.MARKER_INCOMPLETE + "\n**Reviewer routing**\n"}
        self.assertEqual(set(go(world(files=files, comments=[blank]), core_docs_group=True)[2].reviewers), core)

    def test_incidental_core_docs_edit_requests_the_subject_reviewer_only(self):
        files = [lean("MathEconLib/Mechanism/A.lean"), lean("README.md")]
        w = go(world(pr=dict(pull(), changed_files=2), files=files))[2]
        self.assertEqual(len(w.reviewers), 2)  # subject and second reader
        self.assertIn(w.reviewers[0], ROSTER.area(MECH).members + ROSTER.area(CORE).members)
        self.assertIn("- Core docs: this PR changes a core process document.", w.comments[0][2])

    def test_reviewer_with_a_topic_limit_is_never_requested(self):
        keep = ROSTER.area(MECH).members[0]
        lines, area = [], None
        for line in ROSTER_TEXT.splitlines():
            if line.startswith("### "):
                area = line[4:].strip()
            lines.append(line)
            if area == "Mechanism design" and line.startswith("- ") and line[2:].strip() != keep:
                lines += ["", "  Review only single-item settings.", ""]
        roster = "\n".join(lines) + "\n"
        limited = rp.parse_roster_md(roster, "approved", {}).topic_limited
        self.assertEqual(limited, frozenset(ROSTER.area(MECH).members) - {keep})
        for n in range(3):
            w = go(world(roster=roster, pr=dict(pull(), created_at=f"2026-12-1{n}T00:00:00Z")))[2]
            self.assertIn(keep, w.reviewers)
            self.assertFalse(limited & set(w.reviewers))
            body = w.comments[0][2]
            self.assertIn("a listed reviewer with a topic limit was not requested", body)
            for m in limited:
                self.assertNotIn(m, body)
        self.assertNotIn("topic limit", go(world())[2].comments[0][2])

    def test_core_docs_subject_is_covered_only_by_a_request_that_went_out(self):
        core = sorted(ROSTER.area(CORE).members)
        files = [lean("CONTRIBUTING.md")]
        sent = go(world(files=files), core_docs_group=True)[2]
        self.assertIn("covered by the core docs reviewers", sent.comments[0][2])
        for resp, writes in ((world(files=files), Writes(fail=core)),
                             (world(files=files, config=dict(CONFIG, max_new_requests=2)), None)):
            body = go(resp, core_docs_group=True, writes=writes)[2].comments[0][2]
            self.assertNotIn("covered by", body)
            self.assertIn("needs a maintainer (no core docs reviewer was requested)", body)
        one_left = go(world(files=files), core_docs_group=True, writes=Writes(fail=core[1:]))[2].comments[0][2]
        self.assertIn("covered by the core docs reviewers", one_left)
        dry = go(world(files=files, config=dict(CONFIG, mode="dry-run")), core_docs_group=True)[1]
        self.assertIn("covered by the core docs reviewers", dry)

    def test_request_limit_stops_everything(self):
        code, summary, w, _ = go(world(files=[lean("CONTRIBUTING.md")], config=dict(CONFIG, max_new_requests=2)),
                                 core_docs_group=True)
        self.assertEqual(w.reviewers, [])
        self.assertIn("above the limit of 2", summary)
        self.assertEqual(len(w.comments), 1)  # the maintainers are told

    def test_no_pull_request_text_and_no_mention_reaches_the_output(self):
        nasty = lean("MathEconLib/Mechanism/@evil`x](http://e.example)<b>.lean", status="renamed",
                     previous_filename="MathEconLib/Mechanism/Old.lean")
        code, summary, w, _ = go(world(files=[nasty]))
        for text in [summary] + [b for _, _, b in w.comments]:
            self.assertNotIn("@", text)
            self.assertNotIn("IGNORE", text)
            self.assertNotIn("rm -rf", text)
            self.assertNotIn("http", text)
            self.assertNotIn("<b>", text)
        self.assertIn("module-rename", w.comments[0][2])

    def test_report_helpers_neutralise_untrusted_text_themselves(self):
        out = ra.code("@team `x` [l](http://e.example) <b> \n# h")
        self.assertEqual((out[0], out[-1]), ("`", "`"))
        for ch in "@`[]()<>:#\n":
            self.assertNotIn(ch, out[1:-1].replace(">", "") if ch == ">" else out[1:-1])
        self.assertNotIn("@", ra.plain("subject-unclear: @someone"))

    def test_report_never_lists_pools_or_who_is_away(self):
        subject = go(world())[2].reviewers[0]
        code, summary, w, _ = go(world(), env={"REVIEWER_ROUTER_AWAY": f"{subject.upper()}, not-a-member"})
        self.assertNotIn(subject, w.reviewers)
        self.assertEqual(len(w.reviewers), 2)
        for text in [summary] + [b for _, _, b in w.comments]:
            self.assertNotIn(subject, text)
            self.assertNotIn("away", text.lower())
            self.assertNotIn("pool", text.lower())
            self.assertEqual(sum(m in text for m in ROSTER.members), 2)

    def test_away_core_reviewer_is_not_requested_by_the_fan_out(self):
        away = ROSTER.area(CORE).members[0]
        w = go(world(files=[lean("CONTRIBUTING.md")]), env={"REVIEWER_ROUTER_AWAY": away}, core_docs_group=True)[2]
        self.assertNotIn(away, w.reviewers)
        self.assertEqual(set(ROSTER.area(CORE).members) - {away}, set(w.reviewers) & set(ROSTER.area(CORE).members))

    def test_least_recently_requested_uses_recent_pull_requests(self):
        members = ROSTER.area(MECH).members
        rested = members[2]
        others = {n: [requested_event(m, f"2026-12-1{n}T00:00:00Z")] for n, m in zip((1, 2, 3, 4), [m for m in members if m != rested])}
        w = go(world(others=others))[2]
        self.assertEqual(w.reviewers[0], rested)

    def test_people_already_on_the_pull_request_keep_their_role(self):
        holder = ROSTER.area(MECH).members[1]
        tl = [requested_event(holder, "2026-12-14T01:00:00Z")]
        w = go(world(pr=pull(requested=[holder]), timeline=tl))[2]
        self.assertNotIn(holder, w.reviewers)
        self.assertEqual(len(w.reviewers), 1)
        self.assertFalse(ROSTER.areas_of(w.reviewers[0]) & {MECH})
        self.assertIn(f"`{holder}` is already on this PR", w.comments[0][2])

    def test_removed_request_is_never_made_again(self):
        first = go(world())[2].reviewers[0]
        tl = [requested_event(first, "2026-12-14T01:00:00Z"),
              requested_event(first, "2026-12-14T02:00:00Z", actor=first, event="review_request_removed")]
        self.assertNotIn(first, go(world(timeline=tl))[2].reviewers)

    def test_rerun_adds_nobody_unless_reopened(self):
        first = go(world())[2].reviewers
        tl = [requested_event(first[0], "2026-12-14T01:00:00Z", actor=ra.BOT)]
        resp = world(pr=pull(requested=[first[0]]), timeline=tl)
        code, summary, w, _ = go(resp)
        self.assertEqual(w.reviewers, [])
        self.assertIn("Second reader: no request sent (already routed once", summary)
        self.assertEqual(sum(m in summary for m in ROSTER.members), 1)  # only the holder is named
        dry = go(resp, mode_cap="dry-run")[1]
        self.assertNotIn("would request", dry)
        self.assertIn("would request", go(resp, mode_cap="dry-run", reopen=True)[1])
        w = go(resp, reopen=True)[2]
        self.assertEqual(len(w.reviewers), 1)
        self.assertNotIn(first[0], w.reviewers)

    def test_live_pass_that_requests_nobody_is_still_remembered(self):
        unclear = [lean("MathEconLib/Mechanism/A.lean"), lean("MathEconLib/Matching/B.lean")]
        first = go(world(files=unclear))[2]
        self.assertEqual(first.reviewers, [])
        self.assertEqual([m for m, _, _ in first.comments], ["POST"])
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": first.comments[0][2]}
        later = world(comments=[mine])  # the author narrowed the PR to one area
        self.assertEqual(go(later)[2].reviewers, [])
        self.assertEqual(len(go(later, reopen=True)[2].reviewers), 2)

    def test_first_live_pass_always_leaves_its_comment(self):
        w = go(world(files=[lean("MathEconLib/Matching/B.lean")]))[2]
        self.assertEqual(len(w.reviewers), 2)
        self.assertEqual([m for m, _, _ in w.comments], ["POST"])
        self.assertNotIn("needs a maintainer", w.comments[0][2])

    def test_unreadable_comment_list_is_treated_as_a_rerun(self):
        resp = world()
        resp[f"repos/{REPO}/issues/{N}/comments?per_page=100&page=1"] = {"__error__": "gh: Server Error (HTTP 500)"}
        code, summary, w, _ = go(resp)
        self.assertEqual(w.sent, [])
        self.assertIn("treated as a rerun", summary)

    def test_partly_read_comment_list_never_turns_an_incomplete_pass_into_a_finished_one(self):
        def filler(i):
            return {"id": i, "user": user("someone"), "body": "x"}

        def page_two_fails(body):
            resp = world(comments=[filler(i) for i in range(1, 100)] + [{"id": 91, "user": user(ra.BOT, bot=True), "body": body}])
            resp[f"repos/{REPO}/issues/{N}/comments?per_page=100&page=2"] = {"__error__": "gh: Server Error (HTTP 500)"}
            return go(resp)[2]

        w = page_two_fails(ra.MARKER_INCOMPLETE + "\n**Reviewer routing**\n")
        self.assertEqual(w.reviewers, [])
        self.assertEqual([m for m, _, _ in w.comments], ["PATCH"])
        kept = w.comments[0][2]
        self.assertTrue(kept.startswith(ra.MARKER_INCOMPLETE))
        self.assertIn("treated as a rerun", kept)
        # Once the list is readable again an ordinary run routes.
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": kept}
        self.assertEqual(len(go(world(comments=[mine]))[2].reviewers), 2)
        # An earlier finished pass keeps its marker through the same failure.
        done = go(world())[2].comments[0][2]
        w = page_two_fails(done)
        self.assertEqual(w.reviewers, [])
        self.assertTrue(all(b.startswith(ra.MARKER + "\n") for _, _, b in w.comments))

    def test_request_by_a_person_does_not_count_as_an_earlier_routing(self):
        holder = ROSTER.area(MECH).members[1]
        tl = [requested_event(holder, "2026-12-14T01:00:00Z", actor="maintainer")]
        self.assertEqual(len(go(world(pr=pull(requested=[holder]), timeline=tl))[2].reviewers), 1)

    def test_unclear_subject_goes_to_a_maintainer(self):
        files = [lean("MathEconLib/Mechanism/A.lean"), lean("MathEconLib/Matching/B.lean")]
        code, summary, w, _ = go(world(files=files))
        self.assertEqual(w.reviewers, [])
        body = w.comments[0][2]
        self.assertIn("Subject review: needs a maintainer (the changed paths fall in several areas)", body)
        self.assertIn("Second reader: needs a maintainer", body)

    def test_unmapped_directory_goes_to_a_maintainer(self):
        code, summary, w, _ = go(world(files=[lean("MathEconLib/Taxation/A.lean")]))
        self.assertEqual(w.reviewers, [])
        self.assertIn("not in any listed area", w.comments[0][2])

    def test_unreadable_request_history_names_nobody(self):
        resp = world(others={3: []})
        resp[f"repos/{REPO}/issues/3/timeline?per_page=100&page=1"] = {"__error__": "gh: Server Error (HTTP 500)"}
        code, summary, w, _ = go(resp)
        self.assertEqual(w.reviewers, [])
        self.assertIn("request history", w.comments[0][2])

    def test_request_history_cut_off_at_the_page_cap_names_nobody(self):
        page = [{"event": "committed"}] * 100
        resp = world(others={3: page})
        saved, ra.LEDGER_TIMELINE_PAGES = ra.LEDGER_TIMELINE_PAGES, 1
        try:
            code, summary, w, _ = go(resp)
        finally:
            ra.LEDGER_TIMELINE_PAGES = saved
        self.assertEqual(w.reviewers, [])
        self.assertIn("could not be read in full", w.comments[0][2])
        resp[f"repos/{REPO}/issues/3/timeline?per_page=100&page=2"] = [requested_event(R[1], "2026-12-10T00:00:00Z")]
        self.assertEqual(len(go(resp)[2].reviewers), 2)  # all pages read: usable

    def test_missing_tie_break_salt_names_nobody_on_a_tie(self):
        cfg = {k: v for k, v in CONFIG.items() if not k.startswith("tiebreak")}
        code, summary, w, _ = go(world(config=cfg))
        self.assertEqual(w.reviewers, [])
        body = w.comments[0][2]
        self.assertIn("a tie could not be broken", body)
        self.assertEqual(len(go(world(config=cfg), env={"REVIEWER_ROUTER_SALT": "from-a-secret"})[2].reviewers), 2)
        # The pass named nobody, so it is not finished: once the salt is there a rerun routes.
        self.assertTrue(body.startswith(ra.MARKER_INCOMPLETE))
        left = {"id": 91, "user": user(ra.BOT, bot=True), "body": body}
        again = go(world(config=cfg, comments=[left]), env={"REVIEWER_ROUTER_SALT": "from-a-secret"})[2]
        self.assertEqual(len(again.reviewers), 2)

    def test_rerun_completes_a_pass_that_requested_some_people_and_left_a_slot_open(self):
        first = go(world())[2]
        subject = first.reviewers[0]
        self.assertEqual(len(first.reviewers), 2)
        asked = [requested_event(subject, "2026-12-14T01:00:00Z", actor=ra.BOT)]

        def rerun(marker):
            left = [{"id": 91, "user": user(ra.BOT, bot=True), "body": marker + "\n**Reviewer routing**\n"}] if marker else []
            return go(world(pr=pull(requested=[subject]), timeline=asked, comments=left))[2].reviewers

        self.assertEqual(rerun(ra.MARKER), [])  # finished: needs reopen
        self.assertEqual(rerun(None), [])  # the router's requests alone also count
        filled = rerun(ra.MARKER_INCOMPLETE)  # unfinished: the open slot is filled, nobody is asked twice
        self.assertEqual(len(filled), 1)
        self.assertNotIn(subject, filled)

    def test_without_accepted_assumptions_nobody_is_named(self):
        code, summary, w, _ = go(world(config=dict(CONFIG, accept=[])))
        self.assertEqual(w.reviewers, [])
        self.assertIn("needs a maintainer", w.comments[0][2])

    def test_failed_request_is_reported_and_the_rest_still_go(self):
        first = go(world())[2].reviewers
        w = Writes(fail=[first[0]])
        code, summary, w, _ = go(world(), writes=w)
        self.assertEqual(code, 0)
        self.assertEqual(w.reviewers, first)  # both were attempted
        body = w.comments[0][2]
        self.assertIn(f"could not request `{first[0]}`", body)
        self.assertIn(f"requested `{first[1]}`", body)
        self.assertIn("Requests sent: 1", summary)

    def test_timed_out_request_is_reported_and_the_rest_still_go(self):
        first = go(world())[2].reviewers
        code, summary, w, _ = go(world(), writes=Writes(hang=[first[0]]))
        self.assertEqual(code, 0)
        self.assertEqual(w.reviewers, first)
        body = w.comments[0][2]
        self.assertIn(f"could not request `{first[0]}`", body)
        self.assertIn(f"requested `{first[1]}`", body)
        self.assertIn("Requests sent: 1", summary)

    def test_read_that_times_out_or_cannot_start_is_an_ordinary_failed_read(self):
        def hang(argv, **_kw):
            raise subprocess.TimeoutExpired(argv, 120)

        def missing(argv, **_kw):
            raise FileNotFoundError("gh")

        for runner in (hang, missing):
            with self.assertRaises(ra.ApiError):
                ra.GhRead(runner=runner).get(f"repos/{REPO}/pulls/{N}")

    def test_pull_request_that_keeps_changing_gets_no_requests(self):
        resp = world()
        moved = pull(head="9" * 40)
        resp[f"repos/{REPO}/pulls/{N}"] = {"__sequence__": [pull(), pull(), moved, moved, moved, pull(), pull()]}
        code, summary, w, _ = go(resp)
        self.assertEqual(w.reviewers, [])
        self.assertIn("kept changing", summary)

    def test_head_moving_during_every_read_is_reported_and_nothing_is_written(self):
        resp = world()
        resp[f"repos/{REPO}/pulls/{N}"] = {"__sequence__": [pull(), pull(head="8" * 40), pull(), pull(head="9" * 40)]}
        code, summary, w, _ = go(resp)
        self.assertEqual(w.sent, [])
        self.assertIn("Not routed: head-moved", summary)
        self.assertIn("kept changing", summary)

    def test_change_between_snapshot_and_write_is_retried_once(self):
        resp = world()
        late = pull(requested=[ROSTER.area(MECH).members[0]])
        resp[f"repos/{REPO}/pulls/{N}"] = {"__sequence__": [pull(), pull(), late]}
        w = go(resp)[2]
        self.assertNotIn(ROSTER.area(MECH).members[0], w.reviewers)
        self.assertEqual(len(w.reviewers), 1)

    def test_retarget_or_base_change_before_the_write_is_caught(self):
        resp = world()
        resp[f"repos/{REPO}/pulls/{N}"] = {"__sequence__": [pull(), pull(), pull(base="release")]}
        code, summary, w, _ = go(resp)
        self.assertEqual(w.sent, [])
        self.assertIn("base branch is not", summary)
        resp = world()
        newer = pull(base_sha="3" * 40)
        resp[f"repos/{REPO}/pulls/{N}"] = {"__sequence__": [pull(), pull(), newer]}
        w = go(resp)[2]
        self.assertEqual(len(w.reviewers), 2)  # retried on the new base and then stable

    def test_request_removed_while_routing_is_seen_before_the_write(self):
        first = go(world())[2].reviewers[0]
        tl = [requested_event(first, "2026-12-14T01:00:00Z", actor="maintainer"),
              requested_event(first, "2026-12-14T01:00:05Z", actor="maintainer", event="review_request_removed")]
        resp = world()  # the pending list is unchanged; only the request history shows the removal
        resp[f"repos/{REPO}/issues/{N}/timeline?per_page=100&page=1"] = {"__sequence__": [[], tl]}
        w = go(resp)[2]
        self.assertNotIn(first, w.reviewers)
        self.assertEqual(len(w.reviewers), 2)

    def test_abandoned_pass_leaves_no_finished_marker_and_a_rerun_still_routes(self):
        resp = world()
        a, b, c = pull(), pull(requested=[R[5]]), pull(requested=[R[5], R[8]])
        resp[f"repos/{REPO}/pulls/{N}"] = {"__sequence__": [a, a, b, b, b, b, c]}
        code, summary, w, _ = go(resp)
        self.assertEqual(w.reviewers, [])
        body = w.comments[0][2]
        self.assertTrue(body.startswith(ra.MARKER_INCOMPLETE))
        self.assertFalse(body.startswith(ra.MARKER))
        self.assertIn("kept changing", body)
        left = {"id": 91, "user": user(ra.BOT, bot=True), "body": body}
        again = go(world(comments=[left]))[2]
        self.assertEqual(len(again.reviewers), 2)
        self.assertEqual([(m, p) for m, p, _ in again.comments], [("PATCH", f"repos/{REPO}/issues/comments/91")])
        self.assertTrue(again.comments[0][2].startswith(ra.MARKER))

    def test_pass_starved_of_request_history_does_not_block_a_rerun(self):
        resp = world(others={3: []})
        resp[f"repos/{REPO}/issues/3/timeline?per_page=100&page=1"] = {"__error__": "gh: Server Error (HTTP 500)"}
        body = go(resp)[2].comments[0][2]
        self.assertTrue(body.startswith(ra.MARKER_INCOMPLETE))
        left = {"id": 91, "user": user(ra.BOT, bot=True), "body": body}
        self.assertEqual(len(go(world(comments=[left]))[2].reviewers), 2)

    def test_incomplete_rerun_keeps_the_finished_marker_of_an_earlier_pass(self):
        unclear = [lean("MathEconLib/Mechanism/A.lean"), lean("MathEconLib/Matching/B.lean")]
        first = go(world(files=unclear))[2].comments[0][2]
        self.assertTrue(first.startswith(ra.MARKER))
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": first}
        starved = world(comments=[mine], others={3: []})  # the PR is routable now, but history is unreadable
        starved[f"repos/{REPO}/issues/3/timeline?per_page=100&page=1"] = {"__error__": "gh: Server Error (HTTP 500)"}
        w = go(starved)[2]
        self.assertEqual(w.reviewers, [])
        self.assertEqual([m for m, _, _ in w.comments], ["PATCH"])
        kept = w.comments[0][2]
        self.assertTrue(kept.startswith(ra.MARKER))
        self.assertIn("request history", kept)
        recovered = world(comments=[dict(mine, body=kept)])
        self.assertEqual(go(recovered)[2].reviewers, [])  # still needs reopen
        self.assertEqual(len(go(recovered, reopen=True)[2].reviewers), 2)

    def test_draft_conversion_during_the_final_read_stops_the_write(self):
        resp = world()
        ready, draft = pull(), pull(draft=True)
        resp[f"repos/{REPO}/pulls/{N}"] = {"__sequence__": [ready, ready, ready, draft]}
        code, summary, w, _ = go(resp)
        self.assertEqual(w.sent, [])
        self.assertIn("Not routed", summary)

    def test_pass_with_an_unreadable_file_list_does_not_block_a_rerun(self):
        resp = world()
        resp[f"repos/{REPO}/pulls/{N}/files?per_page=100&page=1"] = {"__error__": "gh: Server Error (HTTP 500)"}
        w = go(resp)[2]
        self.assertEqual(w.reviewers, [])
        body = w.comments[0][2]
        self.assertTrue(body.startswith(ra.MARKER_INCOMPLETE))
        self.assertIn("changed-file list could not be read in full", body)
        left = {"id": 91, "user": user(ra.BOT, bot=True), "body": body}
        self.assertEqual(len(go(world(comments=[left]))[2].reviewers), 2)

    def test_gaps_that_do_not_affect_selection_still_finish_the_pass(self):
        resp = world()
        resp[f"repos/{REPO}/pulls/{N}/commits?per_page=100&page=1"] = {"__error__": "gh: Server Error (HTTP 500)"}
        w = go(resp)[2]
        self.assertEqual(len(w.reviewers), 2)
        self.assertTrue(w.comments[0][2].startswith(ra.MARKER))

    def test_pass_that_requests_nobody_is_also_revalidated_before_its_comment(self):
        resp = world(files=[lean("MathEconLib/Taxation/A.lean")])  # unmapped: nothing to request
        resp[f"repos/{REPO}/pulls/{N}"] = {"__sequence__": [pull(), pull(), pull(draft=True)]}
        code, summary, w, _ = go(resp)
        self.assertEqual(w.sent, [])  # no finished marker is left on a pull request that went back to draft
        self.assertIn("Not routed", summary)

    def test_request_reviewed_and_then_removed_still_counts_as_a_recent_request(self):
        members = ROSTER.area(MECH).members
        x = members[0]
        others = {n: [requested_event(m, f"2026-12-0{n}T00:00:00Z")] for n, m in zip((1, 2, 3, 4), members[1:])}
        others[5] = [
            requested_event(x, "2026-12-10T00:00:00Z"),
            {"event": "reviewed", "user": user(x), "submitted_at": "2026-12-11T00:00:00Z", "state": "commented"},
            {"event": "reviewed", "user": user("helper[bot]", bot=True), "submitted_at": "2026-12-11T01:00:00Z"},
            requested_event(x, "2026-12-12T00:00:00Z", actor="maintainer", event="review_request_removed"),
        ]
        self.assertEqual(go(world(others=others))[2].reviewers[0], members[1])  # the oldest request, not x
        others[5] = [others[5][0], others[5][3]]  # removed before any review: the request does not count
        self.assertEqual(go(world(others=others))[2].reviewers[0], x)

    def test_existing_router_comment_is_updated_in_place(self):
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": ra.MARKER + "\nold"}
        forged = {"id": 90, "user": user("outsider"), "body": ra.MARKER + "\nforged"}
        w = go(world(comments=[forged, mine]))[2]
        self.assertEqual([(m, p) for m, p, _ in w.comments], [("PATCH", f"repos/{REPO}/issues/comments/91")])
        w = go(world(comments=[forged]))[2]
        self.assertEqual([(m, p) for m, p, _ in w.comments], [("POST", f"repos/{REPO}/issues/{N}/comments")])

    def test_layer_graph_from_the_checkout_flags_a_new_cross_layer_import(self):
        with tempfile.TemporaryDirectory() as root:
            for rel, text in (("MathEconLib/Mechanism/A.lean", "import MathEconLib.GameTheory.Basic\n"),
                              ("MathEconLib/GameTheory/Basic.lean", "import Mathlib\n")):
                path = Path(root, rel)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            graph = ra.local_layer_graph(root)
            self.assertEqual(graph["edges"], [("Mechanism", "GameTheory")])
            f = lean("MathEconLib/Mechanism/A.lean", patch="@@ -1 +1,2 @@\n+import MathEconLib.Auction.Basic\n")
            body = go(world(files=[f]), repo_dir=root)[2].comments[0][2]
            self.assertIn("cross-layer-import", body)
            self.assertIn("a maintainer decides", body)
            self.assertIsNone(ra.local_layer_graph(str(Path(root, "missing"))))


class DryRun(unittest.TestCase):
    def test_dry_run_mode_writes_nothing_and_says_what_it_would_do(self):
        live = go(world())[2].reviewers
        for kw, cfg in (({}, dict(CONFIG, mode="dry-run")), ({"mode_cap": "dry-run"}, CONFIG)):
            code, summary, w, _ = go(world(config=cfg), show_names=True, **kw)
            self.assertEqual(w.sent, [])
            self.assertIn("dry run: nothing was requested", summary)
            for m in live:
                self.assertIn(f"would request `{m}`", summary)

    def test_dry_run_output_withholds_proposed_names_unless_asked_locally(self):
        code, summary, w, _ = go(world(), mode_cap="dry-run")
        self.assertEqual(summary.count("would request a reviewer (name withheld)"), 2)
        self.assertFalse(any(m in summary for m in ROSTER.members))
        holder = ROSTER.area(MECH).members[1]
        tl = [requested_event(holder, "2026-12-14T01:00:00Z")]
        summary = go(world(pr=pull(requested=[holder]), timeline=tl), mode_cap="dry-run")[1]
        self.assertEqual([m for m in ROSTER.members if m in summary], [holder])  # already public on the PR

    def test_workflow_never_asks_for_names(self):
        text = (RepositoryFiles.ROOT / ".github/workflows/reviewer_router.yaml").read_text(encoding="utf-8")
        self.assertNotIn("--show-names", text)
        self.assertNotIn("--decision-out", text)

    def test_mode_cap_never_strengthens_the_configured_mode(self):
        code, summary, w, _ = go(world(config=dict(CONFIG, mode="dry-run")), mode_cap="live")
        self.assertEqual(w.sent, [])
        code, summary, w, _ = go(world(config=dict(CONFIG, mode="off")), mode_cap="live")
        self.assertEqual(w.sent, [])


class RepositoryFiles(unittest.TestCase):
    ROOT = Path(__file__).resolve().parents[2]

    def test_committed_config_is_valid(self):
        cfg = ra.parse_config((self.ROOT / ra.CONFIG_PATH).read_text(encoding="utf-8"))
        self.assertIn(cfg["mode"], ra.MODES)

    def test_workflow_never_references_pull_request_content(self):
        text = (self.ROOT / ".github/workflows/reviewer_router.yaml").read_text(encoding="utf-8")
        self.assertIn("pull_request_target", text)
        for forbidden in ("pull_request.head", "pull_request.title", "pull_request.body", "head_ref", "refs/pull/"):
            self.assertNotIn(forbidden, text)
        self.assertIn("persist-credentials: false", text)
        self.assertIn("permissions: {}", text)

    def test_core_docs_group_can_only_be_confirmed_by_a_manual_run(self):
        text = (self.ROOT / ".github/workflows/reviewer_router.yaml").read_text(encoding="utf-8")
        self.assertIn("CORE_DOCS_GROUP: ${{ github.event_name == 'workflow_dispatch' && inputs.core_docs_group }}", text)
        self.assertIn('if [ "$CORE_DOCS_GROUP" = "true" ]; then args+=(--core-docs-group); fi', text)
        self.assertEqual(text.count("--core-docs-group"), 1)


if __name__ == "__main__":
    unittest.main()
