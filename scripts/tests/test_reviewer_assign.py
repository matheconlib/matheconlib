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
        f"repos/{REPO}/pulls?state=all&sort=updated&direction=desc&per_page=100": [{"number": N}] + [{"number": n} for n in others],
        f"repos/{REPO}/{ra.DESIGN_LISTING}": [],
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

    def __init__(self, fail=(), hang=(), fail_comments=False, fail_saves=False):
        self.sent, self.fail, self.hang = [], {x.lower() for x in fail}, {x.lower() for x in hang}
        self.fail_comments, self.fail_saves = fail_comments, fail_saves
        self.client = ra.GhWrite(REPO, N, runner=self._run)

    def _run(self, argv, input=None, **_kw):
        payload = json.loads(input)
        self.sent.append((argv[3], argv[4], payload))
        if any(x.lower() in self.hang for x in payload.get("reviewers", [])):
            raise subprocess.TimeoutExpired(argv, 120)
        bad = any(x.lower() in self.fail for x in payload.get("reviewers", []))
        if "body" in payload and (self.fail_comments or (self.fail_saves and '"sending":true' in payload["body"])):
            return types.SimpleNamespace(returncode=1, stdout="", stderr="gh: Server Error (HTTP 502)")
        made = json.dumps({"id": 91}) if argv[3] == "POST" and "body" in payload else ""
        return types.SimpleNamespace(returncode=1 if bad else 0, stdout=made, stderr="gh: Unprocessable (HTTP 422)" if bad else "")

    @property
    def reviewers(self):
        return [p["reviewers"][0].lower() for m, path, p in self.sent if path.endswith("/requested_reviewers")]

    @property
    def comments(self):
        return [(m, path, p["body"]) for m, path, p in self.sent if "/comments" in path]

    @property
    def body(self):
        """The router's comment after the pass: the last one written, or the one it found and left alone."""
        return self.comments[-1][2] if self.comments else self.found


def left_by(w, **kw):
    """The world after the live pass ``w``: its requests are on the pull request, and so is its comment."""
    asked = [requested_event(m, "2026-12-14T01:00:00Z", actor=ra.BOT) for m in w.reviewers]
    mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": w.comments[-1][2]}
    return world(pr=kw.pop("pr", None) or pull(requested=w.reviewers), timeline=asked, comments=[mine], **kw)


REOPEN_NOTE = "The proof changed after review."


def go(responses, env=None, **kw):
    w = kw.pop("writes", None) or Writes()
    listed = responses.get(f"repos/{REPO}/issues/{N}/comments?per_page=100&page=1")
    if isinstance(listed, dict) and "__sequence__" in listed:
        listed = listed["__sequence__"][-1]  # as the pass last read it
    mine = [c for c in (listed if isinstance(listed, list) else [])
            if isinstance(c, dict) and (c.get("user") or {}).get("login") == ra.BOT]
    w.found = mine[0]["body"] if mine else None
    fake = Fake(copy.deepcopy(responses))
    if kw.get("reopen") and "reopen_note" not in kw:
        kw["reopen_note"] = REOPEN_NOTE  # a reopen needs a note; tests of that pass their own
    status, summary = ra.run(REPO, N, read=fake, write=w.client, env=env or {}, now=kw.pop("now", NOW), **kw)
    return status, summary, w, fake


class Transport(unittest.TestCase):
    def test_reads_are_get_only_and_allowlisted(self):
        ok = [f"repos/{REPO}", f"repos/{REPO}/branches/main", f"repos/{REPO}/contents/{ra.CONFIG_PATH}?ref={MAIN}",
              f"repos/{REPO}/contents/{rp.ROSTER_DOC_PATH}?ref={MAIN}", f"repos/{REPO}/contents/{ra.CODEOWNERS_PATH}?ref={MAIN}",
              f"repos/{REPO}/issues/7/comments?per_page=100&page=1", f"repos/{REPO}/pulls/7/files?per_page=100&page=1",
              "users/bocowgill"]
        for path in ok:
            self.assertEqual(ra.GhRead.argv(path)[:4], ["gh", "api", "--method", "GET"])
        calls = []
        client = ra.GhRead(runner=lambda *a, **k: calls.append(a))
        bad = [f"repos/{REPO}/contents/README.md?ref={MAIN}", f"repos/{REPO}/contents/{rp.ROSTER_DOC_PATH}",
               f"repos/{REPO}/contents/{rp.ROSTER_DOC_PATH}?ref=some-branch", f"repos/{REPO}/pulls/7/requested_reviewers",
               f"repos/{REPO}/actions/secrets", f"repos/{REPO}/collaborators", "user", f"repos/{REPO}/pulls/7 --method POST",
               f"repos/{REPO}/issues/7/comments", f"repos/{REPO}/branches/main/protection", "users/bocowgill/followers"]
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

    def test_manual_workflow_requires_current_merge_maintainer_id(self):
        env = {"GITHUB_EVENT_NAME": "workflow_dispatch", "GITHUB_REF": "refs/heads/main",
               "GITHUB_TRIGGERING_ACTOR": "dispatch-user", "GITHUB_ACTOR": "bocowgill"}
        for account_id in (13203488, 43812953, 129682319, None, []):
            with self.subTest(account_id=account_id):
                responses = dict(world(), **{"users/dispatch-user": {"id": account_id}})
                self.assert_nothing_written(responses, "restricted to merge maintainers", status=1,
                                            env=env, subject=MECH)
        for account_id in ra.MERGE_MAINTAINER_IDS:
            with self.subTest(account_id=account_id):
                responses = dict(world(), **{"users/dispatch-user": {"id": account_id}})
                status, _, w, _ = go(responses, env=env, subject=MECH)
                self.assertEqual(status, 0)
                self.assertTrue(w.sent)

    def test_manual_workflow_fails_closed_for_wrong_ref_or_lookup_failure(self):
        env = {"GITHUB_EVENT_NAME": "workflow_dispatch", "GITHUB_REF": "refs/heads/main",
               "GITHUB_TRIGGERING_ACTOR": "bocowgill"}
        responses = dict(world(), **{"users/bocowgill": {"id": 1121490}})
        self.assert_nothing_written(responses, "default-branch workflow", status=1,
                                    env=dict(env, GITHUB_REF="refs/heads/topic"))
        self.assert_nothing_written(world(), "Could not verify", status=1, env=env)
        self.assert_nothing_written(responses, "default-branch workflow", status=1,
                                    env=dict(env, GITHUB_TRIGGERING_ACTOR=""))

    def test_automatic_events_cannot_apply_manual_overrides(self):
        env = {"GITHUB_EVENT_NAME": "pull_request_target", "GITHUB_TRIGGERING_ACTOR": "outsider"}
        self.assert_nothing_written(world(), "authorized manual run", status=1, env=env, subject=MECH)
        status, _, w, _ = go(world(), env=env)
        self.assertEqual(status, 0)
        self.assertTrue(w.sent)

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

    def test_branch_name_cannot_end_the_hidden_record_line(self):
        name = "x-->@someone<!--y"  # a valid git branch name
        w = go(world(pr=pull(base=name, base_sha="5" * 40)))[2]
        body = w.comments[-1][2]
        line = [ln for ln in body.splitlines() if ln.startswith("<!-- reviewer-router:record ")]
        self.assertEqual(len(line), 1)
        self.assertEqual((line[0].count("<!--"), line[0].count("-->")), (1, 1))
        self.assertNotIn("@someone", body.replace(line[0], ""))
        self.assertEqual(record_of(body)["base"]["ref"], name)
        self.assertEqual(ra.parse_record(body)["line"], line[0])

    def test_draft_or_closed_is_not_routed(self):
        for pr in (pull(draft=True), pull(state="closed")):
            code, summary, w, _ = go(world(pr=pr))
            self.assertEqual((code, w.sent), (0, []))
            self.assertIn("Not routed", summary)

    def test_backlog_pull_never_writes(self):
        backlog = dict(pull(), labels=[{"name": "backlog"}])
        initial = go(world())[2]
        for reopen, refresh in ((None, False), ("subject", False), (None, True)):
            with self.subTest(reopen=reopen, refresh=refresh):
                responses = left_by(initial) if refresh or reopen else world()
                responses[f"repos/{REPO}/pulls/{N}"] = backlog
                code, summary, writes, _ = go(responses, reopen=reopen, refresh=refresh)
                self.assertEqual((code, writes.sent), (0, []))
                self.assertIn("Not routed: the pull request is in the backlog.", summary)

    def test_backlog_label_added_before_writing_discards_the_routing_plan(self):
        responses = world()
        path = f"repos/{REPO}/pulls/{N}"
        open_pull = responses[path]
        backlog = dict(open_pull, labels=[{"name": "backlog"}])
        responses[path] = {"__sequence__": [open_pull, open_pull, backlog]}
        code, summary, writes, _ = go(responses)
        self.assertEqual((code, writes.sent), (0, []))
        self.assertIn("Not routed: the pull request is in the backlog.", summary)

    def test_stacked_pull_request_is_routed_against_its_own_base(self):
        stacked = pull(base="feature/parent", base_sha="5" * 40)
        code, summary, w, fake = go(world(pr=stacked))
        self.assertEqual(w.reviewers, go(world())[2].reviewers)  # same files, same reviewers
        rec = record_of(w.comments[-1][2])
        self.assertEqual(rec["base"], {"ref": "feature/parent", "sha": "5" * 40})
        # The roster and the configuration still come from the default branch, never from the base branch.
        self.assertIn(f"repos/{REPO}/contents/{rp.ROSTER_DOC_PATH}?ref={MAIN}", fake.calls)
        self.assertFalse([c for c in fake.calls if "feature" in c])
        self.assertIn("dry run: nothing was requested", go(world(pr=stacked), mode_cap="dry-run")[1])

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
        # The record is saved first, then the requests go out, then the comment is completed.
        self.assertEqual([m for m, _, _ in w.comments], ["POST", "PATCH"])
        self.assertEqual([p.rsplit("/", 1)[-1] for _, p, _ in w.sent], ["comments", "requested_reviewers", "requested_reviewers", "91"])
        self.assertIn("Comment: posted.", summary)
        body = w.comments[-1][2]
        self.assertTrue(body.startswith(ra.MARKER))
        self.assertIn(f"awaiting `{subject}`", body)
        self.assertIn(f"awaiting `{second}`", body)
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
        # The usual subject review, by one reviewer from the area, and a second reader from outside it.
        self.assertEqual(len(w.reviewers), 2)
        (subject,) = core & set(w.reviewers)
        body = w.comments[-1][2]
        self.assertIn(f"- Subject review (Core Docs and Contributor Process): awaiting `{subject}`", body)
        self.assertTrue(body.startswith(ra.MARKER + "\n"))
        self.assertIn("- Core docs: this PR changes a core process document.", body)
        self.assertIn("run the router with `core_docs_group`", body)
        self.assertIn("A maintainer decides; to request the group", body)
        for m in core - {subject}:
            self.assertNotIn(m, body)
        # A maintainer confirms on a rerun: the rest of the group is requested, and nothing else is added.
        after = left_by(w, files=[lean("CONTRIBUTING.md")])
        again = go(after, core_docs_group=True)[2]
        self.assertEqual(set(again.reviewers), core - {subject})
        self.assertEqual(again.comments[0][0], "PATCH")
        # The same rerun without the confirmation adds nobody.
        self.assertEqual(go(after)[2].reviewers, [])

    def test_unconfirmed_core_docs_membership_is_distinct_from_a_group_request(self):
        a, b = ROSTER.area(CORE).members[:2]
        asked = [requested_event(m, "2026-12-14T00:30:00Z") for m in (a, b)]
        w = go(world(files=[lean("CONTRIBUTING.md")], pr=pull(requested=[a, b]), timeline=asked))[2]
        self.assertEqual(w.reviewers, [])
        record = record_of(w.body)
        self.assertEqual(record["core_docs"], [])
        self.assertEqual(record["roles"], {"subject": a, "second_reader": b})
        self.assertIn("Group members already on this PR (no group request this run)", w.body)
        self.assertIn(f"- Second reader: awaiting `{b}`", w.body)
        self.assertIn("not an independent read", w.body)

    def test_core_docs_group_run_requests_only_the_group_on_a_first_pass_too(self):
        core = set(ROSTER.area(CORE).members)
        files = [lean("CONTRIBUTING.md")]
        first = go(world(files=files), core_docs_group=True)[2]
        self.assertEqual(set(first.reviewers), core)
        body = first.comments[-1][2]
        self.assertTrue(body.startswith(ra.MARKER_INCOMPLETE))
        self.assertIn("this run was for other roles only; run the router again to fill this", body)
        # An ordinary run then fills the role the group run left open, and asks nobody twice.
        again = go(left_by(first, files=files))[2]
        self.assertEqual(len(again.reviewers), 1)
        self.assertFalse(core & set(again.reviewers))
        self.assertTrue(again.comments[-1][2].startswith(ra.MARKER + "\n"))
        # The same holds after an incomplete pass that requested nobody.
        blank = {"id": 91, "user": user(ra.BOT, bot=True), "body": ra.MARKER_INCOMPLETE + "\n**Reviewer routing**\n"}
        self.assertEqual(set(go(world(files=files, comments=[blank]), core_docs_group=True)[2].reviewers), core)

    def test_incidental_core_docs_edit_requests_the_subject_reviewer_only(self):
        files = [lean("MathEconLib/Mechanism/A.lean"), lean("README.md")]
        w = go(world(pr=dict(pull(), changed_files=2), files=files))[2]
        self.assertEqual(len(w.reviewers), 2)  # subject and second reader
        self.assertIn(w.reviewers[0], ROSTER.area(MECH).members + ROSTER.area(CORE).members)
        self.assertIn("- Core docs: this PR changes a core process document.", w.comments[-1][2])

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
            body = w.comments[-1][2]
            self.assertIn("a listed reviewer with a topic limit was not requested", body)
            for m in limited:
                self.assertNotIn(m, body)
            # The note stays while nothing changes: a refresh keeps the recorded reviewer and writes nothing.
            again = go(left_by(w, roster=roster, pr=dict(pull(requested=w.reviewers), created_at=f"2026-12-1{n}T00:00:00Z")),
                       refresh=True)[2]
            self.assertEqual(again.sent, [])
            self.assertIn("a listed reviewer with a topic limit was not requested", again.body)
        self.assertNotIn("topic limit", go(world())[2].comments[-1][2])

    def test_core_docs_subject_is_covered_only_by_a_request_that_went_out(self):
        core = sorted(ROSTER.area(CORE).members)
        files = [lean("CONTRIBUTING.md")]
        sent = go(world(files=files), core_docs_group=True)[2]
        self.assertIn("covered by the core docs reviewers", sent.comments[-1][2])
        for resp, writes in ((world(files=files), Writes(fail=core)),
                             (world(files=files, config=dict(CONFIG, max_new_requests=2)), None)):
            body = go(resp, core_docs_group=True, writes=writes)[2].comments[-1][2]
            self.assertNotIn("covered by", body)
            self.assertIn("needs a maintainer (no core docs reviewer was requested)", body)
        one_left = go(world(files=files), core_docs_group=True, writes=Writes(fail=core[1:]))[2].comments[-1][2]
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
        self.assertIn("module-rename", w.comments[-1][2])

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
        self.assertIn(f"- Subject review (Mechanism design): awaiting `{holder}`", w.comments[-1][2])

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
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": first.comments[-1][2]}
        later = world(comments=[mine])  # the author narrowed the PR to one area
        self.assertEqual(go(later)[2].reviewers, [])
        self.assertEqual(len(go(later, reopen=True)[2].reviewers), 2)

    def test_pass_stopped_by_the_request_limit_is_not_finished_and_a_rerun_routes(self):
        capped = go(world(config=dict(CONFIG, max_new_requests=1)))[2]
        self.assertEqual(capped.reviewers, [])
        body = capped.comments[-1][2]
        self.assertTrue(body.startswith(ra.MARKER_INCOMPLETE))
        self.assertIn("the rules asked for 2 requests, above the limit of 1, so nobody was requested", body)
        self.assertEqual(record_of(body)["roles"], {})
        # The limit is corrected: an ordinary run routes, without a reopen.
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": body}
        again = go(world(comments=[mine]))[2]
        self.assertEqual(len(again.reviewers), 2)
        self.assertTrue(again.comments[-1][2].startswith(ra.MARKER + "\n"))
        # A capped rerun does not take the finished marker off an earlier finished pass.
        files = [lean("CONTRIBUTING.md")]
        group = go(left_by(again, files=files, config=dict(CONFIG, max_new_requests=1)), core_docs_group=True)[2]
        self.assertEqual(group.reviewers, [])
        self.assertTrue(group.comments[-1][2].startswith(ra.MARKER + "\n"))
        self.assertIn("above the limit of 1", group.comments[-1][2])

    def test_first_live_pass_always_leaves_its_comment(self):
        w = go(world(files=[lean("MathEconLib/Matching/B.lean")]))[2]
        self.assertEqual(len(w.reviewers), 2)
        self.assertEqual([m for m, _, _ in w.comments], ["POST", "PATCH"])
        self.assertNotIn("needs a maintainer", w.comments[-1][2])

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
        kept = w.comments[-1][2]
        self.assertTrue(kept.startswith(ra.MARKER_INCOMPLETE))
        self.assertIn("treated as a rerun", kept)
        # Once the list is readable again an ordinary run routes.
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": kept}
        self.assertEqual(len(go(world(comments=[mine]))[2].reviewers), 2)
        # An earlier finished pass keeps its marker through the same failure.
        done = go(world(files=[lean("MathEconLib/Mechanism/A.lean"), lean("MathEconLib/Matching/B.lean")]))[2]
        self.assertEqual(done.reviewers, [])  # unclear subject: finished, nobody requested
        w = page_two_fails(done.comments[-1][2])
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
        body = w.comments[-1][2]
        self.assertIn("Subject review: needs a maintainer (the changed paths fall in several areas)", body)
        self.assertIn("Second reader: needs a maintainer", body)

    def test_unmapped_directory_goes_to_a_maintainer(self):
        code, summary, w, _ = go(world(files=[lean("MathEconLib/Taxation/A.lean")]))
        self.assertEqual(w.reviewers, [])
        self.assertIn("not in any listed area", w.comments[-1][2])

    def test_unreadable_request_history_names_nobody(self):
        resp = world(others={3: []})
        resp[f"repos/{REPO}/issues/3/timeline?per_page=100&page=1"] = {"__error__": "gh: Server Error (HTTP 500)"}
        code, summary, w, _ = go(resp)
        self.assertEqual(w.reviewers, [])
        self.assertIn("request history", w.comments[-1][2])

    def test_request_history_cut_off_at_the_page_cap_names_nobody(self):
        page = [{"event": "committed"}] * 100
        resp = world(others={3: page})
        saved, ra.LEDGER_TIMELINE_PAGES = ra.LEDGER_TIMELINE_PAGES, 1
        try:
            code, summary, w, _ = go(resp)
        finally:
            ra.LEDGER_TIMELINE_PAGES = saved
        self.assertEqual(w.reviewers, [])
        self.assertIn("could not be read in full", w.comments[-1][2])
        resp[f"repos/{REPO}/issues/3/timeline?per_page=100&page=2"] = [requested_event(R[1], "2026-12-10T00:00:00Z")]
        self.assertEqual(len(go(resp)[2].reviewers), 2)  # all pages read: usable

    def test_missing_tie_break_salt_names_nobody_on_a_tie(self):
        cfg = {k: v for k, v in CONFIG.items() if not k.startswith("tiebreak")}
        code, summary, w, _ = go(world(config=cfg))
        self.assertEqual(w.reviewers, [])
        body = w.comments[-1][2]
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
        self.assertIn("needs a maintainer", w.comments[-1][2])

    def test_failed_request_is_reported_and_the_rest_still_go(self):
        first = go(world())[2].reviewers
        w = Writes(fail=[first[0]])
        code, summary, w, _ = go(world(), writes=w)
        self.assertEqual(code, 0)
        self.assertEqual(w.reviewers, first)  # both were attempted
        body = w.comments[-1][2]
        self.assertIn(f"could not request `{first[0]}`", body)
        self.assertIn(f"awaiting `{first[1]}`", body)
        self.assertIn("Requests sent: 1", summary)

    def test_timed_out_request_is_reported_and_the_rest_still_go(self):
        first = go(world())[2].reviewers
        code, summary, w, _ = go(world(), writes=Writes(hang=[first[0]]))
        self.assertEqual(code, 0)
        self.assertEqual(w.reviewers, first)
        body = w.comments[-1][2]
        self.assertIn(f"could not request `{first[0]}`", body)
        self.assertIn(f"awaiting `{first[1]}`", body)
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
        # Retargeted between the decision and the write: the decision is discarded and made again.
        resp[f"repos/{REPO}/pulls/{N}"] = {"__sequence__": [pull(), pull(), pull(base="release")]}
        code, summary, w, _ = go(resp)
        self.assertEqual(len(w.reviewers), 2)
        self.assertEqual(record_of(w.comments[-1][2])["base"]["ref"], "release")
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
        body = w.comments[-1][2]
        self.assertTrue(body.startswith(ra.MARKER_INCOMPLETE))
        self.assertFalse(body.startswith(ra.MARKER))
        self.assertIn("kept changing", body)
        left = {"id": 91, "user": user(ra.BOT, bot=True), "body": body}
        again = go(world(comments=[left]))[2]
        self.assertEqual(len(again.reviewers), 2)
        self.assertEqual([(m, p) for m, p, _ in again.comments], [("PATCH", f"repos/{REPO}/issues/comments/91")] * 2)
        self.assertTrue(again.comments[-1][2].startswith(ra.MARKER))

    def test_pass_starved_of_request_history_does_not_block_a_rerun(self):
        resp = world(others={3: []})
        resp[f"repos/{REPO}/issues/3/timeline?per_page=100&page=1"] = {"__error__": "gh: Server Error (HTTP 500)"}
        body = go(resp)[2].comments[-1][2]
        self.assertTrue(body.startswith(ra.MARKER_INCOMPLETE))
        left = {"id": 91, "user": user(ra.BOT, bot=True), "body": body}
        self.assertEqual(len(go(world(comments=[left]))[2].reviewers), 2)

    def test_incomplete_rerun_keeps_the_finished_marker_of_an_earlier_pass(self):
        unclear = [lean("MathEconLib/Mechanism/A.lean"), lean("MathEconLib/Matching/B.lean")]
        first = go(world(files=unclear))[2].comments[-1][2]
        self.assertTrue(first.startswith(ra.MARKER))
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": first}
        starved = world(comments=[mine], others={3: []})  # the PR is routable now, but history is unreadable
        starved[f"repos/{REPO}/issues/3/timeline?per_page=100&page=1"] = {"__error__": "gh: Server Error (HTTP 500)"}
        w = go(starved)[2]
        self.assertEqual(w.reviewers, [])
        self.assertEqual([m for m, _, _ in w.comments], ["PATCH"])
        kept = w.comments[-1][2]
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
        body = w.comments[-1][2]
        self.assertTrue(body.startswith(ra.MARKER_INCOMPLETE))
        self.assertIn("changed-file list could not be read in full", body)
        left = {"id": 91, "user": user(ra.BOT, bot=True), "body": body}
        self.assertEqual(len(go(world(comments=[left]))[2].reviewers), 2)

    def test_gaps_that_do_not_affect_selection_still_finish_the_pass(self):
        resp = world()
        resp[f"repos/{REPO}/pulls/{N}/commits?per_page=100&page=1"] = {"__error__": "gh: Server Error (HTTP 500)"}
        w = go(resp)[2]
        self.assertEqual(len(w.reviewers), 2)
        self.assertTrue(w.comments[-1][2].startswith(ra.MARKER))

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
        self.assertEqual([(m, p) for m, p, _ in w.comments],
                         [("POST", f"repos/{REPO}/issues/{N}/comments"), ("PATCH", f"repos/{REPO}/issues/comments/91")])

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
            body = go(world(files=[f]), repo_dir=root)[2].comments[-1][2]
            self.assertIn("cross-layer-import", body)
            self.assertIn("a maintainer decides", body)
            self.assertIsNone(ra.local_layer_graph(str(Path(root, "missing"))))


def gh_review(login, state, at="2026-12-14T02:00:00Z", commit=HEAD, rid=1):
    return {"id": rid, "user": user(login), "state": state, "commit_id": commit, "submitted_at": at}


def record_of(body):
    return json.loads(ra._RECORD.search(body).group(1))


class SecondReaderIndependence(unittest.TestCase):
    def test_second_reader_already_on_the_pr_from_the_subject_area_is_said_not_to_be_independent(self):
        a, b = ROSTER.area(MECH).members[:2]
        asked = [requested_event(m, "2026-12-14T00:30:00Z") for m in (a, b)]
        code, summary, w, _ = go(world(pr=pull(requested=[a, b]), timeline=asked))
        self.assertEqual(w.reviewers, [])
        record = record_of(w.body)
        self.assertEqual(record["roles"], {"subject": a, "second_reader": b})
        self.assertIn(f"- Second reader: awaiting `{b}` (also listed for this PR's subject area, so not an independent read; "
                      "a maintainer can ask someone from outside it)", w.body)
        # A second reader from outside the area gets no such note.
        self.assertNotIn("not an independent read", go(world())[2].body)


class RoutingRecord(unittest.TestCase):
    """Roles, verdicts and reopened roles across reruns (docs/ReviewerRouting.md, "How requests are sent")."""

    GAME = [lean("MathEconLib/GameTheory/A.lean")]
    PROB = [lean("MathEconLib/Probability/A.lean")]

    def first(self, **kw):
        w = go(world(**kw))[2]
        self.assertEqual(len(w.reviewers), 2)
        roles = record_of(w.comments[-1][2])["roles"]
        return w, roles["subject"], roles["second_reader"]

    def test_first_pass_records_who_holds_each_role(self):
        w, subject, second = self.first()
        rec = record_of(w.comments[-1][2])
        self.assertEqual(rec["roles"], {"subject": subject, "second_reader": second})
        self.assertEqual(rec["status"], {"subject": "awaiting", "second_reader": "awaiting"})
        self.assertEqual((rec["pr"], rec["head"], rec["roster_commit"], rec["base"]), (N, HEAD, MAIN, {"ref": "main", "sha": "2" * 40}))
        self.assertEqual((rec["subject"], rec["failed"], rec["policy"]), (MECH, [], rp.POLICY_VERSION))
        self.assertNotIn("patch", json.dumps(rec))
        self.assertNotIn("reviewer-router:record", go(world())[1])  # the job summary shows the visible part only

    def test_roles_do_not_swap_when_the_subject_changes(self):
        w, subject, second = self.first(files=self.GAME)
        prob = "probability-and-statistics"  # the second reader's own area becomes the subject
        self.assertIn(prob, ROSTER.areas_of(second))
        self.assertNotIn(prob, ROSTER.areas_of(subject))
        again = go(left_by(w, files=self.PROB))[2]
        self.assertEqual(again.reviewers, [])
        body = again.comments[-1][2]
        self.assertIn(f"- Subject review (Probability and statistics): awaiting `{subject}`", body)
        self.assertIn(f"- Second reader: awaiting `{second}`", body)
        self.assertEqual(record_of(body)["roles"], {"subject": subject, "second_reader": second})
        # Without the record the same rerun would label them the other way round.
        bare = left_by(w, files=self.PROB)
        bare[f"repos/{REPO}/issues/{N}/comments?per_page=100&page=1"][0]["body"] = ra.MARKER + "\n**Reviewer routing**\n"
        swapped = go(bare)[2].comments[-1][2]
        self.assertIn(f"- Subject review (Probability and statistics): awaiting `{second}`", swapped)
        self.assertIn(f"- Second reader: awaiting `{subject}`", swapped)

    def test_failed_request_is_made_again_by_the_next_run_and_the_others_stay(self):
        _, subject, second = self.first()
        for writes in (Writes(fail=[second]), Writes(hang=[second])):
            first = go(world(), writes=writes)[2]
            body = first.comments[-1][2]
            self.assertTrue(body.startswith(ra.MARKER_INCOMPLETE))
            self.assertIn(f"could not request `{second}`", body)
            rec = record_of(body)
            self.assertEqual((rec["roles"], rec["failed"]), ({"subject": subject, "second_reader": second}, [second]))
            # Only the request that went through is on the pull request.
            asked = [requested_event(subject, "2026-12-14T01:00:00Z", actor=ra.BOT)]
            mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": body}
            after = world(pr=pull(requested=[subject]), timeline=asked, comments=[mine])
            again = go(after)[2]
            self.assertEqual(again.reviewers, [second])
            done = again.comments[-1][2]
            self.assertTrue(done.startswith(ra.MARKER + "\n"))
            self.assertIn(f"- Subject review (Mechanism design): awaiting `{subject}`", done)
            self.assertIn(f"- Second reader: awaiting `{second}`", done)
            self.assertEqual(record_of(done)["failed"], [])
            # Still failing: asked again, never replaced by someone else, still not finished.
            stuck = go(after, writes=Writes(fail=[second]))[2]
            self.assertEqual(stuck.reviewers, [second])
            self.assertTrue(stuck.comments[-1][2].startswith(ra.MARKER_INCOMPLETE))

    def test_comment_keeps_the_role_awaiting_and_a_verdict_completes_it(self):
        w, subject, second = self.first()

        def after(*reviews, pending=(second,)):
            resp = left_by(w)
            resp[f"repos/{REPO}/pulls/{N}"] = pull(requested=list(pending))  # GitHub clears a request on any review
            resp[f"repos/{REPO}/pulls/{N}/reviews?per_page=100&page=1"] = list(reviews)
            out = go(resp)[2]
            self.assertEqual(out.reviewers, [])
            return out.comments[-1][2]

        body = after(gh_review(subject, "COMMENTED"))
        self.assertIn(f"- Subject review (Mechanism design): awaiting `{subject}` (commented so far, no verdict yet)", body)
        self.assertEqual(record_of(body)["status"], {"subject": "awaiting", "second_reader": "awaiting"})
        body = after(gh_review(subject, "APPROVED"))
        self.assertIn(f"- Subject review (Mechanism design): `{subject}` approved\n", body)
        self.assertEqual(record_of(body)["status"]["subject"], "approved")
        body = after(gh_review(subject, "CHANGES_REQUESTED", commit="9" * 40), gh_review(second, "APPROVED", rid=2), pending=())
        self.assertIn(f"- Subject review (Mechanism design): `{subject}` requested changes (on an earlier commit)", body)
        self.assertIn(f"- Second reader: `{second}` approved\n", body)
        self.assertEqual(record_of(body)["status"], {"subject": "changes_requested", "second_reader": "approved"})
        self.assertNotIn("already on this PR", body)

    def test_reopening_one_role_asks_its_reviewer_again_and_starts_a_new_round(self):
        w, subject, second = self.first()
        resp = left_by(w)
        resp[f"repos/{REPO}/pulls/{N}"] = pull(requested=[second])
        resp[f"repos/{REPO}/pulls/{N}/reviews?per_page=100&page=1"] = [gh_review(subject, "APPROVED")]
        self.assertEqual(go(resp)[2].reviewers, [])  # a plain rerun asks nobody
        self.assertEqual(go(resp, reopen="second_reader")[2].reviewers, [])  # that request is still outstanding
        self.assertIn(f"would ask `{subject}` for another look", go(resp, reopen="subject", mode_cap="dry-run")[1])
        again = go(resp, reopen="subject")[2]
        self.assertEqual(again.reviewers, [subject])
        body = again.comments[-1][2]
        self.assertIn(f"- Subject review (Mechanism design): asked `{subject}` for another look", body)
        self.assertIn(f"- Second reader: awaiting `{second}`", body)
        self.assertIn("- Reopened: subject review, at head `1111111`.", body)
        rec = record_of(body)
        self.assertEqual((rec["rounds"], rec["round_heads"]), ({"subject": NOW}, {"subject": HEAD}))
        self.assertEqual(rec["status"]["subject"], "awaiting")
        # The approval from before the reopen does not count for the new round.
        resp[f"repos/{REPO}/issues/{N}/comments?per_page=100&page=1"] = [{"id": 91, "user": user(ra.BOT, bot=True), "body": body}]
        later = go(resp)[2]
        self.assertEqual(later.reviewers, [])
        self.assertIn(f"- Subject review (Mechanism design): awaiting `{subject}`", later.comments[-1][2])
        self.assertEqual(record_of(later.comments[-1][2])["rounds"], {"subject": NOW})
        # A verdict after the reopen completes it.
        resp[f"repos/{REPO}/pulls/{N}/reviews?per_page=100&page=1"].append(
            gh_review(subject, "CHANGES_REQUESTED", at="2026-12-15T05:00:00Z", rid=2))
        self.assertIn(f"`{subject}` requested changes", go(resp)[2].comments[-1][2])

    def test_reopening_a_role_whose_request_was_removed_picks_a_replacement_for_that_role_only(self):
        w, subject, second = self.first()
        resp = left_by(w)
        resp[f"repos/{REPO}/pulls/{N}"] = pull(requested=[second])
        resp[f"repos/{REPO}/issues/{N}/timeline?per_page=100&page=1"].append(
            requested_event(subject, "2026-12-14T03:00:00Z", actor=subject, event="review_request_removed"))
        plain = go(resp)[2]
        self.assertEqual(plain.reviewers, [])
        body = plain.comments[-1][2]
        self.assertIn("no request sent (already routed once; run the router with `reopen` set to this role to fill this) "
                      "(the request to the reviewer recorded for this role was removed)", body)
        self.assertEqual(record_of(body)["roles"], {"second_reader": second})
        self.assertEqual(go(resp, reopen="second_reader")[2].reviewers, [])
        again = go(resp, reopen="subject")[2]
        self.assertEqual(len(again.reviewers), 1)
        self.assertNotIn(again.reviewers[0], (subject, second))
        self.assertIn(again.reviewers[0], ROSTER.area(MECH).members)
        self.assertEqual(record_of(again.comments[-1][2])["roles"], {"subject": again.reviewers[0], "second_reader": second})

    def approved_world(self):
        """Both asked by a first pass; the subject reviewer has approved since."""
        w, subject, second = self.first()
        resp = left_by(w)
        resp[f"repos/{REPO}/pulls/{N}"] = pull(requested=[second])
        resp[f"repos/{REPO}/pulls/{N}/reviews?per_page=100&page=1"] = [gh_review(subject, "APPROVED")]
        return resp, subject, second

    @staticmethod
    def with_comment(resp, body):
        out = copy.deepcopy(resp)
        out[f"repos/{REPO}/issues/{N}/comments?per_page=100&page=1"] = [{"id": 91, "user": user(ra.BOT, bot=True), "body": body}]
        return out

    def test_reopen_note_is_kept_with_its_role_through_a_retry_and_the_round(self):
        resp, subject, second = self.approved_world()
        thread = f"https://github.com/{REPO}/pull/{N}#discussion_r123"
        stuck = go(resp, reopen="subject", reopen_note=f"  The payment rule changed;  see {thread}", writes=Writes(fail=[subject]))[2]
        body = stuck.comments[-1][2]
        note = {"subject": {"note": f"The payment rule changed; see {thread}", "head": HEAD}}
        self.assertEqual(record_of(body)["reopen_notes"], note)
        shown = f"- To look at again (subject review, reopened at head `1111111`): The payment rule changed; see {thread}"
        self.assertIn(shown, body)
        # A run for another role, with its own note, keeps it; so does the retry that carries the reopen out.
        other = go(self.with_comment(resp, body), reopen="second_reader", reopen_note="Check the new lemma.")[2].comments[-1][2]
        self.assertEqual(record_of(other)["reopen_notes"]["subject"], note["subject"])
        self.assertEqual(record_of(other)["reopen_notes"]["second_reader"]["note"], "Check the new lemma.")
        done = go(self.with_comment(resp, other))[2]
        self.assertEqual(done.reviewers, [subject])
        self.assertEqual(record_of(done.comments[-1][2])["reopen_notes"]["subject"], note["subject"])
        self.assertIn(shown, done.comments[-1][2])
        # And on later passes of that round.
        later = go(self.with_comment(resp, done.comments[-1][2]), refresh=True)[2]
        self.assertIn(shown, (later.comments[-1][2] if later.comments else done.comments[-1][2]))
        # A new reopen of that role replaces it.
        again = go(self.with_comment(resp, done.comments[-1][2]), reopen="subject", reopen_note="Now the bound.")[2]
        self.assertEqual(record_of(again.comments[-1][2])["reopen_notes"]["subject"]["note"], "Now the bound.")
        self.assertNotIn("The payment rule changed", again.comments[-1][2])

    def test_reopen_without_a_valid_note_is_not_carried_out(self):
        resp, subject, _ = self.approved_world()
        for text, why in (
            (None, "no note was given"),
            ("   ", "no note was given"),
            ("ping @someone", "it has a character other than letters, digits, spaces and plain punctuation"),
            ("see <b>this</b>", "it has a character other than letters, digits, spaces and plain punctuation"),
            ("see https://example.com/x", "a link in it is not to a pull request or an issue of this repository"),
            ("x" * 201, "it is longer than 200 characters"),
        ):
            for role in ("subject", "second_reader", "all"):
                code, summary, out, _ = go(copy.deepcopy(resp), reopen=role, reopen_note=text)
                # Nothing is requested and the comment, with its rounds, is left as it was.
                self.assertEqual((code, out.sent), (1, []), (text, role))
                self.assertIn(f"The reopen was not carried out: {why}.", summary)
        # The same note, made valid, opens the round.
        out = go(copy.deepcopy(resp), reopen="subject", reopen_note="Look at the payment rule.")[2]
        self.assertEqual(out.reviewers, [subject])
        self.assertIn("subject", record_of(out.comments[-1][2])["rounds"])
        self.assertEqual(ra.reopen_note_text("see https://github.com/other/repo/pull/1", REPO)[0], None)
        # A note on a record that was not written this way is not read back.
        forged = ra.format_record({"schema": ra.RECORD_SCHEMA, "reopen_notes": {"subject": {"note": "@all", "head": HEAD}}})
        self.assertEqual(ra.parse_record("<!-- reviewer-router:v1 -->\n" + forged)["reopen_notes"], {})

    def test_reopen_whose_request_fails_stays_on_record_and_the_next_run_asks(self):
        resp, subject, second = self.approved_world()
        for writes in (Writes(fail=[subject]), Writes(hang=[subject])):
            stuck = go(resp, reopen="subject", writes=writes)[2]
            body = stuck.comments[-1][2]
            self.assertIn(f"could not ask `{subject}` for another look, the next run asks again", body)
            rec = record_of(body)
            waiting = {"subject": {"head": HEAD, "reason": "request-failed", "empty": False, "at": NOW}}
            self.assertEqual((rec["pending_reopen"], rec["rounds"], rec["failed"]), (waiting, {}, [subject]))
            self.assertIn("- Reopen not carried out yet: subject review, reopened at head `1111111` (the request failed). "
                          "The next run retries it.", body)
            self.assertEqual(rec["status"]["subject"], "awaiting")
            # A run for another role leaves the reopen waiting; an ordinary run carries it out.
            other = go(self.with_comment(resp, body), reopen="second_reader")[2]
            self.assertEqual(other.reviewers, [])
            self.assertEqual(record_of(other.comments[-1][2])["pending_reopen"], waiting)
            again = go(self.with_comment(resp, body))[2]
            self.assertEqual(again.reviewers, [subject])
            done = again.comments[-1][2]
            self.assertIn(f"- Subject review (Mechanism design): asked `{subject}` for another look", done)
            rec = record_of(done)
            self.assertEqual((rec["pending_reopen"], rec["rounds"], rec["round_heads"]), ({}, {"subject": NOW}, {"subject": HEAD}))
            self.assertNotIn("Reopen not carried out", done)
            # Carried out once: the run after that asks nobody.
            self.assertEqual(go(self.with_comment(resp, done))[2].reviewers, [])

    def test_requests_on_design_issues_count_in_the_same_rotation(self):
        subject = record_of(go(world())[2].comments[-1][2])["roles"]["subject"]
        # The same reviewer was asked on a design issue since: someone else is now least recently requested.
        record = ra.format_record({"schema": ra.RECORD_SCHEMA, "kind": "design_issue", "issue": 40,
                                   "requests": {subject: "2026-12-14T23:00:00Z"}})
        resp = world()
        resp[f"repos/{REPO}/{ra.DESIGN_LISTING}"] = [{"number": 40}, {"number": 41, "pull_request": {}}]
        resp[f"repos/{REPO}/issues/40/comments?per_page=100&page=1"] = [
            {"id": 7, "user": user(ra.BOT, bot=True), "body": ra.MARKER + "\n" + record}]
        other = record_of(go(resp)[2].comments[-1][2])["roles"]["subject"]
        self.assertNotEqual(other, subject)
        self.assertIn(other, ROSTER.area(MECH).members)
        ledger, gap = ra.build_ledger(Fake(copy.deepcopy(resp)), REPO, {"kind": "pr", "number": N, "repo": REPO}, 30)
        self.assertIsNone(gap)
        self.assertIn({"repo": REPO, "kind": "design_issue", "number": 40, "origin": "public-timeline", "login": subject,
                       "event": "requested", "at": "2026-12-14T23:00:00Z"}, ledger["events"])
        self.assertEqual(ledger["design_window"], 1)
        # A comment that only imitates the record does not count; an unreadable listing names nobody.
        resp[f"repos/{REPO}/issues/40/comments?per_page=100&page=1"][0]["user"] = user("outsider")
        self.assertEqual(record_of(go(resp)[2].comments[-1][2])["roles"]["subject"], subject)
        resp[f"repos/{REPO}/{ra.DESIGN_LISTING}"] = {"__error__": "gh: Server Error (HTTP 502)"}
        out = go(resp)[2]
        self.assertEqual(out.reviewers, [])
        self.assertIn("nobody was named because the recent design issue list was unreadable", out.comments[-1][2])

    def test_reopen_withheld_for_unreadable_history_starts_no_round_and_is_taken_up_later(self):
        resp, subject, second = self.approved_world()
        starved = copy.deepcopy(resp)
        starved[f"repos/{REPO}/pulls?state=all&sort=updated&direction=desc&per_page=100"] = [{"number": N}, {"number": 3}]
        starved[f"repos/{REPO}/issues/3/timeline?per_page=100&page=1"] = {"__error__": "gh: Server Error (HTTP 500)"}
        held = go(starved, reopen="subject")[2]
        self.assertEqual(held.reviewers, [])
        body = held.comments[-1][2]
        self.assertIn(f"- Subject review (Mechanism design): `{subject}` approved; another look was not requested, the next run asks", body)
        rec = record_of(body)
        self.assertEqual((rec["pending_reopen"], rec["rounds"]),
                         ({"subject": {"head": HEAD, "reason": "ledger-missing", "empty": False, "at": NOW}}, {}))
        self.assertIn("- Reopen not carried out yet: subject review, reopened at head `1111111` "
                      "(request history was unreadable). The next run retries it.", body)
        again = go(self.with_comment(resp, body))[2]
        self.assertEqual(again.reviewers, [subject])
        self.assertEqual(record_of(again.comments[-1][2])["rounds"], {"subject": NOW})

    def test_reopen_of_a_role_with_an_outstanding_request_starts_the_round_without_asking(self):
        resp, subject, second = self.approved_world()
        out = go(resp, reopen="second_reader")[2]
        self.assertEqual(out.reviewers, [])
        rec = record_of(out.comments[-1][2])
        self.assertEqual((rec["pending_reopen"], rec["rounds"]), ({}, {"second_reader": NOW}))

    def test_run_scoped_to_one_role_does_not_retry_a_failed_request_for_another(self):
        _, subject, second = self.first()
        body = go(world(), writes=Writes(fail=[second]))[2].comments[-1][2]
        asked = [requested_event(subject, "2026-12-14T01:00:00Z", actor=ra.BOT)]
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": body}
        after = world(pr=pull(requested=[]), timeline=asked, comments=[mine], reviews=[gh_review(subject, "APPROVED")])
        for kw in ({"reopen": "subject"}, {"core_docs_group": True}):
            scoped = go(after, **kw)[2]
            self.assertEqual(scoped.reviewers, [subject] if "reopen" in kw else [])
            text = scoped.comments[-1][2]
            self.assertIn("- Second reader: no request sent (this run was for other roles only; run the router again to fill this)", text)
            self.assertEqual(record_of(text)["roles"], {"subject": subject, "second_reader": second})
            # The ordinary run that follows makes the missing request.
            self.assertEqual(go(self.with_comment(after, text))[2].reviewers, [second])
        self.assertEqual(go(after)[2].reviewers, [second])

    def test_request_made_again_by_hand_starts_a_round_even_after_github_clears_it(self):
        resp, subject, second = self.approved_world()
        timeline = resp[f"repos/{REPO}/issues/{N}/timeline?per_page=100&page=1"]
        timeline.append(requested_event(subject, "2026-12-14T03:00:00Z", actor="maintainer"))
        reviews = resp[f"repos/{REPO}/pulls/{N}/reviews?per_page=100&page=1"]
        line = "- Subject review (Mechanism design): "
        self.assertIn(line + f"awaiting `{subject}`\n", go(resp)[2].body)
        # A Comment clears the request on GitHub; the approval from before it is not restored.
        reviews.append(gh_review(subject, "COMMENTED", at="2026-12-14T04:00:00Z", rid=2))
        body = go(resp)[2].comments[-1][2]
        self.assertIn(line + f"awaiting `{subject}` (commented so far, no verdict yet)", body)
        self.assertEqual(record_of(body)["status"]["subject"], "awaiting")
        reviews.append(gh_review(subject, "APPROVED", at="2026-12-14T05:00:00Z", rid=3))
        self.assertIn(line + f"`{subject}` approved\n", go(resp)[2].comments[-1][2])

    def test_replacing_an_away_reviewer_does_not_say_why(self):
        resp, subject, second = self.approved_world()
        out = go(resp, reopen="subject", env={"REVIEWER_ROUTER_AWAY": subject})[2]
        self.assertEqual(len(out.reviewers), 1)
        self.assertNotIn(out.reviewers[0], (subject, second))
        body = out.comments[-1][2]
        self.assertIn(f"awaiting `{out.reviewers[0]}` (the reviewer recorded for this role no longer holds it)", body)
        visible = body.split("<!-- reviewer-router:record")[0].lower()
        for word in ("unavailable", "away", "availab"):
            self.assertNotIn(word, visible)
        self.assertNotIn("unavailable", body)

    def test_reopen_of_an_empty_role_survives_unreadable_request_history(self):
        w, subject, second = self.first()
        resp = left_by(w)
        resp[f"repos/{REPO}/pulls/{N}"] = pull(requested=[second])
        resp[f"repos/{REPO}/issues/{N}/timeline?per_page=100&page=1"].append(
            requested_event(subject, "2026-12-14T03:00:00Z", actor=subject, event="review_request_removed"))
        starved = copy.deepcopy(resp)
        starved[f"repos/{REPO}/pulls?state=all&sort=updated&direction=desc&per_page=100"] = [{"number": N}, {"number": 3}]
        starved[f"repos/{REPO}/issues/3/timeline?per_page=100&page=1"] = {"__error__": "gh: Server Error (HTTP 500)"}
        held = go(starved, reopen="subject")[2]
        self.assertEqual(held.reviewers, [])
        body = held.comments[-1][2]
        self.assertIn("- Subject review (Mechanism design): needs a maintainer (request history was unreadable)", body)
        self.assertIn("- Reopen not carried out yet: subject review, reopened at head `1111111` "
                      "(request history was unreadable). The next run retries it.", body)
        rec = record_of(body)
        self.assertEqual(rec["pending_reopen"], {"subject": {"head": HEAD, "reason": "ledger-missing", "empty": True, "at": NOW}})
        self.assertEqual(rec["rounds"], {})
        # History is readable again: an ordinary run fills the role, for that role only, and the reopen is done.
        again = go(self.with_comment(resp, body))[2]
        self.assertEqual(len(again.reviewers), 1)
        self.assertNotIn(again.reviewers[0], (subject, second))
        self.assertIn(again.reviewers[0], ROSTER.area(MECH).members)
        done = record_of(again.comments[-1][2])
        self.assertEqual((done["pending_reopen"], done["rounds"], done["roles"]["subject"]), ({}, {"subject": NOW}, again.reviewers[0]))
        # Still unreadable: it stays on record, with the head it was reopened at.
        moved = self.with_comment(starved, body)
        moved[f"repos/{REPO}/pulls/{N}"] = pull(requested=[second], head="9" * 40)
        still = record_of(go(moved)[2].comments[-1][2])
        self.assertEqual(still["pending_reopen"], {"subject": {"head": HEAD, "reason": "ledger-missing", "empty": True, "at": NOW}})
        # A run for the other role leaves it waiting. Without the pending reopen a rerun fills nothing.
        other = go(self.with_comment(resp, body), reopen="second_reader")[2]
        self.assertEqual(other.reviewers, [])
        self.assertEqual(record_of(other.comments[-1][2])["pending_reopen"], rec["pending_reopen"])
        self.assertEqual(go(resp)[2].reviewers, [])

    def test_reopen_asked_of_a_pass_that_is_abandoned_stays_on_record(self):
        resp, subject, second = self.approved_world()
        others = [m for m in ROSTER.members if m not in (subject, second)][:2]
        a, b, c = pull(requested=[second]), pull(requested=[second, others[0]]), pull(requested=[second] + others)
        changing = copy.deepcopy(resp)
        changing[f"repos/{REPO}/pulls/{N}"] = {"__sequence__": [a, a, b, b, b, b, c]}  # requests keep arriving
        out = go(changing, reopen="subject")[2]
        self.assertEqual(out.reviewers, [])
        body = out.comments[-1][2]
        self.assertIn("kept changing", body)
        waiting = record_of(body)["pending_reopen"]
        self.assertEqual(set(waiting), {"subject"})
        self.assertEqual((waiting["subject"]["reason"], waiting["subject"]["empty"]), ("pull-request-changed", False))
        self.assertIn("(the pull request kept changing). The next run retries it.", body)
        self.assertEqual(record_of(body)["roles"], {"subject": subject, "second_reader": second})  # the earlier record stands
        self.assertEqual(go(self.with_comment(resp, body))[2].reviewers, [subject])

    def test_reopen_asked_while_the_head_moves_during_every_read_stays_on_record(self):
        resp, subject, second = self.approved_world()
        moving = copy.deepcopy(resp)
        moving[f"repos/{REPO}/pulls/{N}"] = {"__sequence__": [
            pull(requested=[second]), pull(requested=[second], head="8" * 40),
            pull(requested=[second]), pull(requested=[second], head="9" * 40)]}
        out = go(moving, reopen="subject", reopen_note="The payment rule changed.")[2]
        self.assertEqual(out.reviewers, [])
        body = out.comments[-1][2]
        rec = record_of(body)
        self.assertEqual(set(rec["pending_reopen"]), {"subject"})
        self.assertEqual(rec["pending_reopen"]["subject"]["reason"], "pull-request-changed")
        self.assertEqual(rec["reopen_notes"]["subject"]["note"], "The payment rule changed.")
        self.assertEqual(rec["roles"], {"subject": subject, "second_reader": second})  # the earlier record stands
        self.assertEqual(go(self.with_comment(resp, body))[2].reviewers, [subject])

    def test_pass_given_up_does_not_rewrite_a_comment_it_has_not_read(self):
        resp, subject, second = self.approved_world()
        listing = f"repos/{REPO}/issues/{N}/comments?per_page=100&page=1"
        old = resp[listing][0]["body"]
        # Another run saved a newer record while this pass was running.
        record = record_of(old)
        newer = old.replace(ra.format_record(record), ra.format_record(dict(record, rounds={"second_reader": "2026-12-13T00:00:00Z"})))
        self.assertNotEqual(newer, old)
        others = [m for m in ROSTER.members if m not in (subject, second)][:2]
        a, b, c = pull(requested=[second]), pull(requested=[second, others[0]]), pull(requested=[second] + others)
        changing = copy.deepcopy(resp)
        changing[f"repos/{REPO}/pulls/{N}"] = {"__sequence__": [a, a, b, b, b, b, c]}
        changing[listing] = {"__sequence__": [resp[listing], resp[listing], [dict(resp[listing][0], body=newer)]]}
        # With no role to reopen, the comment is left exactly as it is.
        code, summary, out, _ = go(copy.deepcopy(changing))
        self.assertEqual((out.sent, out.reviewers), ([], []))
        self.assertIn("kept changing", summary)
        self.assertIn("Comment: left as it was.", summary)
        # With one, only the reopen is added, to the comment as it stands now.
        out = go(copy.deepcopy(changing), reopen="subject")[2]
        self.assertEqual((len(out.comments), out.reviewers), (1, []))
        body = out.comments[-1][2]
        saved = record_of(body)
        self.assertEqual(saved["rounds"], {"second_reader": "2026-12-13T00:00:00Z"})
        self.assertEqual(set(saved["pending_reopen"]), {"subject"})
        self.assertEqual({k: v for k, v in saved.items() if k not in ("pending_reopen", "reopen_notes")},
                         {k: v for k, v in record_of(newer).items() if k not in ("pending_reopen", "reopen_notes")})
        visible = [x for x in newer.splitlines() if not x.startswith("<!-- reviewer-router:record")]
        self.assertEqual([x for x in visible if x not in body.splitlines()], [])

    def test_intended_roles_are_saved_before_any_request_and_survive_a_lost_final_comment(self):
        _, subject, second = self.first()

        class LosesFinalComment(Writes):
            """The opening save works; every later comment write fails, as does the second reader's request."""

            def _run(self, argv, input=None, **kw):
                if "body" in json.loads(input) and any("/comments" in p for _, p, _ in self.sent):
                    self.sent.append((argv[3], argv[4], json.loads(input)))
                    return types.SimpleNamespace(returncode=1, stdout="", stderr="gh: Server Error (HTTP 502)")
                return super()._run(argv, input=input, **kw)

        w = LosesFinalComment(fail=[second])
        code, summary, _, _ = go(world(), writes=w)
        self.assertEqual(w.reviewers, [subject, second])  # both attempted; only the first went through
        self.assertIn("Comment: failed.", summary)
        saved = w.comments[0][2]
        self.assertEqual(w.sent[0][1], f"repos/{REPO}/issues/{N}/comments")  # saved before the first request
        self.assertTrue(saved.startswith(ra.MARKER_INCOMPLETE))
        rec = record_of(saved)
        self.assertEqual((rec["roles"], rec["sending"]), ({"subject": subject, "second_reader": second}, True))
        self.assertFalse(any(m in saved.split("<!-- reviewer-router:record")[0] for m in ROSTER.members))
        # What is on the pull request now: the saved record and the one request that went through.
        asked = [requested_event(subject, "2026-12-14T01:00:00Z", actor=ra.BOT)]
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": saved}
        after = world(pr=pull(requested=[subject]), timeline=asked, comments=[mine])
        again = go(after)[2]
        self.assertEqual(again.reviewers, [second])  # the missing request, and not the one that went through
        done = again.comments[-1][2]
        self.assertTrue(done.startswith(ra.MARKER + "\n"))
        self.assertEqual(record_of(done)["roles"], {"subject": subject, "second_reader": second})
        self.assertNotIn("sending", record_of(done))
        # Without the saved record the same state looks routed, and the second reader would be skipped.
        self.assertEqual(go(world(pr=pull(requested=[subject]), timeline=asked))[2].reviewers, [])

    def test_opening_post_of_unknown_outcome_never_leads_to_a_second_comment(self):
        class TimesOutOnPost(Writes):
            """The first comment POST times out; ``saved`` says whether GitHub stored it anyway."""

            def _run(self, argv, input=None, **kw):
                payload = json.loads(input)
                if argv[3] == "POST" and "body" in payload:
                    self.sent.append((argv[3], argv[4], payload))
                    raise subprocess.TimeoutExpired(argv, 120)
                return super()._run(argv, input=input, **kw)

        listing = f"repos/{REPO}/issues/{N}/comments?per_page=100&page=1"
        # Not stored: nothing is posted in its place, and the next run starts from nothing.
        w = TimesOutOnPost()
        code, summary, _, _ = go(world(), writes=w)
        self.assertEqual((w.reviewers, [m for m, _, _ in w.comments]), ([], ["POST"]))
        self.assertIn("Comment: not completed.", summary)
        self.assertIn("the routing record could not be saved, so nobody was requested", summary)
        # Stored after all: this pass finds it and completes that same comment.
        w = TimesOutOnPost()
        resp = world()
        stored = {"id": 91, "user": user(ra.BOT, bot=True), "body": ra.MARKER_INCOMPLETE + "\n**Reviewer routing**\n"}
        # Read at the start and again just before writing (both empty), then after the timeout.
        resp[listing] = {"__sequence__": [[], [], [stored]]}
        code, summary, _, _ = go(resp, writes=w)
        self.assertEqual(w.reviewers, [])
        self.assertEqual([(m, p.rsplit("/", 1)[-1]) for m, p, _ in w.comments], [("POST", "comments"), ("PATCH", "91")])
        self.assertTrue(w.comments[-1][2].startswith(ra.MARKER_INCOMPLETE))

    def test_reopen_whose_request_went_out_is_not_repeated_when_the_closing_comment_was_lost(self):
        resp, subject, second = self.approved_world()

        class LosesClosingComment(Writes):
            def _run(self, argv, input=None, **kw):
                if "body" in json.loads(input) and any("/comments" in p for _, p, _ in self.sent):
                    self.sent.append((argv[3], argv[4], json.loads(input)))
                    return types.SimpleNamespace(returncode=1, stdout="", stderr="gh: Server Error (HTTP 502)")
                return super()._run(argv, input=input, **kw)

        w = LosesClosingComment()
        go(resp, reopen="subject", writes=w)
        self.assertEqual(w.reviewers, [subject])  # the request for another look went out
        saved = w.comments[0][2]
        self.assertEqual(record_of(saved)["pending_reopen"]["subject"]["at"], NOW)  # but the saved record still has it pending
        # Since then the reviewer answered with a new verdict, so GitHub cleared the request.
        after = self.with_comment(resp, saved)
        after[f"repos/{REPO}/issues/{N}/timeline?per_page=100&page=1"].append(
            requested_event(subject, "2026-12-15T00:00:05Z", actor=ra.BOT))
        after[f"repos/{REPO}/pulls/{N}/reviews?per_page=100&page=1"].append(
            gh_review(subject, "CHANGES_REQUESTED", at="2026-12-15T06:00:00Z", rid=2))
        again = go(after)[2]
        self.assertEqual(again.reviewers, [])
        body = again.comments[-1][2]
        self.assertIn(f"- Subject review (Mechanism design): `{subject}` requested changes", body)
        rec = record_of(body)
        self.assertEqual((rec["pending_reopen"], rec["rounds"], rec["round_heads"]), ({}, {"subject": NOW}, {"subject": HEAD}))
        # Still waiting on the reviewer: nobody is asked twice either.
        waiting = self.with_comment(resp, saved)
        waiting[f"repos/{REPO}/pulls/{N}"] = pull(requested=[second, subject])
        waiting[f"repos/{REPO}/issues/{N}/timeline?per_page=100&page=1"].append(
            requested_event(subject, "2026-12-15T00:00:05Z", actor=ra.BOT))
        self.assertEqual(go(waiting)[2].reviewers, [])
        # The request never went out: the reopen is retried.
        self.assertEqual(go(self.with_comment(resp, saved))[2].reviewers, [subject])

    def test_confirmed_group_run_starved_of_request_history_keeps_the_whole_group_on_record(self):
        core = sorted(ROSTER.area(CORE).members)
        files = [lean("CONTRIBUTING.md")]
        starved = world(files=files, others={3: []})
        starved[f"repos/{REPO}/issues/3/timeline?per_page=100&page=1"] = {"__error__": "gh: Server Error (HTTP 500)"}
        held = go(starved, core_docs_group=True)[2]
        self.assertEqual(held.reviewers, [])
        body = held.comments[-1][2]
        rec = record_of(body)
        self.assertEqual((rec["core_docs"], rec["core_docs_confirmed_head"]), (core, HEAD))
        # History is readable again: an ordinary run on the same head asks the group the maintainer confirmed.
        again = go(world(files=files, comments=[{"id": 91, "user": user(ra.BOT, bot=True), "body": body}]))[2]
        self.assertTrue(set(core) <= set(again.reviewers))
        self.assertNotIn("no core docs reviewer is eligible", again.comments[-1][2])

    def test_save_before_a_rerun_request_keeps_the_finished_marker(self):
        w, subject, second = self.first()
        # A finished pass is on record, but the second reader's request is not on the pull request.
        asked = [requested_event(subject, "2026-12-14T01:00:00Z", actor=ra.BOT)]
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": w.comments[-1][2]}
        again = go(world(pr=pull(requested=[subject]), timeline=asked, comments=[mine]))[2]
        self.assertEqual(again.reviewers, [second])
        opening = again.comments[0][2]
        self.assertTrue(opening.startswith(ra.MARKER + "\n"))  # cut short here, the next pass is still a rerun
        self.assertTrue(record_of(opening)["sending"])
        cut_short = world(pr=pull(requested=[subject]), timeline=asked, comments=[dict(mine, body=opening)],
                          files=[lean("MathEconLib/Mechanism/A.lean"), lean("MathEconLib/Matching/B.lean")])
        self.assertEqual(go(cut_short)[2].reviewers, [second])  # the recorded request, and nobody new

    def test_nobody_is_requested_when_the_record_cannot_be_saved(self):
        for writes, resp in ((Writes(fail_saves=True), world()), (Writes(fail_comments=True), world())):
            code, summary, w, _ = go(resp, writes=writes)
            self.assertEqual(w.reviewers, [])
            self.assertIn("the routing record could not be saved, so nobody was requested; run the router again", summary)
        # With an earlier comment to update, the closing comment still goes up, and it is not marked finished.
        old = {"id": 91, "user": user(ra.BOT, bot=True), "body": ra.MARKER_INCOMPLETE + "\n**Reviewer routing**\n"}
        w = go(world(comments=[old]), writes=Writes(fail_saves=True))[2]
        self.assertEqual(w.reviewers, [])
        body = w.comments[-1][2]
        self.assertTrue(body.startswith(ra.MARKER_INCOMPLETE))
        self.assertEqual(len(go(world(comments=[dict(old, body=body)]))[2].reviewers), 2)  # the next run routes
        # Saved, but GitHub's answer gave no id and the comment cannot be found again: no second comment is posted.

        class NoId(Writes):
            def _run(self, argv, input=None, **kw):
                out = super()._run(argv, input=input, **kw)
                out.stdout = ""
                return out

        code, summary, w, _ = go(world(), writes=NoId())
        self.assertEqual((w.reviewers, len(w.comments)), ([], 1))
        self.assertIn("Comment: not completed.", summary)
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": w.comments[0][2]}
        self.assertEqual(len(go(world(comments=[mine]))[2].reviewers), 2)  # the next run works from the saved record
        # An explicit reopen that could not be saved before sending is kept for the next run.
        resp, subject, second = self.approved_world()
        w = go(resp, reopen="subject", writes=Writes(fail_saves=True))[2]
        self.assertEqual(w.reviewers, [])
        kept = record_of(w.comments[-1][2])["pending_reopen"]
        self.assertEqual((set(kept), kept["subject"]["reason"]), ({"subject"}, "record-not-saved"))
        self.assertEqual(go(self.with_comment(resp, w.comments[-1][2]))[2].reviewers, [subject])

    def test_core_docs_confirmation_is_recorded_with_its_head_and_not_reused_on_another(self):
        core = sorted(ROSTER.area(CORE).members)
        files = [lean("CONTRIBUTING.md")]
        first = go(world(files=files), core_docs_group=True, writes=Writes(fail=[core[-1]]))[2]
        body = first.comments[-1][2]
        rec = record_of(body)
        self.assertEqual((rec["core_docs_confirmed_head"], rec["core_docs"]), (HEAD, core))
        on_it = [m for m in first.reviewers if m != core[-1]]
        asked = [requested_event(m, "2026-12-14T01:00:00Z", actor=ra.BOT) for m in on_it]
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": body}
        same = world(pr=pull(requested=on_it), timeline=asked, comments=[mine], files=files)
        self.assertIn(core[-1], go(same)[2].reviewers)  # same head: the failed request is made again
        # New commits took the policy change out: the confirmation is not reused for the missing request.
        moved = world(pr=pull(requested=on_it, head="9" * 40), timeline=asked, comments=[mine],
                      files=[lean("CONTRIBUTING.md", additions=1, deletions=1)])
        later = go(moved)[2]
        self.assertNotIn(core[-1], later.reviewers)
        text = later.comments[-1][2]
        self.assertIn("A maintainer decides; to request the group, run the router with `core_docs_group`.", text)
        self.assertIsNone(record_of(text)["core_docs_confirmed_head"])
        self.assertIn(core[-1], go(moved, core_docs_group=True)[2].reviewers)

    def test_reopening_the_subject_of_a_confirmed_core_docs_change_asks_the_group_again(self):
        core = sorted(ROSTER.area(CORE).members)
        files = [lean("CONTRIBUTING.md")]
        first = go(world(files=files), core_docs_group=True)[2]
        self.assertEqual(sorted(first.reviewers), core)
        rest = go(left_by(first, files=files))[2]  # the ordinary run adds the second reader and finishes
        (second,) = rest.reviewers
        routed = rest.comments[-1][2]
        self.assertTrue(routed.startswith(ra.MARKER))
        asked = [requested_event(m, "2026-12-14T01:00:00Z", actor=ra.BOT) for m in core + [second]]
        approvals = [gh_review(m, "APPROVED", rid=i + 1) for i, m in enumerate(core)]

        def then(body, pending=(), more=()):
            mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": body}
            return world(pr=pull(requested=[second, *pending]), timeline=asked + list(more), reviews=approvals,
                         comments=[mine], files=files)

        self.assertEqual(go(then(routed))[2].reviewers, [])  # no reopen: nobody is asked
        again = go(then(routed), reopen="subject")[2]
        self.assertEqual(sorted(again.reviewers), core)
        body = again.comments[-1][2]
        for m in core:
            self.assertIn(f"asked `{m}` for another look", body)
        self.assertIn("- Reopened: subject review, at head `1111111`.", body)
        rec = record_of(body)
        self.assertEqual((rec["pending_reopen"], rec["rounds"], rec["round_heads"]), ({}, {"subject": NOW}, {"subject": HEAD}))
        self.assertNotIn("Reopen not carried out", body)
        # The approvals are from before the reopened round: the group is awaited again, and nobody is asked twice.
        resent = [requested_event(m, NOW, actor=ra.BOT) for m in core]
        settled = go(then(body, pending=core, more=resent))[2]
        self.assertEqual(settled.reviewers, [])
        self.assertIn(f"awaiting `{core[0]}`", settled.comments[-1][2])
        self.assertNotIn("approved", settled.comments[-1][2])

        # One request fails: the reopen stays on record and the next ordinary run makes only that request.
        stuck = go(then(routed), reopen="subject", writes=Writes(fail=[core[0]]))[2]
        body = stuck.comments[-1][2]
        self.assertIn(f"could not ask `{core[0]}` for another look, the next run asks again", body)
        self.assertIn("- Reopen not carried out yet: subject review, reopened at head `1111111` (the request failed). "
                      "The next run retries it.", body)
        rec = record_of(body)
        waiting = {"subject": {"head": HEAD, "reason": "request-failed", "empty": False, "at": NOW}}
        self.assertEqual((rec["pending_reopen"], rec["rounds"]), (waiting, {}))
        retry = go(then(body, pending=core[1:], more=resent[1:]))[2]
        self.assertEqual(retry.reviewers, [core[0]])
        done = retry.comments[-1][2]
        rec = record_of(done)
        self.assertEqual((rec["pending_reopen"], rec["rounds"], rec["round_heads"]), ({}, {"subject": NOW}, {"subject": HEAD}))
        self.assertEqual(go(then(done, pending=core, more=resent))[2].reviewers, [])

    def test_record_is_read_strictly_and_never_names_someone_the_rules_would_not(self):
        good = ra.format_record({"schema": 1, "roles": {"subject": "Fixture-R02", "second_reader": "x y"},
                                 "core_docs": ["fixture-r03", 7, "bad login"], "core_docs_confirmed_head": "yes",
                                 "rounds": {"subject": "2026-12-15T00:00:00Z", "second_reader": "yesterday"}})
        rec = ra.parse_record("text\n" + good + "\n")
        self.assertEqual(rec["holders"], {"subject": "fixture-r02"})
        self.assertEqual((rec["core_docs"], rec["core_docs_confirmed_head"]), (["fixture-r03"], None))
        self.assertEqual(ra.parse_record(ra.format_record({"schema": 1, "core_docs_confirmed_head": HEAD}))["core_docs_confirmed_head"], HEAD)
        self.assertEqual(rec["rounds"], {"subject": "2026-12-15T00:00:00Z"})
        self.assertEqual(rec["pending_reopen"], {})
        listed = ra.format_record({"schema": 1, "pending_reopen": {
            "second_reader": {"head": HEAD, "reason": "<b>@someone</b>", "empty": "yes"},
            "subject": {"head": "not a sha", "reason": "request-failed"}, "all": {"head": HEAD}, "core_docs": {"head": HEAD}}})
        self.assertEqual(ra.parse_record(listed)["pending_reopen"],
                         {"second_reader": {"head": HEAD, "reason": "not-sent", "empty": False, "at": None}})
        timed = ra.format_record({"schema": 1, "pending_reopen": {"subject": {"head": HEAD, "at": NOW}, "second_reader": {"head": HEAD, "at": "soon"}}})
        self.assertEqual([v["at"] for v in ra.parse_record(timed)["pending_reopen"].values()], [NOW, None])
        for bad in ("subject", ["subject"], {"subject": "yes"}):
            self.assertEqual(ra.parse_record(ra.format_record({"schema": 1, "pending_reopen": bad}))["pending_reopen"], {})
        for bad in ("", "<!-- reviewer-router:record {not json} -->", "<!-- reviewer-router:record [] -->",
                    ra.format_record({"schema": 2, "roles": {"subject": "fixture-r02"}}),
                    "x " + good):  # not on a line of its own
            self.assertEqual(ra.parse_record(bad)["holders"], {})
        # A record naming an outsider, the author, or a comment that is not the router's changes nothing.
        base = go(world())[2].reviewers
        for holders in ({"subject": "not-on-roster", "second_reader": "outsider"}, {"subject": "outsider"}):
            body = ra.MARKER_INCOMPLETE + "\n" + ra.format_record({"schema": 1, "roles": holders}) + "\n"
            mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": body}
            self.assertEqual(go(world(comments=[mine]))[2].reviewers, base)
        forged = ra.MARKER + "\n" + ra.format_record({"schema": 1, "roles": {"subject": ROSTER.members[0]}}) + "\n"
        self.assertEqual(go(world(comments=[{"id": 5, "user": user("outsider"), "body": forged}]))[2].reviewers, base)

    def test_abandoned_pass_keeps_the_earlier_record_as_it_was(self):
        w, subject, second = self.first()
        resp = left_by(w)
        line = ra._RECORD.search(w.comments[-1][2]).group(0)
        settled, moved = pull(requested=w.reviewers), pull(requested=w.reviewers, head="9" * 40)
        resp[f"repos/{REPO}/pulls/{N}"] = {"__sequence__": [settled, settled, moved, moved, moved, settled, settled]}
        out = go(resp)[2]
        self.assertEqual(out.reviewers, [])
        for _, _, body in out.comments:
            self.assertIn(line, body)

    def test_dry_run_reads_the_record_and_writes_nothing(self):
        w, subject, second = self.first()
        code, summary, out, _ = go(left_by(w, files=self.GAME), mode_cap="dry-run")
        self.assertEqual(out.sent, [])
        self.assertIn(f"- Subject review (Game theory): awaiting `{subject}`", summary)
        self.assertIn(f"- Second reader: awaiting `{second}`", summary)
        self.assertNotIn("reviewer-router:record", summary)

    def test_command_line_reopen_names_a_role(self):
        self.assertEqual(ra.reopened_roles(None), [])
        self.assertEqual(ra.reopened_roles("none"), [])
        self.assertEqual(ra.reopened_roles("anything"), [])
        self.assertEqual(ra.reopened_roles("subject"), ["subject"])
        self.assertEqual(ra.reopened_roles("second_reader", core_docs_group=True), ["second_reader", "core_docs"])
        self.assertEqual(ra.reopened_roles(True, core_docs_group=True), ["all"])
        self.assertEqual(ra.reopened_roles(None, core_docs_group=True), ["core_docs"])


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

    def test_committed_mode_is_live(self):
        # A deliberate change to the production mode should update this guard.
        cfg = ra.parse_config((self.ROOT / ra.CONFIG_PATH).read_text(encoding="utf-8"))
        self.assertEqual(cfg["mode"], "live")

    def test_reopen_input_is_a_fixed_choice_of_roles(self):
        text = (self.ROOT / ".github/workflows/reviewer_router.yaml").read_text(encoding="utf-8")
        self.assertIn("REOPEN: ${{ github.event_name == 'workflow_dispatch' && inputs.reopen || 'none' }}", text)
        self.assertIn('case "$REOPEN" in\n            subject|second_reader|architecture|all)\n'
                      '              args+=(--reopen "$REOPEN")', text)
        self.assertEqual(text.count('--reopen "'), 1)
        # A note goes only with a reopen, as one argument, and the script checks it.
        self.assertIn('if [ -n "$REOPEN_NOTE" ]; then args+=(--reopen-note "$REOPEN_NOTE"); fi', text)
        self.assertEqual(text.count("--reopen-note"), 1)
        for role in ra.REOPEN_CHOICES:
            self.assertIn(f"          - {role}\n", text)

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
