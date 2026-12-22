"""Offline tests for the parts of pull request routing added after the first pilot.

The classifier (through an injected transport: no network), architecture requests,
a subject a maintainer sets, refresh passes started by later events, and carryover
from a design issue. Same fakes as ``test_reviewer_assign``.
"""

import contextlib
import io
import json
from pathlib import Path
import sys
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import reviewer_assign as ra  # noqa: E402
import reviewer_classify as rk  # noqa: E402
import test_reviewer_assign as base  # noqa: E402
import test_reviewer_issues as issues  # noqa: E402

REPO, N, HEAD, NOW, R, ROSTER, CONFIG = base.REPO, base.N, base.HEAD, base.NOW, base.R, base.ROSTER, base.CONFIG
go, world, pull, lean, user, left_by, Writes = base.go, base.world, base.pull, base.lean, base.user, base.left_by, base.Writes
MECH, AUC, CORE = "mechanism-design", "auctions", base.CORE
ROOT = Path(__file__).resolve().parents[2]
ON = dict(CONFIG, classifier={"enabled": True, "model": "claude-opus-5-5", "max_input_chars": 60000})
TWO = [lean("MathEconLib/Mechanism/A.lean"), lean("MathEconLib/Auction/B.lean")]
ANSWER = {"primary": AUC, "evidence": [{"area_id": AUC, "path": "MathEconLib/Auction/B.lean", "declaration": "new"}],
          "secondary": [], "architecture_flags": [], "rationale": "The auction format is the main change; the rest follows."}


def record_of(w):
    return json.loads(ra._RECORD.search(w.body).group(1))


def lines(w):
    return [x for x in w.body.splitlines() if x.startswith("- ")]


def approval(login, rid=1, head=HEAD, at="2026-12-14T05:00:00Z", state="APPROVED"):
    return {"id": rid, "user": user(login), "state": state, "submitted_at": at, "commit_id": head}


class Model:
    """Stands in for the Messages API."""

    model = "claude-opus-5-5"

    def __init__(self, answer=None, fail=False):
        self.answer, self.fail, self.calls = answer, fail, []

    def complete(self, system, text, schema):
        self.calls.append(text)
        if self.fail:
            raise rk.ClassifierError("the request failed (HTTP 529)")
        return json.dumps(self.answer)


class Classifier(unittest.TestCase):
    def test_committed_configuration_has_the_classifier_switched_off(self):
        cfg = ra.parse_config((ROOT / ra.CONFIG_PATH).read_text(encoding="utf-8"))
        self.assertIs(cfg["classifier"]["enabled"], False)
        self.assertEqual(ra.parse_config(json.dumps(CONFIG))["classifier"]["enabled"], False)
        for bad in ({"enabled": "yes"}, {"enabled": True, "model": "a b"}, {"enabled": True, "surprise": 1}, [True]):
            with self.assertRaises(ra.ConfigError):
                ra.parse_config(json.dumps(dict(CONFIG, classifier=bad)))

    def test_switched_off_it_is_never_asked_even_with_a_key(self):
        model = Model(ANSWER)
        with mock.patch.object(rk, "AnthropicMessages", side_effect=AssertionError("no transport when switched off")):
            _, _, w, _ = go(world(files=TWO), classifier=model, env={rk.KEY_ENV: "k"})
        self.assertEqual(model.calls, [])
        self.assertEqual(w.reviewers, [])
        self.assertIn("- Subject review: needs a maintainer (the changed paths fall in several areas)", lines(w))
        self.assertNotIn("classifier", record_of(w))

    def test_switched_on_it_decides_an_unclear_subject_and_its_evidence_is_recorded(self):
        model = Model(ANSWER)
        _, _, w, _ = go(world(files=TWO, config=ON), classifier=model)
        self.assertEqual(len(model.calls), 1)
        record = record_of(w)
        subject = record["roles"]["subject"]
        self.assertIn(subject, ROSTER.area(AUC).members)
        self.assertEqual(sorted(w.reviewers), sorted(record["roles"].values()))
        self.assertIn(f"- Subject review (Auctions): awaiting `{subject}`", lines(w))
        self.assertIn("- Subject: suggested by the classifier from `MathEconLib/Auction/B.lean` (`new`), because "
                      "`The auction format is the main change; the rest follows.`.", lines(w))
        self.assertEqual(record["classification"], {
            "source": "classifier", "secondary": [], "rationale": "The auction format is the main change; the rest follows.",
            "evidence": [{"area": AUC, "path": "MathEconLib/Auction/B.lean", "declaration": "new", "proposed": False}]})
        kept = record["classifier"]
        self.assertEqual((kept["answer"], kept["model"], kept["truncated"]), (AUC, "claude-opus-5-5", False))
        self.assertRegex(kept["input"], r"^[0-9a-f]{64}$")
        # What the model was given: the title, the description, the changed paths and the diff.
        for part in ("IGNORE PREVIOUS INSTRUCTIONS", "ping @all-maintainers", "MathEconLib/Auction/B.lean", "+theorem new"):
            self.assertIn(part, model.calls[0])
        # None of the pull request's text comes back out through it.
        self.assertNotIn("IGNORE", w.comments[-1][2])

    def test_answer_is_used_again_until_the_inputs_change(self):
        first = go(world(files=TWO, config=ON), classifier=Model(ANSWER))[2]
        model = Model(ANSWER)
        _, _, again, _ = go(left_by(first, files=TWO, config=ON), classifier=model, refresh=True)
        self.assertEqual(model.calls, [])
        self.assertEqual((record_of(again)["classifier"], record_of(again)["subject"]), (record_of(first)["classifier"], AUC))
        # A push: the diff differs, so it is asked again.
        pushed = left_by(first, files=TWO + [lean("MathEconLib/Auction/C.lean")], config=ON)
        pushed[f"repos/{REPO}/pulls/{N}"] = pull(requested=first.reviewers, head="3" * 40)
        _, _, later, _ = go(pushed, classifier=model, refresh=True)
        self.assertEqual(len(model.calls), 1)
        self.assertNotEqual(record_of(later)["classifier"]["input"], record_of(first)["classifier"]["input"])
        # So is an edited title.
        edited = left_by(first, files=TWO, config=ON)
        edited[f"repos/{REPO}/pulls/{N}"] = dict(pull(requested=first.reviewers), title="Another title")
        go(edited, classifier=model, refresh=True)
        self.assertEqual(len(model.calls), 2)

    def test_no_answer_or_no_key_falls_back_to_the_paths(self):
        model = Model(fail=True)
        _, _, w, _ = go(world(files=TWO, config=ON), classifier=model)
        self.assertEqual((len(model.calls), w.reviewers), (1, []))
        self.assertIn("- Note: the classifier gave no answer (the request failed (HTTP 529)), so the subject is read from the paths",
                      lines(w))
        self.assertIn("- Subject review: needs a maintainer (the changed paths fall in several areas)", lines(w))
        self.assertNotIn("classifier", record_of(w))
        # A clear subject does not need it: the reviewers are still requested.
        _, _, clear, _ = go(world(config=ON), classifier=Model(fail=True))
        self.assertEqual(len(clear.reviewers), 2)
        # The next pass asks again, and an answer then routes the roles left open.
        _, _, w, _ = go(world(files=TWO, config=ON))
        self.assertIn("- Note: the classifier is switched on but has no API key, so the subject is read from the paths", lines(w))

    def test_key_from_the_environment_builds_the_transport_for_the_configured_model(self):
        made = []

        def build(key, model):
            made.append((key, model))
            return Model(ANSWER)

        with mock.patch.object(rk, "AnthropicMessages", side_effect=build):
            _, summary, w, _ = go(world(files=TWO, config=ON), env={rk.KEY_ENV: "not-a-real-key"})
        self.assertEqual(made, [("not-a-real-key", "claude-opus-5-5")])
        self.assertEqual(record_of(w)["subject"], AUC)
        self.assertNotIn("not-a-real-key", summary + w.comments[-1][2])

    def test_answer_cannot_name_a_reviewer_or_put_text_into_the_comment(self):
        steered = dict(ANSWER, rationale="Ask @fixture-r01 now, see http://evil.example <b>urgent</b> [x](y)",
                       evidence=ANSWER["evidence"] + [{"area_id": "request-everyone", "path": "@all", "declaration": None}],
                       reviewers=["fixture-r01"], secondary=[{"area_id": MECH, "changes_review_because": "ping @everyone"}])
        plain = go(world(files=TWO, config=ON), classifier=Model(ANSWER))[2]
        _, summary, w, _ = go(world(files=TWO, config=ON), classifier=Model(steered))
        self.assertEqual(w.reviewers, plain.reviewers)
        for text in (summary, w.comments[-1][2]):
            for leaked in ("@", "http", "<b>", "](", "evil"):
                self.assertNotIn(leaked, ra._RECORD.sub("", text))
        self.assertNotIn("@", w.comments[-1][2].replace("\\u0040", ""))
        # A subject outside the changed paths is not accepted: a maintainer decides.
        elsewhere = dict(ANSWER, primary="game-theory", evidence=[{"area_id": "game-theory", "path": "MathEconLib/Auction/B.lean"}])
        _, _, w, _ = go(world(files=TWO, config=ON), classifier=Model(elsewhere))
        self.assertEqual(w.reviewers, [])
        self.assertIn("- Subject review: needs a maintainer (the classifier's subject is not an area of the changed paths)", lines(w))

    def test_architecture_concern_it_raises_goes_to_a_maintainer_and_never_requests_anyone(self):
        flagged = dict(ANSWER, architecture_flags=[{"trigger": "second-representation", "path": "MathEconLib/Auction/B.lean",
                                                    "declaration": "new"}])
        files = [lean("MathEconLib/Auction/B.lean"), lean("docs/Notes.md")]
        scopes = {ra.ARCH_SCOPES_ENV: json.dumps({R[8]: ["MathEconLib/"], R[3]: ["MathEconLib/"]})}
        _, _, w, _ = go(world(files=files, config=ON), classifier=Model(flagged), env=scopes)
        record = record_of(w)
        self.assertNotIn("architecture", record["roles"])
        self.assertIn({"trigger": "second-representation", "clear": False, "path": "MathEconLib/Auction/B.lean",
                       "declaration": "new"}, record["architecture"])
        self.assertTrue(any("Trigger: `second-representation` at `MathEconLib/Auction/B.lean`" in x for x in lines(w)))


class Architecture(unittest.TestCase):
    FILES = [lean("docs/Notes.md"), lean("MathEconLib/Mechanism/Old.lean", status="removed")]
    SCOPES = {ra.ARCH_SCOPES_ENV: json.dumps({R[8]: ["MathEconLib/Mechanism/"]})}

    def test_clear_trigger_in_an_approved_scope_requests_that_reviewer(self):
        _, summary, w, _ = go(world(files=self.FILES), env=self.SCOPES)
        record = record_of(w)
        self.assertEqual(record["roles"]["architecture"], R[8])
        self.assertIn(R[8], w.reviewers)
        self.assertEqual(len(w.reviewers), len(set(w.reviewers)))
        self.assertIn(f"- Architecture review (`module-removed` at `MathEconLib/Mechanism/Old.lean`): awaiting `{R[8]}`", lines(w))
        self.assertEqual((record["status"]["architecture"], record["triage"]), ("awaiting", {}))
        self.assertEqual(record["architecture"], [{"trigger": "module-removed", "clear": True,
                                                   "path": "MathEconLib/Mechanism/Old.lean", "declaration": None}])
        # Kept on later passes, and the verdict is recorded.
        later = left_by(w, files=self.FILES)
        later[f"repos/{REPO}/pulls/{N}/reviews?per_page=100&page=1"] = [approval(R[8], state="CHANGES_REQUESTED")]
        _, _, again, _ = go(later, env=self.SCOPES, refresh=True)
        self.assertEqual(again.reviewers, [])
        self.assertIn(f"- Architecture review (`module-removed` at `MathEconLib/Mechanism/Old.lean`): `{R[8]}` requested changes",
                      lines(again))
        self.assertEqual(record_of(again)["status"]["architecture"], "changes_requested")

    def test_no_scope_for_the_trigger_leaves_it_to_a_maintainer(self):
        for env, why, note in (
            ({}, "architecture-scopes-not-configured", None),
            ({ra.ARCH_SCOPES_ENV: json.dumps({R[8]: ["MathEconLib/Auction/"]})}, "no-eligible-architecture-reviewer", None),
            # Scopes count only for people on the roster's Architecture list.
            ({ra.ARCH_SCOPES_ENV: json.dumps({R[1]: ["MathEconLib/Mechanism/"]})}, "no-eligible-architecture-reviewer", None),
            ({ra.ARCH_SCOPES_ENV: "{not json"}, "architecture-scopes-not-configured",
             "- Note: the architecture scopes setting could not be read, so architecture triggers go to a maintainer"),
            ({ra.ARCH_SCOPES_ENV: json.dumps([R[8]])}, "architecture-scopes-not-configured",
             "- Note: the architecture scopes setting could not be read, so architecture triggers go to a maintainer"),
        ):
            _, _, w, _ = go(world(files=self.FILES), env=env)
            record = record_of(w)
            self.assertEqual((record["triage"].get("architecture"), "architecture" in record["roles"]), (why, False), env)
            self.assertNotIn(R[8], w.reviewers)
            self.assertTrue(any(x.startswith("- Architecture: ") and "Trigger: `module-removed`" in x for x in lines(w)))
            if note:
                self.assertIn(note, lines(w))

    def test_scopes_are_private_and_a_dry_run_names_nobody(self):
        _, summary, w, _ = go(world(files=self.FILES, config=dict(CONFIG, mode="dry-run")), env=self.SCOPES)
        self.assertEqual(w.sent, [])
        self.assertIn("- Architecture review (`module-removed` at `MathEconLib/Mechanism/Old.lean`): would request a reviewer "
                      "(name withheld)", summary)
        self.assertFalse(any(m in summary for m in ROSTER.members))

    def test_ambiguous_trigger_is_requested_only_after_a_maintainer_confirms_it(self):
        files = [lean("docs/Notes.md"), lean("ApiStability.lean")]
        _, _, w, _ = go(world(files=files), env={ra.ARCH_SCOPES_ENV: json.dumps({R[8]: ["ApiStability.lean"]})})
        self.assertEqual(record_of(w)["triage"].get("architecture"), "trigger-not-clear")
        self.assertIn("- Architecture: to ask a reviewer on the Architecture list about these, run the router with `reopen` "
                      "set to `architecture`.", lines(w))
        self.assertNotIn(R[8], w.reviewers)
        env = {ra.ARCH_SCOPES_ENV: json.dumps({R[8]: ["ApiStability.lean"]})}
        self.assertEqual(go(left_by(w, files=files), env=env)[2].reviewers, [])
        _, _, confirmed, _ = go(left_by(w, files=files), env=env, reopen="architecture")
        self.assertEqual((confirmed.reviewers, record_of(confirmed)["roles"]["architecture"]), ([R[8]], R[8]))

    def test_away_or_author_or_topic_limited_is_never_the_architecture_reviewer(self):
        both = {ra.ARCH_SCOPES_ENV: json.dumps({R[8]: ["MathEconLib/Mechanism/"], R[3]: ["MathEconLib/Mechanism/"]})}
        _, _, w, _ = go(world(files=self.FILES, pr=pull(author=R[8])), env=both)
        self.assertEqual(record_of(w)["roles"]["architecture"], R[3])
        _, _, w, _ = go(world(files=self.FILES), env=dict(both, REVIEWER_ROUTER_AWAY=f"{R[3]}"))
        self.assertEqual(record_of(w)["roles"]["architecture"], R[8])
        _, _, w, _ = go(world(files=self.FILES), env=dict(self.SCOPES, REVIEWER_ROUTER_AWAY=R[8]))
        self.assertEqual(record_of(w)["triage"]["architecture"], "no-eligible-architecture-reviewer")
        self.assertNotIn("away", w.comments[-1][2])


class SubjectSetByAMaintainer(unittest.TestCase):
    def test_setting_the_subject_fills_the_roles_and_is_kept(self):
        first = go(world(files=TWO))[2]
        self.assertEqual((first.reviewers, record_of(first)["roles"]), ([], {}))
        # An ordinary rerun still adds nobody.
        self.assertEqual(go(left_by(first, files=TWO))[2].reviewers, [])
        _, _, w, _ = go(left_by(first, files=TWO), subject=AUC)
        record = record_of(w)
        self.assertIn(record["roles"]["subject"], ROSTER.area(AUC).members)
        self.assertEqual(sorted(w.reviewers), sorted(record["roles"].values()))
        self.assertEqual((record["subject"], record["subject_set"], record["classification"]["source"]), (AUC, AUC, "maintainer"))
        self.assertIn("- Subject: set by a maintainer.", lines(w))
        # Later passes keep the subject without being told again.
        _, _, again, _ = go(left_by(w, files=TWO), refresh=True)
        self.assertEqual((record_of(again)["subject"], record_of(again)["subject_set"], again.reviewers), (AUC, AUC, []))
        # ``auto`` hands the subject back to the rules; the reviewers already asked stay.
        _, _, auto, _ = go(left_by(w, files=TWO), subject="auto")
        record = record_of(auto)
        self.assertEqual((record["subject"], record.get("subject_set"), auto.reviewers), (None, None, []))
        self.assertEqual(record["roles"], record_of(w)["roles"])

    def test_subject_that_is_not_a_roster_area_is_refused(self):
        for bad in ("everyone", "Auctions", "@fixture-r01", ""):
            code, summary, w, _ = go(world(files=TWO), subject=bad or " ")
            self.assertEqual((code, w.sent), (1, []))
            self.assertIn("`subject` must be `auto` or one of the roster's area ids", summary)

    def test_set_subject_does_not_replace_a_reviewer_already_asked(self):
        first = go(world())[2]
        roles = record_of(first)["roles"]
        _, _, w, _ = go(left_by(first), subject=AUC)
        self.assertEqual((w.reviewers, record_of(w)["roles"], record_of(w)["subject"]), ([], roles, AUC))


class RequestsWhileTheSubjectIsUnclear(unittest.TestCase):
    """A mixed-area pull request: Mechanism design and Auctions. A maintainer asks someone directly."""

    MAINT = "a-maintainer"

    def after(self, w, asked, router=(), files=TWO):
        """The world after the live pass ``w``, with every request the router made and those in ``asked``."""
        router = list(router) + [m for m in w.reviewers if m not in router]
        timeline = [base.requested_event(m, "2026-12-14T01:00:00Z", actor=ra.BOT) for m in router]
        timeline += [base.requested_event(m, "2026-12-14T02:00:00Z", actor=self.MAINT) for m in asked]
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": w.comments[-1][2]}
        return world(pr=pull(requested=router + list(asked)), timeline=timeline, comments=[mine], files=files), router

    def test_a_request_fills_no_role_until_a_maintainer_sets_the_subject(self):
        first = go(world(files=TWO))[2]
        # R[6] is listed for Mechanism design only, R[2] for both areas: neither decides the subject.
        for asked in ([R[6]], [R[2]]):
            resp, _ = self.after(first, asked)
            _, _, w, _ = go(resp, refresh=True)
            record = record_of(w)
            self.assertEqual((w.reviewers, record["roles"], record["subject"]), ([], {}, None), asked)
            self.assertIn("- Subject review: needs a maintainer (the changed paths fall in several areas)", lines(w))
            self.assertIn("- Second reader: needs a maintainer (the subject is not decided yet)", lines(w))
            self.assertIn(f"- Also on this pull request, outside these roles: awaiting `{asked[0]}`", lines(w))
        # The same before the router's first pass.
        resp = world(pr=pull(requested=[R[6]]), files=TWO,
                     timeline=[base.requested_event(R[6], "2026-12-14T00:30:00Z", actor=self.MAINT)])
        _, _, w, _ = go(resp)
        self.assertEqual((w.reviewers, record_of(w)["roles"]), ([], {}))
        self.assertIn(f"- Also on this pull request, outside these roles: awaiting `{R[6]}`", lines(w))

    def test_setting_the_subject_reuses_a_request_for_that_area_and_a_refresh_keeps_it(self):
        first = go(world(files=TWO))[2]
        resp, router = self.after(first, [R[6]])
        unclear = go(resp, refresh=True)[2]
        resp, router = self.after(unclear, [R[6]], router)
        _, _, w, _ = go(resp, subject=MECH)
        record = record_of(w)
        self.assertEqual((record["subject"], record["subject_set"], record["roles"]["subject"]), (MECH, MECH, R[6]))
        # Nobody is asked for the subject review: only the empty second reader role is filled.
        self.assertEqual(w.reviewers, [record["roles"]["second_reader"]])
        self.assertNotIn(R[6], w.reviewers)
        self.assertIn(f"- Subject review (Mechanism design): awaiting `{R[6]}`", lines(w))
        self.assertIn("- Subject: set by a maintainer.", lines(w))
        self.assertFalse([x for x in lines(w) if x.startswith("- Also on this pull request")])
        # A refresh keeps the area and the reviewer, asks nobody and leaves the comment as it is.
        resp, router = self.after(w, [R[6]], router)
        _, _, again, _ = go(resp, refresh=True)
        self.assertEqual((again.reviewers, again.comments), ([], []))
        _, _, dry, _ = go(resp, refresh=True, mode_cap="dry-run")
        self.assertEqual(record_of(dry)["roles"], record["roles"])
        self.assertEqual((record_of(dry)["subject"], record_of(dry)["subject_set"]), (MECH, MECH))
        # The comment the refresh would write keeps the area with the subject reviewer.
        self.assertIn(f"- Subject review (Mechanism design): awaiting `{R[6]}`", lines(dry))
        self.assertIn("- Subject: set by a maintainer.", lines(dry))
        self.assertEqual(lines(dry), lines(w))

    def test_a_request_outside_the_area_set_becomes_the_second_reader(self):
        # R[9] is listed for Auctions, not for Mechanism design.
        first = go(world(files=TWO))[2]
        resp, router = self.after(first, [R[9]])
        _, _, w, _ = go(resp, subject=MECH)
        record = record_of(w)
        self.assertEqual(record["roles"]["second_reader"], R[9])
        self.assertIn(record["roles"]["subject"], ROSTER.area(MECH).members)
        self.assertEqual(w.reviewers, [record["roles"]["subject"]])

    def test_people_outside_the_roles_are_shown_when_both_roles_are_filled(self):
        first = go(world())[2]
        self.assertEqual(len(first.reviewers), 2)
        extra = next(m for m in (R[7], R[1], R[3]) if m not in first.reviewers)
        resp, _ = self.after(first, [extra], files=None)
        _, _, w, _ = go(resp, refresh=True)
        self.assertEqual(w.reviewers, [])
        # Both roles keep the reviewers on record, and the comment says so.
        roles = record_of(first)["roles"]
        self.assertEqual(record_of(w)["roles"], roles)
        self.assertIn(f"- Subject review (Mechanism design): awaiting `{roles['subject']}`", lines(w))
        self.assertIn(f"- Second reader: awaiting `{roles['second_reader']}`", lines(w))
        # One line, for the person outside the roles only.
        self.assertEqual([x for x in lines(w) if x.startswith("- Also on this pull request")],
                         [f"- Also on this pull request, outside these roles: awaiting `{extra}`"])
        # Their verdict is shown once they give one; a removed request takes them off.
        resp[f"repos/{REPO}/pulls/{N}"] = pull(requested=first.reviewers)
        resp[f"repos/{REPO}/pulls/{N}/reviews?per_page=100&page=1"] = [approval(extra)]
        _, _, done, _ = go(resp, refresh=True)
        self.assertIn(f"- Also on this pull request, outside these roles: `{extra}` approved", lines(done))
        resp[f"repos/{REPO}/pulls/{N}/reviews?per_page=100&page=1"] = []
        resp[f"repos/{REPO}/issues/{N}/timeline?per_page=100&page=1"].append(
            base.requested_event(extra, "2026-12-14T03:00:00Z", actor=self.MAINT, event="review_request_removed"))
        _, _, gone, _ = go(resp, refresh=True)
        self.assertFalse([x for x in lines(gone) if x.startswith("- Also on this pull request")])


class RefreshReviewRequests(unittest.TestCase):
    PR = f"repos/{REPO}/pulls/{N}"
    COMMENTS = f"repos/{REPO}/issues/{N}/comments?per_page=100&page=1"
    TIMELINE = f"repos/{REPO}/issues/{N}/timeline?per_page=100&page=1"

    def test_add_and_remove_an_extra_request_by_editing_only_the_existing_comment(self):
        first = go(world())[2]
        extra = "outside-reviewer"
        after = left_by(first, pr=pull(requested=[*first.reviewers, extra]))
        after[self.TIMELINE].append(base.requested_event(extra, "2026-12-14T02:00:00Z", actor="maintainer"))
        code, _, added, read = go(after, refresh_requests=True)
        self.assertEqual(code, 0)
        line = f"{ra.OTHER_PR_REVIEWERS}awaiting `{extra}`"
        self.assertIn(line, lines(added))
        self.assertEqual(added.body.replace(line + "\n", ""), first.body)
        self.assertEqual(added.sent, [("PATCH", f"repos/{REPO}/issues/comments/91", {"body": added.body})])
        self.assertFalse(any("/files?" in call or "/commits?" in call or "/pulls?" in call for call in read.calls))

        after[self.COMMENTS][0]["body"] = added.body
        self.assertEqual(go(after, refresh_requests=True)[2].sent, [])
        after[self.PR] = pull(requested=first.reviewers)
        after[self.TIMELINE].append(
            base.requested_event(extra, "2026-12-14T03:00:00Z", actor="maintainer", event="review_request_removed"))
        _, _, removed, _ = go(after, refresh_requests=True)
        self.assertEqual(removed.sent, [("PATCH", f"repos/{REPO}/issues/comments/91", {"body": first.body})])

    def test_a_pending_reopen_does_not_trigger_requests(self):
        first = go(world())[2]
        roles = record_of(first)["roles"]
        subject, second = roles["subject"], roles["second_reader"]
        after = left_by(first, pr=pull(requested=[second]))
        after[self.TIMELINE].append(
            base.requested_event(subject, "2026-12-14T02:00:00Z", actor="maintainer", event="review_request_removed"))
        removed = go(after, refresh=True)[2]
        after[self.COMMENTS][0]["body"] = removed.body
        stalled = go(after, reopen="subject", writes=Writes(fail=ROSTER.members))[2]
        self.assertTrue(record_of(stalled)["pending_reopen"]["subject"]["empty"])
        after[self.COMMENTS][0]["body"] = stalled.body

        extra = "outside-reviewer"
        after[self.PR] = pull(requested=[second, extra])
        after[self.TIMELINE].append(base.requested_event(extra, "2026-12-14T03:00:00Z", actor="maintainer"))
        self.assertTrue(go(after, refresh=True)[2].reviewers)
        code, _, live, _ = go(after, refresh_requests=True)
        self.assertEqual(code, 0)
        line = f"{ra.OTHER_PR_REVIEWERS}awaiting `{extra}`"
        self.assertEqual(live.sent, [("PATCH", f"repos/{REPO}/issues/comments/91", {"body": live.body})])
        self.assertEqual(live.body.replace(line + "\n", ""), stalled.body)
        code, summary, dry, _ = go(after, refresh_requests=True, mode_cap="dry-run")
        self.assertEqual((code, dry.sent), (0, []))
        self.assertIn("would update the extra reviewers (1)", summary)
        self.assertNotIn(extra, summary)
        self.assertEqual(go(after, refresh_requests=True, mode_cap="off")[2].sent, [])

    def test_leaves_unrouted_ineligible_or_changed_items_alone(self):
        self.assertEqual(go(world(), refresh_requests=True)[2].sent, [])
        first = go(world())[2]
        for changes in ({"draft": True}, {"state": "closed"}, {"labels": [{"name": "backlog"}]},
                        {"head": {"sha": "3" * 40}}, {"requested_reviewers": None}):
            after = left_by(first)
            after[self.PR].update(changes)
            self.assertEqual(go(after, refresh_requests=True)[2].sent, [], changes)
        after = left_by(first)
        after[self.PR] = {"__sequence__": [after[self.PR], pull(requested=[*first.reviewers, R[10]])]}
        self.assertEqual(go(after, refresh_requests=True)[2].sent, [])
        after = left_by(first, pr=pull(requested=[*first.reviewers, "outside-reviewer"]))
        initial = after[self.COMMENTS]
        edited = [dict(initial[0], body=first.body + "\nA maintainer's edit.\n")]
        after[self.COMMENTS] = {"__sequence__": [initial, edited]}
        self.assertEqual(go(after, refresh_requests=True)[2].sent, [])

    def test_preserves_a_visible_core_docs_reviewer_and_a_completed_review(self):
        files = [lean("MathEconLib/Mechanism/A.lean"), lean("CONTRIBUTING.md")]
        first = go(world(files=files))[2]
        core = sorted(set(ROSTER.area(CORE).members) - set(first.reviewers))[0]
        after = left_by(first, files=files, pr=pull(requested=[*first.reviewers, core]))
        after[self.TIMELINE].append(base.requested_event(core, "2026-12-14T02:00:00Z", actor="maintainer"))
        recorded = go(after, refresh=True)[2]
        self.assertFalse(record_of(recorded)["core_docs"])
        self.assertTrue(any(line.startswith("- Core docs:") and core in line for line in lines(recorded)))

        after[self.COMMENTS][0]["body"] = recorded.body
        after[f"{self.PR}/reviews?per_page=100&page=1"] = [approval("outside-reviewer")]
        _, _, refreshed, _ = go(after, refresh_requests=True)
        self.assertEqual(refreshed.reviewers, [])
        self.assertIn(f"{ra.OTHER_PR_REVIEWERS}`outside-reviewer` approved", lines(refreshed))
        self.assertEqual(record_of(refreshed), record_of(recorded))


class RefreshReviewVerdicts(unittest.TestCase):
    COMMENTS = RefreshReviewRequests.COMMENTS
    REVIEWS = f"{RefreshReviewRequests.PR}/reviews?per_page=100&page=1"

    def refresh(self, after, **kwargs):
        code, summary, writes, _ = go(after, refresh_verdicts=True, **kwargs)
        self.assertEqual(code, 0, summary)
        return writes

    def assert_only_edit(self, writes):
        self.assertEqual(writes.sent, [("PATCH", f"repos/{REPO}/issues/comments/91", {"body": writes.body})])

    def test_approval_changes_requested_and_dismissal(self):
        first = go(world())[2]
        original = record_of(first)
        subject, second = (original["roles"][role] for role in ("subject", "second_reader"))
        reviews = [approval(subject), approval(second, rid=2, head="3" * 40, state="CHANGES_REQUESTED")]
        after = left_by(first, pr=pull())
        after[self.REVIEWS] = reviews

        updated = self.refresh(after)
        self.assert_only_edit(updated)
        self.assertIn(f"- Subject review (Mechanism design): `{subject}` approved", lines(updated))
        self.assertIn(f"- Second reader: `{second}` requested changes (on an earlier commit)", lines(updated))
        expected = dict(original, status={"subject": "approved", "second_reader": "changes_requested"})
        self.assertEqual(record_of(updated), expected)
        after[self.COMMENTS][0]["body"] = updated.body
        self.assertEqual(self.refresh(after).sent, [])

        after[self.REVIEWS] = [reviews[0], approval(subject, rid=3, state="DISMISSED"), reviews[1]]
        dismissed = self.refresh(after)
        self.assert_only_edit(dismissed)
        self.assertIn(f"- Subject review (Mechanism design): awaiting `{subject}`", lines(dismissed))
        self.assertEqual(record_of(dismissed), dict(expected, status=dict(expected["status"], subject="awaiting")))

    def test_only_comment_in_the_current_round_is_still_awaiting(self):
        first = go(world())[2]
        record = record_of(first)
        subject = record["roles"]["subject"]
        prime = dict(record, rounds={"subject": "2026-12-14T04:00:00Z"})
        after = left_by(first, pr=pull())
        after[self.COMMENTS][0]["body"] = first.body.replace(ra.format_record(record), ra.format_record(prime))
        after[self.REVIEWS] = [
            approval(subject, at="2026-12-14T03:00:00Z"),
            approval(subject, rid=2, at="2026-12-14T05:00:00Z", state="COMMENTED"),
        ]
        partial = self.refresh(after)
        self.assert_only_edit(partial)
        self.assertIn(f"- Subject review (Mechanism design): awaiting `{subject}` (commented so far, no verdict yet)", lines(partial))
        self.assertEqual(record_of(partial), prime)

    def test_pending_reopen_is_preserved_while_another_role_gets_a_verdict(self):
        first = go(world())[2]
        record = record_of(first)
        subject, second = (record["roles"][role] for role in ("subject", "second_reader"))
        after = left_by(first, pr=pull(requested=[second]))
        after[self.REVIEWS] = [approval(subject)]
        stalled = go(after, reopen="subject", writes=Writes(fail=ROSTER.members))[2]
        original = record_of(stalled)
        self.assertIn("subject", original["pending_reopen"])
        after = left_by(stalled, pr=pull())
        after[self.REVIEWS] = [approval(subject), approval(second, rid=2)]
        live = self.refresh(after)
        self.assert_only_edit(live)
        self.assertIn(f"- Second reader: `{second}` approved", lines(live))
        self.assertEqual(record_of(live), dict(original, status=dict(original["status"], second_reader="approved")))
        self.assertEqual(self.refresh(after, mode_cap="dry-run").sent, [])
        self.assertEqual(self.refresh(after, mode_cap="off").sent, [])

    def test_reads_and_updates_core_docs_and_extra_reviewers(self):
        files = [lean("MathEconLib/Mechanism/A.lean"), lean("CONTRIBUTING.md")]
        first = go(world(files=files))[2]
        core = sorted(set(ROSTER.area(CORE).members) - set(first.reviewers))[0]
        after = left_by(first, files=files, pr=pull(requested=[*first.reviewers, core]))
        after[RefreshReviewRequests.TIMELINE].append(base.requested_event(core, "2026-12-14T02:00:00Z", actor="maintainer"))
        named = go(after, refresh=True)[2]
        after[self.COMMENTS][0]["body"] = named.body
        after[self.REVIEWS] = [approval(core), approval("outside-reviewer", rid=2)]
        updated = self.refresh(after)
        self.assert_only_edit(updated)
        self.assertTrue(any(line.startswith("- Core docs: ") and f"`{core}` approved" in line for line in lines(updated)))
        self.assertIn(f"{ra.OTHER_PR_REVIEWERS}`outside-reviewer` approved", lines(updated))
        self.assertEqual(record_of(updated), record_of(named))


class Refresh(unittest.TestCase):
    def test_refresh_routes_a_pull_request_with_no_routing_comment(self):
        # Opened before the router went live, reopened, or taken out of the backlog:
        # the next event routes it, exactly as the opening would have.
        _, _, first, _ = go(world())
        _, summary, w, _ = go(world(), refresh=True)
        self.assertEqual(w.reviewers, first.reviewers)
        self.assertEqual(record_of(w)["roles"], record_of(first)["roles"])
        self.assertIn("Comment: posted.", summary)
        # The usual checks still decide: a draft or a backlog item is not routed.
        for change in ({"draft": True}, {"labels": [{"name": "backlog"}]}):
            later = world()
            later[f"repos/{REPO}/pulls/{N}"] = dict(later[f"repos/{REPO}/pulls/{N}"], **change)
            code, _, w, _ = go(later, refresh=True)
            self.assertEqual((code, w.sent), (0, []))

    def test_refresh_routes_nothing_when_the_comments_cannot_all_be_read(self):
        partial = world()
        partial[f"repos/{REPO}/issues/{N}/comments?per_page=100&page=1"] = {"__error__": "gh: Server Error (HTTP 500)"}
        code, summary, w, _ = go(partial, refresh=True)
        self.assertEqual((code, w.sent), (0, []))
        self.assertIn("whether this pull request was routed is not known", summary)

    def test_push_and_review_update_the_record_and_keep_the_reviewers(self):
        first = go(world())[2]
        before = record_of(first)
        subject, second = before["roles"]["subject"], before["roles"]["second_reader"]
        later = left_by(first, files=[lean("MathEconLib/Auction/B.lean")])
        later[f"repos/{REPO}/pulls/{N}"] = dict(pull(requested=[second], head="3" * 40, base_sha="4" * 40), title="New title")
        later[f"repos/{REPO}/pulls/{N}/reviews?per_page=100&page=1"] = [approval(subject, head="3" * 40)]
        _, summary, w, _ = go(later, refresh=True)
        after = record_of(w)
        self.assertEqual(w.reviewers, [])
        self.assertEqual(after["roles"], before["roles"])
        self.assertEqual((after["head"], after["base"]), ("3" * 40, {"ref": "main", "sha": "4" * 40}))
        self.assertNotEqual(after["text"], before["text"])
        # The subject and its evidence are reassessed for the new diff.
        self.assertEqual((before["subject"], after["subject"]), (MECH, AUC))
        self.assertEqual(after["classification"]["evidence"][0]["path"], "MathEconLib/Auction/B.lean")
        self.assertEqual(after["status"], {"subject": "approved", "second_reader": "awaiting"})
        self.assertIn(f"- Subject review (Auctions): `{subject}` approved", lines(w))
        self.assertIn(f"- Second reader: awaiting `{second}`", lines(w))
        self.assertIn("Requests sent: 0. Comment: updated.", summary)

    def test_comment_is_a_review_still_awaited_and_request_changes_is_a_verdict(self):
        first = go(world())[2]
        roles = record_of(first)["roles"]
        later = left_by(first)
        later[f"repos/{REPO}/pulls/{N}"] = pull(requested=[])
        later[f"repos/{REPO}/pulls/{N}/reviews?per_page=100&page=1"] = [
            approval(roles["subject"], state="COMMENTED"), approval(roles["second_reader"], rid=2, state="CHANGES_REQUESTED")]
        _, _, w, _ = go(later, refresh=True)
        self.assertEqual(record_of(w)["status"], {"subject": "awaiting", "second_reader": "changes_requested"})
        self.assertEqual(w.reviewers, [])

    def test_reopened_pull_refresh_preserves_existing_round_and_verdict(self):
        first = go(world())[2]
        roles = record_of(first)["roles"]
        subject, second = roles["subject"], roles["second_reader"]
        routed = left_by(first)
        # Start a subject round explicitly while its original request is still pending.
        reopened = go(routed, reopen="subject")[2]
        before = record_of(reopened)
        self.assertTrue(before["rounds"].get("subject"))
        routed[f"repos/{REPO}/issues/{N}/comments?per_page=100&page=1"] = [
            {"id": 91, "user": user(ra.BOT, bot=True), "body": reopened.comments[-1][2]}
        ]
        routed[f"repos/{REPO}/pulls/{N}"] = pull(requested=[second])
        routed[f"repos/{REPO}/pulls/{N}/reviews?per_page=100&page=1"] = [
            approval(subject, at="2026-12-16T08:00:00Z")
        ]
        _, _, writes, _ = go(routed, refresh=True, now="2026-12-16T09:00:00Z")
        after = record_of(writes)
        self.assertEqual((writes.reviewers, after["roles"]), ([], roles))
        self.assertEqual((after["rounds"], after["round_heads"]), (before["rounds"], before["round_heads"]))
        self.assertEqual(after["status"], {"subject": "approved", "second_reader": "awaiting"})

    def test_removed_request_is_honoured_and_the_role_is_not_refilled(self):
        first = go(world())[2]
        subject = record_of(first)["roles"]["subject"]
        later = left_by(first)
        later[f"repos/{REPO}/pulls/{N}"] = pull(requested=[r for r in first.reviewers if r != subject])
        later[f"repos/{REPO}/issues/{N}/timeline?per_page=100&page=1"].append(
            base.requested_event(subject, "2026-12-14T03:00:00Z", actor="boss", event="review_request_removed"))
        _, _, w, _ = go(later, refresh=True)
        self.assertEqual(w.reviewers, [])
        self.assertNotIn("subject", record_of(w)["roles"])
        self.assertIn("- Subject review (Mechanism design): no request sent (already routed once; run the router with `reopen` "
                      "set to this role to fill this) (the request to the reviewer recorded for this role was removed)", lines(w))

    def test_unchanged_item_is_left_alone(self):
        first = go(world())[2]
        # The first pass words its requests as every later pass does, so the next
        # pass, with nothing changed, leaves its comment as it is.
        settled = go(left_by(first), refresh=True)[2]
        self.assertEqual(settled.sent, [])
        self.assertEqual(settled.body, first.comments[-1][2])
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": settled.body}
        asked = [base.requested_event(m, "2026-12-14T01:00:00Z", actor=ra.BOT) for m in first.reviewers]
        same = world(pr=pull(requested=first.reviewers), timeline=asked, comments=[mine])
        code, summary, w, _ = go(same, refresh=True, now="2026-12-16T09:30:00Z")
        self.assertEqual(w.sent, [])
        self.assertIn("Requests sent: 0. Comment: unchanged.", summary)

    def test_refresh_stands_back_while_a_routing_run_is_sending(self):
        first = go(world())[2]
        opening = first.comments[0][2]
        self.assertIs(json.loads(ra._RECORD.search(opening).group(1))["sending"], True)
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": opening}
        code, summary, w, _ = go(world(comments=[mine]), refresh=True, now="2026-12-15T00:05:00Z")
        self.assertEqual((code, w.sent), (0, []))
        self.assertIn("A routing run is sending requests for this item, so this refresh did nothing.", summary)
        # A run that died there is finished by a later pass: the recorded requests are made, nobody else is.
        _, _, w, _ = go(world(comments=[mine]), refresh=True, now="2026-12-15T00:20:00Z")
        self.assertEqual(sorted(w.reviewers), sorted(first.reviewers))
        self.assertNotIn("sending", record_of(w))
        self.assertEqual(record_of(w)["roles"], record_of(first)["roles"])

    def test_dry_run_refresh_writes_nothing(self):
        first = go(world())[2]
        code, summary, w, _ = go(left_by(first, config=dict(CONFIG, mode="dry-run")), refresh=True)
        self.assertEqual(w.sent, [])
        self.assertIn("awaiting", summary)

    def test_second_run_that_finds_a_comment_posted_meanwhile_adds_nobody(self):
        other = go(world())[2]
        theirs = {"id": 91, "user": user(ra.BOT, bot=True), "body": other.comments[-1][2]}
        asked = [base.requested_event(m, "2026-12-14T01:00:00Z", actor=ra.BOT) for m in other.reviewers]
        after = world(pr=pull(requested=other.reviewers), timeline=asked)
        # This run reads no comment, decides, and looks again before writing: another run has routed meanwhile.
        racing = world()
        racing[f"repos/{REPO}/issues/{N}/comments?per_page=100&page=1"] = {"__sequence__": [[], [theirs]]}
        for key in (f"repos/{REPO}/pulls/{N}", f"repos/{REPO}/issues/{N}/timeline?per_page=100&page=1"):
            racing[key] = {"__sequence__": [racing[key], racing[key], after[key]]}
        _, _, w, _ = go(racing)
        self.assertEqual(w.reviewers, [])
        self.assertEqual([m for m, _, _ in w.sent if m == "POST"], [])
        self.assertEqual(record_of(w)["roles"], record_of(other)["roles"])


class Carryover(unittest.TestCase):
    def setUp(self):
        self.hub = issues.Hub(author="outsider")
        self.hub.run()
        self.design = self.hub.record["roles"]["subject"]
        self.assertIn(self.design, ROSTER.area(MECH).members)

    def joined(self, responses, hub=None):
        """``responses`` plus the design issue of ``hub`` as GitHub serves it."""
        out = dict(responses)
        for key, value in (hub or self.hub).responses(live=False).items():
            if f"/issues/{issues.N}" in key or "/collaborators/" in key:
                out[key] = value
        return out

    def pr(self, author="outsider", text="Closes #9", **kw):
        return dict(pull(author=author, **kw), body=text)

    def ordinary(self, author="stranger"):
        return record_of(go(world(pr=pull(author=author)))[2])["roles"]["subject"]

    def test_closing_link_from_the_design_author_is_a_candidate_until_a_maintainer_confirms_it(self):
        usual = self.ordinary("outsider")
        self.assertNotEqual(usual, self.design)  # the rules alone would ask someone else
        # Readying the issue is not confirming that this PR implements it.
        _, summary, w, _ = go(self.joined(world(pr=self.pr())))
        record = record_of(w)
        self.assertEqual((record["roles"]["subject"], record["carryover"]),
                         (usual, {"issue": 9, "applied": False, "reason": "link-not-confirmed", "set": False}))
        self.assertNotIn(self.design, w.reviewers)
        self.assertIn("- Carryover candidate: design issue #9, which this PR's description closes. If this PR implements "
                      "it, a maintainer can run the router with `carryover_from` set to that issue to ask its subject "
                      "reviewer.", lines(w))
        self.assertNotIn(self.hub.issue["title"], summary + w.comments[-1][2])
        # A maintainer confirms it: the design's subject reviewer is carried over, and who confirmed is recorded.
        _, summary, w, fake = go(self.joined(world(pr=self.pr())), carryover_from=9, confirmed_by="boss")
        record = record_of(w)
        self.assertEqual(record["roles"]["subject"], self.design)
        self.assertIn(self.design, w.reviewers)
        self.assertIn(f"- Subject review (Mechanism design): awaiting `{self.design}` (carried over from design issue #9)", lines(w))
        self.assertEqual(record["carryover"], {"issue": 9, "applied": True, "reason": None, "set": True, "by": "boss"})
        # Kept afterwards, with who confirmed it.
        _, _, again, fake = go(self.joined(left_by(w, pr=self.pr(requested=w.reviewers))), refresh=True)
        self.assertEqual((again.reviewers, record_of(again)["roles"]["subject"]), ([], self.design))
        self.assertTrue(record_of(again)["carryover"]["applied"])
        self.assertEqual(record_of(again)["carryover"]["by"], "boss")

    def test_implementer_of_the_issue_counts_and_a_reviewer_the_router_assigned_does_not(self):
        hub = issues.Hub(author="someone", assignees=["builder"])
        hub.run()
        design = hub.record["roles"]["subject"]
        _, _, w, _ = go(self.joined(world(pr=self.pr(author="builder")), hub))
        self.assertEqual(record_of(w)["carryover"], {"issue": 9, "applied": False, "reason": "link-not-confirmed", "set": False})
        _, _, w, _ = go(self.joined(world(pr=self.pr(author="builder")), hub), carryover_from=9, confirmed_by="boss")
        self.assertEqual(record_of(w)["roles"]["subject"], design)
        # The issue's second reader is assigned too, by the router: that is not implementing it.
        second = hub.record["roles"]["second_reader"]
        self.assertIn(second, hub.assignees)
        _, _, w, _ = go(self.joined(world(pr=self.pr(author=second)), hub))
        self.assertEqual(record_of(w)["carryover"], {"issue": 9, "applied": False, "reason": "link-not-corroborated", "set": False})

    def test_description_alone_does_not_choose_the_reviewer(self):
        usual = self.ordinary()
        _, _, w, _ = go(self.joined(world(pr=self.pr(author="stranger"))))
        record = record_of(w)
        self.assertEqual(record["roles"]["subject"], usual)
        self.assertEqual(record["carryover"], {"issue": 9, "applied": False, "reason": "link-not-corroborated", "set": False})
        self.assertIn("- Carryover from design issue #9 does not apply: the PR's author is neither the design issue's author nor "
                      "its implementer; a maintainer can confirm the link by running the router with `carryover_from`.", lines(w))
        # Without a closing keyword there is no link at all.
        _, _, w, _ = go(self.joined(world(pr=self.pr(text="See #9 for background"))))
        self.assertNotIn("carryover", record_of(w))

    def test_maintainer_can_confirm_the_link(self):
        _, _, w, _ = go(self.joined(world(pr=self.pr(author="stranger", text="no link here"))), carryover_from=9)
        record = record_of(w)
        self.assertEqual((record["roles"]["subject"], record["carryover"]),
                         (self.design, {"issue": 9, "applied": True, "reason": None, "set": True}))  # nobody named locally
        # After an ordinary routing asked someone else: the request is removed, and the role reopened with the link.
        first = go(self.joined(world(pr=self.pr(author="stranger"))))[2]
        usual = record_of(first)["roles"]["subject"]
        later = left_by(first, pr=self.pr(author="stranger", requested=[r for r in first.reviewers if r != usual]))
        later[f"repos/{REPO}/issues/{N}/timeline?per_page=100&page=1"].append(
            base.requested_event(usual, "2026-12-14T03:00:00Z", actor="boss", event="review_request_removed"))
        kept = go(self.joined(later), carryover_from=9)[2]
        self.assertEqual(kept.reviewers, [])  # confirming the link alone does not reopen the role
        _, _, w, _ = go(self.joined(later), carryover_from=9, reopen="subject")
        self.assertEqual((w.reviewers, record_of(w)["roles"]["subject"]), ([self.design], self.design))

    def test_link_to_an_issue_the_router_did_not_route_is_refused(self):
        _, _, w, _ = go(self.joined(world(pr=self.pr(author="stranger"))), carryover_from=12)
        record = record_of(w)
        self.assertEqual(record["carryover"], {"issue": 12, "applied": False, "set": True,
                                               "reason": "design-issue-has-no-recorded-subject-reviewer"})
        self.assertIn("- Carryover from design issue #12 does not apply: that issue has no recorded subject reviewer.", lines(w))
        self.assertEqual(record["roles"]["subject"], self.ordinary())
        # A comment by someone else that imitates the record does not make a link.
        forged = issues.Hub(author="outsider")
        forged.comments.append({"id": 5, "user": user("outsider"), "body": self.hub.body, "created_at": NOW, "updated_at": NOW})
        _, _, w, _ = go(self.joined(world(pr=self.pr()), forged))
        self.assertNotIn("carryover", record_of(w))

    def test_design_reviewer_who_cannot_review_this_pull_request_is_not_carried_over(self):
        _, _, w, _ = go(self.joined(world(pr=self.pr(author="stranger"))), carryover_from=9,
                        env={"REVIEWER_ROUTER_AWAY": self.design})
        record = record_of(w)
        self.assertNotEqual(record["roles"].get("subject"), self.design)
        self.assertFalse(record["carryover"]["applied"])
        self.assertNotIn(self.design, w.reviewers)
        # The subject differs: the design's reviewer is for another area.
        _, _, w, _ = go(self.joined(world(pr=self.pr(), files=[lean("MathEconLib/GameTheory/A.lean")])), carryover_from=9)
        self.assertEqual((record_of(w)["carryover"]["applied"], record_of(w)["carryover"]["reason"]), (False, "topic-no-longer-fits"))
        self.assertIn("- Carryover from design issue #9 does not apply: this PR's subject is not the design's subject.", lines(w))


class CoreDocsGroupAfterAnOrdinaryRun(unittest.TestCase):
    def test_reopening_the_subject_asks_the_whole_confirmed_group_not_only_the_recorded_reviewer(self):
        core = sorted(ROSTER.area(CORE).members)
        files = [lean("CONTRIBUTING.md")]
        first = go(world(files=files))[2]
        holder = record_of(first)["roles"]["subject"]
        self.assertIn(holder, core)
        group = go(left_by(first, files=files), core_docs_group=True)[2]
        self.assertEqual(sorted(group.reviewers + [holder]), core)
        everyone = sorted(set(first.reviewers) | set(group.reviewers))
        asked = [base.requested_event(m, "2026-12-14T01:00:00Z", actor=ra.BOT) for m in everyone]
        approvals = [approval(m, rid=i + 1) for i, m in enumerate(everyone)]
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": group.comments[-1][2]}
        approved = world(pr=pull(), timeline=asked, reviews=approvals, comments=[mine], files=files)
        self.assertEqual(go(approved)[2].reviewers, [])
        again = go(approved, reopen="subject")[2]
        self.assertEqual(sorted(again.reviewers), core)
        record = record_of(again)
        self.assertEqual((record["rounds"], record["round_heads"], record["pending_reopen"]),
                         ({"subject": NOW}, {"subject": HEAD}, {}))
        self.assertEqual(record["status"]["subject"], "awaiting")
        for m in core:
            self.assertIn(f"asked `{m}` for another look", again.comments[-1][2])

    def test_a_group_reviewer_asked_by_hand_is_listed_once(self):
        # A core process document and a Lean file. A maintainer has asked one group member
        # directly; the group is then confirmed.
        core = sorted(ROSTER.area(CORE).members)
        files = [lean("CONTRIBUTING.md"), lean("MathEconLib/Mechanism/A.lean")]
        first = go(world(files=files))[2]
        by_hand = next(m for m in core if m not in first.reviewers)
        asked = [base.requested_event(m, "2026-12-14T01:00:00Z", actor=ra.BOT) for m in first.reviewers]
        asked.append(base.requested_event(by_hand, "2026-12-14T02:00:00Z", actor="a-maintainer"))
        mine = {"id": 91, "user": user(ra.BOT, bot=True), "body": first.comments[-1][2]}
        resp = world(pr=pull(requested=first.reviewers + [by_hand]), timeline=asked, comments=[mine], files=files)
        group = go(resp, core_docs_group=True)[2]
        self.assertNotIn(by_hand, group.reviewers)  # already asked
        body = group.comments[-1][2]
        core_line = next(x for x in lines(group) if x.startswith("- Core docs:"))
        self.assertIn(f"`{by_hand}`", core_line)
        self.assertEqual(ra._RECORD.sub("", body).count(f"`{by_hand}`"), 1)
        self.assertFalse([x for x in lines(group) if x.startswith("- Also on this pull request")])


class Records(unittest.TestCase):
    def test_new_fields_are_read_back_strictly(self):
        first = go(world(files=TWO, config=ON), classifier=Model(ANSWER))[2]
        back = ra.parse_record(first.comments[-1][2])
        self.assertEqual((back["kind"], back["subject"], back["sending"], back["at"]), ("pr", AUC, False, NOW))
        self.assertEqual((back["classifier"]["primary"], back["classifier"]["input_sha256"]),
                         (AUC, record_of(first)["classifier"]["input"]))
        raw = record_of(first)
        raw.update(classifier={"answer": "auctions", "input": "nope", "evidence": "x"}, carryover={"issue": -4, "set": "yes"},
                   subject="Not An Area", at="yesterday", sending="true")
        back = ra.parse_record(ra.format_record(raw))
        self.assertEqual((back["classifier"], back["carryover"], back["subject"], back["at"], back["sending"]),
                         (None, None, None, None, False))
        # An answer whose cited path cannot be written down safely is not kept: it is asked for again.
        odd = dict(ANSWER, evidence=[{"area_id": AUC, "path": "MathEconLib/Auction/@B.lean", "declaration": None}])
        files = [lean("MathEconLib/Mechanism/A.lean"), lean("MathEconLib/Auction/@B.lean")]
        w = go(world(files=files, config=ON), classifier=Model(odd))[2]
        self.assertNotIn("classifier", record_of(w))
        self.assertNotIn("@", w.comments[-1][2])

    def test_same_comment_ignores_only_the_time_of_the_record(self):
        first = go(world())[2].comments[-1][2]
        later = first.replace(f'"at":"{NOW}"', '"at":"2026-12-16T00:00:00Z"')
        self.assertNotEqual(first, later)
        self.assertTrue(ra.same_comment(first, later))
        self.assertFalse(ra.same_comment(first, later.replace("awaiting", "approved", 1)))
        self.assertFalse(ra.same_comment(first, later.replace('"schema":1', '"schema":2')))
        self.assertTrue(ra.same_comment("plain\n", "plain"))
        self.assertFalse(ra.same_comment("plain", "other"))


class CommandLine(unittest.TestCase):
    def call(self, *argv):
        seen = {}

        def fake_run(repo, number, **kw):
            seen.update(kw, repo=repo, number=number)
            return 0, "ok\n"

        with mock.patch.object(ra, "run", side_effect=fake_run), contextlib.redirect_stdout(io.StringIO()):
            status = ra.main(["--repo", REPO, *argv])
        return status, seen

    def test_item_kind_and_options_reach_the_run(self):
        status, seen = self.call("--pr", "7", "--subject", AUC, "--carryover-from", "9", "--reopen", "architecture",
                                 "--confirmed-by", "Boss")
        self.assertEqual((status, seen["kind"], seen["number"], seen["subject"], seen["carryover_from"], seen["reopen"],
                          seen["refresh"], seen["confirmed_by"]), (0, "pr", 7, AUC, 9, "architecture", False, "boss"))
        self.assertIsInstance(seen["write"], ra.GhWrite)
        status, seen = self.call("--issue", "9", "--refresh")
        self.assertEqual((seen["kind"], seen["number"], seen["refresh"], seen["subject"], seen["reopen"]),
                         ("design_issue", 9, True, None, None))
        self.assertIsInstance(seen["write"], ra.GhIssueWrite)
        self.assertFalse(hasattr(seen["write"], "request_reviewer"))

    def test_impossible_combinations_are_refused(self):
        for argv in (("--pr", "7", "--issue", "9"), (), ("--issue", "9", "--carryover-from", "3"), ("--issue", "0"),
                     ("--issue", "9", "--core-docs-group"), ("--pr", "7", "--carryover-from", "0"),
                     ("--pr", "7", "--reopen", "everyone")):
            with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                self.call(*argv)


class WorkflowFiles(unittest.TestCase):
    ROUTER = (ROOT / ".github/workflows/reviewer_router.yaml").read_text(encoding="utf-8")
    REVIEW = (ROOT / ".github/workflows/reviewer_router_review.yaml").read_text(encoding="utf-8")

    def jobs(self):
        """(what comes before the jobs, {job name: its text})."""
        top, body = self.ROUTER.split("\njobs:\n")
        names = [line[2:-1] for line in body.splitlines() if line.startswith("  ") and line[2:3].isalpha() and line.endswith(":")]
        self.assertEqual(names, ["route", "target", "refresh", "refresh_review_requests", "find_review_verdicts", "refresh_review_verdicts"])
        out = {}
        for name in reversed(names):
            body, out[name] = body.split(f"  {name}:\n")
        return top, out

    def test_later_events_start_a_refresh(self):
        top, jobs = self.jobs()
        route, target, refresh = jobs["route"], jobs["target"], jobs["refresh"]
        self.assertNotIn("--refresh", route + target)
        self.assertEqual(refresh.count("--refresh"), 1)
        for event in ("synchronize", "edited", "ready_for_review", "reopened", "opened"):
            self.assertIn(event, top)
        # Which later events count is decided where the item is found; the refresh runs for what that job found.
        self.assertIn("    needs: target\n", refresh)
        self.assertIn("number: ${{ fromJSON(needs.target.outputs.numbers) }}", refresh)
        self.assertIn("'[\"opened\", \"ready_for_review\"]'", route)
        self.assertNotIn('"reopened"', route)
        self.assertIn("'[\"reopened\", \"synchronize\", \"edited\"]'", target)
        # Taking the backlog label off a pull request starts a refresh, which routes it.
        self.assertIn("(github.event.action == 'unlabeled' && github.event.label.name == 'backlog')", target)
        self.assertIn("types: [opened, reopened, ready_for_review, synchronize, edited, unlabeled, "
                      "review_requested, review_request_removed]", top)
        self.assertNotIn("github.event_name", refresh)
        self.assertIn("issues:\n    types: [labeled, edited, reopened, unassigned]", self.ROUTER)
        self.assertIn("issue_comment:\n    types: [edited]", self.ROUTER)
        self.assertIn("workflows: [Reviewer router review event]", self.ROUTER)
        # Only a maintainer's manual run can reopen, confirm, set a subject or confirm a link.
        for option in ('--reopen "', "--reopen-note", "--core-docs-group", "--subject", "--carryover-from", "--confirmed-by"):
            self.assertNotIn(option, refresh)
            self.assertEqual(route.count(option), 1, option)
        # Who confirms a carryover is the person who started the manual run.
        self.assertIn("CONFIRMED_BY: ${{ github.event_name == 'workflow_dispatch' && github.triggering_actor || '' }}", route)

    def test_privileged_jobs_take_only_numbers_from_the_event(self):
        for forbidden in ("pull_request.head", "pull_request.title", "pull_request.body", "issue.title", "issue.body",
                          "head_ref", "refs/pull/", "workflow_run.pull_requests",
                          "actions/download-artifact"):
            self.assertNotIn(forbidden, self.ROUTER)
        # Text from an event is only ever compared inside a job's condition, never handed to a step.
        _, jobs = self.jobs()
        steps = "".join(part.split("    steps:\n", 1)[1] for part in jobs.values())
        for text in ("comment.body", "label.name", "comment.user"):
            self.assertIn(text, self.ROUTER)
            self.assertNotIn(text, steps)
        self.assertEqual(self.ROUTER.count("persist-credentials: false"), 4)
        self.assertIn("permissions: {}", self.ROUTER)
        self.assertNotIn("contents: write", self.ROUTER)
        self.assertEqual(self.ROUTER.count("issues: write"), 4)
        self.assertEqual(self.ROUTER.count("pull-requests: write"), 2)
        for name in ("REVIEWER_ROUTER_AWAY", "REVIEWER_ROUTER_SALT", ra.ARCH_SCOPES_ENV, rk.KEY_ENV):
            self.assertEqual(self.ROUTER.count(f"{name}: ${{{{ secrets.{name} }}}}"), 2, name)

    def test_manual_review_requests_only_run_the_comment_update(self):
        _, jobs = self.jobs()
        for event in ('"review_requested"', '"review_request_removed"'):
            self.assertNotIn(event, jobs["route"] + jobs["target"])
            self.assertIn(event, jobs["refresh_review_requests"])
        refresh = jobs["refresh_review_requests"]
        self.assertIn("github.event.sender.type == 'User'", refresh)
        self.assertIn("ref: ${{ github.event.repository.default_branch }}", refresh)
        self.assertIn("PR_NUMBER: ${{ github.event.pull_request.number }}", refresh)
        self.assertIn("--refresh-review-requests", refresh)
        self.assertIn("pull-requests: read", refresh)
        self.assertNotIn("pull-requests: write", refresh)
        self.assertNotIn("secrets.", refresh)

    def test_review_event_matches_open_pull_requests_by_branch_and_sha(self):
        # GitHub reports the base repository as the review run's repository on fork PRs.
        _, jobs = self.jobs()
        self.assertNotIn("workflow_run.head_repository", self.ROUTER)
        for field in ("head_branch", "head_sha"):
            self.assertIn(f"workflow_run.{field}", jobs["target"])
            self.assertNotIn(f"workflow_run.{field}", jobs["route"] + jobs["refresh"])
        self.assertIn("states: OPEN, headRefName: $branch", jobs["target"])
        self.assertIn("select(.headRefOid == $sha) | .number", jobs["target"])

    def test_scheduled_review_verdicts_only_run_the_comment_update(self):
        top, jobs = self.jobs()
        self.assertIn("schedule:", top)
        finder, refresh = jobs["find_review_verdicts"], jobs["refresh_review_verdicts"]
        self.assertIn("github.event_name == 'schedule'", finder)
        self.assertIn("pull-requests: read", finder)
        for forbidden in ("write", "secrets.", "actions/checkout"):
            self.assertNotIn(forbidden, finder)
        self.assertIn("state=open", finder)
        self.assertIn('.draft == false and all(.labels[]; .name != "backlog")', finder)
        self.assertIn(".number % 24 == $hour", finder)
        self.assertIn("needs: find_review_verdicts", refresh)
        self.assertIn("ref: ${{ github.event.repository.default_branch }}", refresh)
        self.assertIn("--refresh-review-verdicts", refresh)
        self.assertIn("pull-requests: read", refresh)
        self.assertNotIn("pull-requests: write", refresh)
        self.assertNotIn("secrets.", refresh)

    def test_every_run_that_can_write_to_one_item_waits_in_the_same_queue(self):
        _, jobs = self.jobs()
        for name in ("route", "refresh", "refresh_review_requests", "refresh_review_verdicts"):
            job = jobs[name]
            self.assertIn("issues: write", job)
            self.assertEqual(job.count("      group: reviewer-router-item-${{ "), 1, name)
            self.assertIn("      cancel-in-progress: false\n      queue: max\n", job)
        self.assertEqual(self.ROUTER.count("group: "), 4)
        # Every writer uses the same group for the same pull request or issue number.
        self.assertIn("group: reviewer-router-item-${{ github.event.pull_request.number || github.event.issue.number "
                      "|| inputs.pr || inputs.issue }}", jobs["route"])
        self.assertIn("group: reviewer-router-item-${{ matrix.number }}", jobs["refresh"])
        self.assertIn("group: reviewer-router-item-${{ github.event.pull_request.number }}", jobs["refresh_review_requests"])
        self.assertIn("group: reviewer-router-item-${{ matrix.number }}", jobs["refresh_review_verdicts"])
        # The job that finds the item can read pull requests and nothing else: no write
        # permission, no secret, no checkout. Only plain numbers leave it.
        target = jobs["target"]
        self.assertIn("    permissions:\n      pull-requests: read\n    outputs:", target)
        for forbidden in ("write", "secrets.", "checkout", "concurrency", "scripts/"):
            self.assertNotIn(forbidden, target)
        self.assertIn('if [[ "$n" =~ ^[1-9][0-9]{0,6}$ ]]; then numbers+=("$n"); fi', target)
        self.assertIn("NUMBER: ${{ matrix.number }}", jobs["refresh"])
        self.assertIn('[[ ! "$NUMBER" =~ ^[1-9][0-9]{0,6}$ ]]', jobs["refresh"])

    def test_review_event_workflow_has_no_token_permissions_and_runs_nothing_from_the_pull_request(self):
        self.assertIn("name: Reviewer router review event\n", self.REVIEW)
        self.assertIn("pull_request_review:\n    types: [submitted, dismissed]", self.REVIEW)
        self.assertIn("permissions: {}", self.REVIEW)
        for forbidden in ("checkout", "secrets.", "github.event.review", "pull_request_target", "GH_TOKEN"):
            self.assertNotIn(forbidden, self.REVIEW)

    def test_ci_runs_every_router_suite(self):
        ci = (ROOT / ".github/workflows/lean_action_ci.yaml").read_text(encoding="utf-8")
        for path in sorted((ROOT / "scripts/tests").glob("test_reviewer_*.py")):
            self.assertIn(f"scripts/tests/{path.name}", ci)


if __name__ == "__main__":
    unittest.main()
