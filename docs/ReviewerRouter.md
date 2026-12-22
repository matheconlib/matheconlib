# Reviewer router pilot

Status: **pilot, read-only, not deployed.** Its tests run in CI, but the tool
itself has no workflow, token, or schedule. Its output is advisory. It does not request or
assign reviewers and does not evaluate any approval policy. #570 and #178
recommend two human reviews with complementary expertise, with exceptions.
The tool prints that context but neither applies nor enforces it, and it is
not an approval gate.

`scripts/reviewer_router.py` is a Python standard-library CLI. For one PR it
reports:

1. **Lanes** engaged by the change, each backed by changed-file and
   declaration evidence:
   - `econ-math-semantics`: added, changed, or removed `theorem`/`lemma`
     statements; definitional core (`def`, `structure`, `class`, `inductive`,
     `abbrev`); docstrings in `MathEconLib/`; binder-like lines inside a
     theorem's hunk (labelled heuristic); witnesses in `MathEconLibExamples/`.
   - `lean-api-design`: public definitions, `instance`s, `import` direction
     (including `public`/`meta import`), `@[simp]`/`attribute`/`export`/
     `@[deprecated]`/`@[expose]`/`public section`, removed or renamed names,
     module renames, pins in `MathEconLibTest/` and `ApiStability.lean`, and
     `lakefile`/`lean-toolchain`.
   - Proof-body-only edits carry no lane, because CI checks proofs
     (REVIEWING.md step 6). Docs, website, and scripts carry no lane either.
2. **Ignored generated churn**: `lake-manifest.json`, and the root umbrella
   files (`MathEconLib.lean`, `MathEconLibTest.lean`, `MathEconLibExamples.lean`)
   when only their import lines change.
3. **Human review state.** Each reviewer's latest decisive review is
   classified as current-head (approval or change request on the head commit),
   stale (on an older commit; never counted), commit-unknown, or dismissed.
   Comment-only reviews are listed but do not count. Requested users and teams
   are listed separately as pending.
4. **Re-review suggestions**, separate from new-reviewer suggestions: roster
   reviewers whose latest approval or change request is on an older head.
   Each reviewer appears once. Reviewers already re-requested (pending) are
   listed as such and not repeated; reviewers with a current-head decision and
   off-roster accounts are never suggested.
5. **At most one new candidate per lane**, drawn only from roster members
   listed for that lane. Public commit history on the lane's changed paths
   (before the PR was created; parent-directory fallback marked with a
   trailing `/`) only **ranks** them; history never makes anyone eligible.
   The author, automation, anyone who reviewed, pending requestees, re-review
   suggestions, and the other lane's candidate are excluded. The tool
   **abstains** when no roster member remains, when history does not rank
   them (they are listed as unranked), when the top members tie (listed as
   tied), or when history could not be read.

## The roster (required; fail closed)

The router needs `--roster FILE`, a caller-provided list of eligible human
reviewers and their lanes. **Maintainers must author and authorize the real
roster.** None is committed. `CODEOWNERS`, commit history, and past reviews
are not a roster. Without a roster, or with an empty, malformed, or
all-automation one, the CLI exits `4` before any API call and prints nothing
to stdout. A malformed entry rejects the whole file.

```json
{
  "reviewers": [
    {"login": "some-login", "lanes": ["econ-math-semantics"]},
    {"login": "other-login", "lanes": ["lean-api-design"]},
    {"login": "third-login", "lanes": ["econ-math-semantics", "lean-api-design"]}
  ]
}
```

`docs/reviewer-roster.sample.json` is a **synthetic** sample with placeholder
accounts. It is marked `"synthetic": true`, and the router refuses it unless
`--allow-synthetic-roster` is passed (demonstrations and tests only).

Automation is excluded even if listed: any account with API `type: Bot`, any
login ending in `[bot]`, any login containing `claude`, and a fixed list of
known automation accounts (`github-actions`, `dependabot`, `copilot`,
`copilot-pull-request-reviewer`, `renovate`, `codecov`, ...). All comparisons
are case-insensitive.

**Lane coverage needs explicit scope.** A current-head review covers a lane
only when the reviewer's roster entry lists that lane alone. A reviewer listed
for both lanes is reported as "reviewed on head; scope not explicit" for both,
not as covering both. An off-roster reviewer's head review is reported but
not attributed to a lane. Touching shared source paths is never lane
coverage.

## Partial data

A failed or capped page of PR files or reviews, a missing head SHA, a review
without a commit, a missing `requested_reviewers` field, or a failed history
read is reported under **Data gaps** and changes the wording: lanes become
"unknown" rather than "no current-head review", re-review suggestions carry
caveats, and a docs-only abstention says absence is not confirmed. Only a
failure to read the PR object itself blocks the report (exit `3`).

Recent public activity is not availability or proof of expertise. A candidate
is a pointer to evidence for a maintainer to weigh. It is not a
recommendation to request anyone.

## Usage

```sh
python3 scripts/reviewer_router.py 386 --roster ROSTER.json            # Markdown report
python3 scripts/reviewer_router.py 386 --roster ROSTER.json --format json
python3 scripts/reviewer_router.py 386 --roster ROSTER.json --record out.json
python3 scripts/reviewer_router.py 386 --roster ROSTER.json --replay out.json
python3 scripts/tests/test_reviewer_router.py                          # offline tests
```

Exit codes: `0` for a report (abstentions included), `2` for a usage error,
`3` when the PR itself could not be read (access blocker), `4` when no usable
roster was given.

## Safety properties

- Every request is `gh api --method GET` against an allowlist of PR, PR
  files, PR reviews, and commits endpoints. Any other path is refused before
  `gh` runs. The tool has no write path.
- PR titles and bodies are never read. File names, patches, and declaration
  names are untrusted data: they are made printable, stripped of backticks,
  and truncated. Patch text is only matched with regular expressions.
- It never checks out, builds, or runs PR code, and it uses no LLM.

## Limitations

- Classification works on lines in the diff. A hypothesis changed on a
  continuation line is caught only by the binder heuristic, and only when the
  hunk header names the declaration. Multi-line docstrings are detected by
  their opening `/--` only.
- GitHub omits patches for large or binary files. Such files are listed as
  unclassified.
- History is capped at 6 paths per lane and 30 commits per path. Commits
  whose email is not linked to an account are counted as unattributed and
  dropped. Path history does not follow renames, which is why the directory
  fallback exists.
- Lane membership comes only from the roster. The tool cannot see what a
  reviewer actually examined, so a review by a reviewer listed for both lanes
  is never counted as covering either lane specifically.
- Automation detection is by API type, `[bot]` suffix, a `claude` substring,
  and a fixed list. An unlisted automation account with type `User` on a
  roster would be treated as human; keep the roster human-only.
- A merged PR is judged against its current review state and its final head
  commit.

## Owner approvals needed before any deployment

1. Agreement from maintainers that advisory routing output is wanted at all,
   and where it may appear (local CLI only, a PR comment, or a check summary).
2. For any automation: a workflow change, which needs CI and branch-protection
   owner review, and a token with the narrowest read scope. Any posting
   permission needs separate approval.
3. A maintainer-authored roster of eligible humans and lanes, with consent
   from the people listed; the synthetic sample is not one.
4. A decision kept separate from this tool on the #570 approval policy. The
   router must not count toward or gate merges unless maintainers decide
   otherwise.

## Next stage: routing policy core (offline pilot)

Further scripts implement the routing rules in
[`ReviewerRouting.md`](ReviewerRouting.md) (merged in
[#569](https://github.com/matheconlib/matheconlib/pull/569)), so they can be
tested and replayed before any request is sent. Two of those rules are applied
in their most cautious form: reviewers' topic limits, and asking the core docs
group only for policy changes. Where the router reads the guidance in one
particular way, or does less than it says, the choice is listed under
[Differences from the routing guidance](#differences-from-the-routing-guidance).
The scripts sit beside
`scripts/reviewer_router.py`, which is unchanged apart from two small fixes:
how it splits a patch into lines, and reporting a `gh` call that times out or
cannot start as a failed read.

| Script | What it does |
| --- | --- |
| `scripts/reviewer_policy.py` | The rules as pure functions: strict roster parsing, subject resolution from paths or from a checked classifier answer, existing reviewers and removed requests, subject reviewer, core docs group, second reader, architecture reviewer, carryover from a design issue, least-recently-requested order with recorded tie-breaks. No network code. |
| `scripts/reviewer_collect.py` | Builds the item snapshot the policy reads, with GET-only allowlisted `gh api` calls. A snapshot holds paths, counts, logins, labels, SHAs, review states, request and assignment events, and declaration names. It holds no patch text and no title or body text. |
| `scripts/reviewer_classify.py` | The optional LLM classifier: builds the request, sends one POST to the model API, and bounds the answer. Switched off in the committed configuration. |
| `scripts/reviewer_replay.py` | Runs the collector and the policy over recent items and prints aggregate counts. Per-item reports go to a local directory. |

The policy, collector, and replay scripts are read-only: none of them requests
a reviewer or posts a comment. The write path is the separate entry point
described under [Live routing](#live-routing). Nothing here counts approvals.

- **Only the roster on `main` is approved.** That is
  [`ReviewerExpertise.md`](ReviewerExpertise.md), which the workflow reads
  through the API. A roster passed as a local file is a fixture: the CLI needs
  `--fixture`, every report carries a banner, and a fixture with real logins
  yields pools only, never a named person.
- **Missing data narrows the output.** Without availability, a request
  ledger, or a readable timeline, a slot shows its eligible pool instead of a
  name. An empty or unlisted subject area goes to a maintainer.
- **Paths decide the subject unless the classifier is switched on.** With the
  classifier off, a PR that touches several areas is reported as unclear and
  goes to a maintainer, who can set the subject.
- **Architecture is requested only for a clear trigger in an approved scope.**
  Everything else about architecture is reported with its evidence and left
  to a maintainer.
- **A topic limit decides eligibility only where it is clear.** The roster can
  put a paragraph under a username saying which topics that person reviews.
  If that paragraph links the paths it covers, a change clearly inside them
  makes the person a candidate for any role, and one clearly outside leaves
  them out. The same check applies to a fresh request, a recorded request
  made again, a carryover and a reopen. Anything else, including every limit
  written in words only, is a judgement the rules do not make: the item is
  flagged so a maintainer can ask them. Someone already on the item keeps
  their role.
- **The core docs group waits for a maintainer.** A change to a core process
  document asks the whole group only when it alters policy, key guidance, how
  people work, or what a template asks for. The rules cannot tell, so the
  group is not asked until a maintainer confirms (`--core-docs-group`). Until
  then the change gets the usual subject review, by one reviewer.

```sh
python3 scripts/reviewer_collect.py pr 451 > snapshot.json
python3 scripts/reviewer_policy.py --snapshot snapshot.json --roster ROSTER.md --fixture
python3 scripts/tests/test_reviewer_policy.py     # offline
python3 scripts/tests/test_reviewer_collect.py    # offline
```

`scripts/tests/fixtures/reviewer-routing/roster.synthetic.md` copies the area
structure of the #569 draft with placeholder logins. It is not a roster.

## Live routing

`.github/workflows/reviewer_router.yaml` runs `scripts/reviewer_assign.py` in
two jobs, `route` and `refresh`. A third job, `target`, only finds which item
a refresh is for.

**`route`** routes an item for the first time, or does what a maintainer asks
in a manual run:

- a pull request is opened or marked ready for review (drafts are skipped);
- a design issue has both the `design` and the `ready for review` label after
  one of them is added;
- a maintainer runs the workflow by hand for one pull request or one design
  issue.

**`refresh`** brings the record of an item that was already routed up to date.
It never reopens a role, and adds nobody to a role that a finished pass left
open. It never routes a design issue for the first time. A pull request with no
routing comment yet is routed by its next refresh, by the same checks as an
opening (open, not a draft, not in the backlog). That covers a pull request
opened before the router went live or during a dry run (a dry run writes no
comment), one that is reopened, and one taken out of the backlog. When the
comments cannot all be read, the refresh does nothing, so that it never posts
a second comment. A refresh runs when:

- a pull request is reopened, new commits are pushed to it, its title,
  description, or base branch is edited, or the `backlog` label is removed
  from it;
- a review is submitted or dismissed (through
  `.github/workflows/reviewer_router_review.yaml`, see
  [Refresh](#refresh));
- a design issue is edited or reopened, someone is unassigned from it, or the
  router's `Reviewers` comment on it is edited (a box is ticked).

The script decides with `reviewer_policy.route`. What it does next is set by
`mode` in `.github/reviewer-router.json`.

### Rollout

**Production uses path-based routing.** The committed mode is `live` and the
classifier is off. GitHub Actions can request PR reviewers, assign design
reviewers, and maintain one routing comment per item. A maintainer's manual
run still defaults to dry-run. That mode records the proposed actions in the
job summary with names withheld, without changing the item.

The rollout began in dry-run. Before enabling writes, we verified automatic
routing and review refresh on a private fork PR, plus review requests, comment
updates, and issue assignment and removal in a private test repository.

| Optional feature | What switches it on |
| --- | --- |
| Architecture requests | The repository secret `REVIEWER_ROUTER_ARCH_SCOPES`. Without it every architecture trigger goes to a maintainer. |
| The classifier | `"enabled": true` under `classifier` in the configuration, and the repository secret `REVIEWER_ROUTER_CLASSIFIER_KEY`. |

With no `docs/ReviewerExpertise.md` on `main`, no
`.github/reviewer-router.json`, or `"mode": "off"`, a run prints one line and
exits.

### What happens on a pull request

1. Every trigger runs the workflow file and the scripts from the default
   branch. The workflow never checks out, builds, or runs the pull request's
   code. Pull request events reach it through `pull_request_target`, which
   GitHub blocks by default in public repositories since December 2, 2026.
   The router needs a repository Actions policy (Settings, Actions, Policies)
   that allows `pull_request_target` for
   `.github/workflows/reviewer_router.yaml`. Without it every pull request
   event ends in a startup failure, before any job runs, as on #780 and #814
   before the policy was added.
2. The script reads the configuration, the roster, and `CODEOWNERS` from the
   default branch at one recorded commit, through the API.
3. `reviewer_collect` reads the pull request: changed paths, reviews, and who
   was requested or removed.
4. The request history of the most recently updated pull requests and design
   issues gives the "least recently requested" order, one rotation for both.
   They are the ones updated most recently, not the ones opened most
   recently, so a request made today on an older item counts. A design
   issue's requests are read from the router's record on it.
5. If a maintainer confirmed that the pull request implements a design issue,
   that issue's subject reviewer is carried over (see
   [Carryover](#carryover-from-a-design-issue)). If the
   classifier is on, it is asked for the subject (see
   [The classifier](#the-classifier)).
6. The rules name people, or hand a slot to a maintainer with the reason.
   Just before writing anything, the comment included, the script reads the
   pull request and its own comment again, even when it has nobody to
   request. If anything differs from what the decision used (head, base,
   state, pending requests, request and removal events, reviews, files, or
   the comment that holds the record), it discards the decision and tries
   once more; a second difference means nobody is requested. The comment is
   read again even when the comment list could not be read in full; if it is
   then not found, its state is unknown, which counts as a difference.
7. In `dry-run` mode the script stops here and prints its report. In `live`
   mode it sends one review request per named person and posts or updates one
   comment listing who was asked in which role, where each review stands, and
   what needs a maintainer. Anyone else on the pull request who holds no role
   (asked by hand or through `CODEOWNERS`, or a reviewer who was not asked) is
   listed under "Also on this pull request, outside these roles", with their
   open request or verdict. The comment names people in code formatting,
   without `@`. It lists no pools and no availability, and it contains no text
   from the pull request. A live pass always leaves this comment, also when it
   requests nobody: the comment is the record that the pull request was routed.

A PR that reopens refreshes its existing routing record and keeps its review
rounds; one that was never routed is routed then. A PR with the `backlog` label
is skipped on every pass, and routed when the label comes off.

A stacked pull request is routed against its own base branch: its changed
files are the diff against that base, and the record keeps the base branch
and SHA. The roster and the configuration always come from `main`.

### Design issues

A design issue is routed when it is open, has the `design` and
`ready for review` labels, does not have `backlog`, and the `ready for review`
label was applied by a person with triage access or above. The router checks
that once, through the API, and keeps the answer in the record. A label
applied by an app or a workflow does not count.

The subject comes from the library paths the issue's text names
(`MathEconLib/...`), or from the classifier when it is on. A Lean file or a
directory written without `MathEconLib/`, such as
`GameTheory/Strategic/Mixed.lean`, counts when its first directory is one the
roster lists for an area. With the
classifier off, an issue whose text names no path, or paths in several areas,
goes to a maintainer, who can set the subject (see
[Setting the subject](#setting-the-subject)). The roles and the
selection rules are the same as for a pull request. The issue's author and
its implementers (assignees the router did not assign) are never asked.

GitHub has no review requests or reviews on an issue, so the router keeps
them in one comment headed **Reviewers**:

```markdown
**Reviewers**

- [ ] @reviewer-a, subject review (Mechanism design): awaiting review
- [x] @reviewer-b, second reader: review finished
- Architecture: a maintainer decides whether to ask for a review. Trigger: ...
```

- **The comment is the request.** A reviewer is asked by being mentioned in
  it, once. The same write saves the routing record, so the plan is on record
  before anything else happens. Then the router adds each reviewer as an
  assignee, where GitHub allows it. If GitHub does not allow it (the person
  cannot be assigned in this repository), the line says so and the mention
  stands as the request. An assignment that fails for another reason is made
  by the next pass.
- **A ticked box is a finished review.** The reviewer ticks their box, or a
  maintainer ticks it for them. Editing the comment needs write access, so a
  reviewer without it asks a maintainer. Ticking starts a refresh, which
  records the review as finished for the revision of the title and
  description it was ticked at, and removes the reviewer's assignment if the
  router made it and they have no other role outstanding. A box cleared again
  makes the review outstanding again.
- **A comment is partial feedback.** A reviewer who has commented on the
  issue since being asked is shown as "awaiting review (commented so far)".
  This is picked up at the next pass; a new comment does not start one.
- **A deliberate removal is honoured.** If a person unassigns a reviewer the
  router assigned, or deletes the reviewer's line from the comment, the role
  is open again and that reviewer is not asked again. Nobody replaces them
  until a maintainer reopens the role. The record keeps when they were asked
  (and when they finished, if they had), so the request still counts in the
  rotation.
- **A maintainer can add a reviewer by hand** by adding a line
  `- [ ] @login` to the comment. The router keeps the line, counts that person
  as already on the issue, gives them an open role if the roster allows it,
  and never assigns or unassigns them.
- **Assignments of implementers are never touched.** The router removes only
  assignments it made. Other workflows also act as `github-actions[bot]`, so
  an assignment by that account counts as the router's only for a reviewer
  its record asked.
- **Reopening a role** (`reopen` in a manual run) unticks the reviewer's box
  and marks the line "another look requested". They are assigned again.
  Whether GitHub notifies someone already mentioned in a comment when the
  comment is edited has not been tried; the new assignment does notify them.
- When the issue is revised, a finished review is shown as "review finished
  (on an earlier revision)". The record keeps the revision that was assessed.

If the comment cannot be saved, nobody is asked and nobody is assigned. If a
pass stops after saving the comment, the next pass reads the record, checks
the assignees on GitHub, and makes only the assignments that are missing.

### The routing record and review rounds

The comment ends with a hidden line holding the routing record. There is one
record per pull request or design issue, with the same fields and the same
rules for both kinds:

- the item: for a pull request its number, base branch and SHA, and head SHA;
  for a design issue its number and the revision (a digest of the title and
  description) that was assessed;
- the roster commit and the version of the rules;
- the subject, the material areas, where the subject came from (paths, the
  classifier, or a maintainer), the paths or declarations cited for it, the
  secondary areas, and the classifier's one-line rationale;
- the architecture triggers found, and whether each is a clear one;
- who holds the subject, second-reader, and architecture roles, who was asked
  from the core docs group, and the head at which that group was confirmed;
- where each role stands, and which roles went to a maintainer and why;
- which requests failed, when a role was last reopened and at which head or
  revision, any reopen still to be carried out, and the note a maintainer
  gave with a reopen about what to look at again;
- for a carryover, the design issue, whether it applied, and the maintainer
  who confirmed it;
- on a design issue, who was asked and when, lines added by hand, finished
  reviews, deliberate removals, and which assignments the router made.

It holds no diff text and no text from the title or description. Only a
comment by `github-actions[bot]` is read back, each field is checked, and
whether a recorded person may still hold a role is decided by the rules again
on every pass.

- **The recorded reviewer keeps the role.** A later pass takes the role
  holders from the record, so two reviewers do not swap roles when the
  subject changes. Someone asked by hand or through `CODEOWNERS` takes a role
  that is still open, once the subject is known. While the subject of a pull
  request is unclear, such a request fills no role, since it may be for a
  second read or for one part of the change. If the second reader who keeps
  the role is also listed for the subject's area, the comment says that it is
  not an independent read, so that a maintainer can ask someone from outside
  it.
- **Comment leaves the role awaiting; Approve and Request changes complete
  it.** The comment shows "awaiting" for a reviewer with no review or only
  **Comment** reviews, also after GitHub has cleared the request, and
  "approved" or "requested changes" once there is a verdict. A verdict on an
  earlier commit still counts for the round and is marked as such. A request
  made to a reviewer after their verdict, by the router or by hand, starts a
  new round for them: the role is awaiting again until a new verdict, also
  when they answer with **Comment** and GitHub clears the request. A request
  that was withdrawn starts nothing. If a reviewer's latest verdict was
  dismissed, the role is awaiting again; an older verdict is not put back in
  its place. If the pull request's reviews or timeline could not be read in
  full, no verdict is shown or recorded: a page that was not read could hold a
  dismissal, a change request or a new request. The reviewer keeps the role
  as awaiting, and that pass is incomplete, so the next run reads again. On a
  design issue the ticked box is the verdict.
- **A deliberate removal is honoured.** If the request to a recorded reviewer
  was removed, the role is open again and that person is not asked again.
  Nobody replaces them until a maintainer reopens the role.
- **A failed request is made again.** A request that timed out or was refused
  leaves the pass marked incomplete. The next run asks the same person again
  and leaves the requests that went through alone. It does not pick someone
  else; to replace a person who cannot be requested, mark them away. A run for
  one role or for the core docs group leaves the missing request of another
  role alone and says so; an ordinary run makes it.
- **The plan is saved before acting.** On a pull request, a pass that is
  about to request someone first writes the record, with the roles it
  intends, to the comment, then sends the requests, then completes the
  comment. If the record cannot be saved, nobody is requested. If the pass
  stops half way, or the closing comment cannot be written, the next run
  reads the saved roles, checks which requests are on the pull request, and
  makes the ones that are missing. If the first post of the comment fails or
  times out, the pass does not post a second one: it completes the first if
  it can find it, and otherwise leaves the next run to find what is there. On
  a design issue the comment that asks is the saved plan, and the assignments
  follow it.
- **The comment gives no reason that comes from the away list.** When a
  recorded reviewer is replaced because they are marked away, the comment
  says only that they no longer hold the role.

Review requests go through GitHub's review-request endpoint and assignments
through its issue-assignee endpoint. The two write clients are separate: the
one for pull requests cannot assign, and the one for issues cannot request a
review.

### Refresh

Adding or removing a GitHub review request by hand updates the extra reviewers
in a previously routed pull request's comment. The workflow reads the latest
request list after entering the pull request's usual concurrency group.
This pass keeps the recorded subject, roles, and review rounds and writes
only the extra-reviewers line when it changes. A regular refresh handles
status changes for reviewers in named roles. Requests sent by the router
itself bypass this pass. In dry-run mode the job summary reports whether
the comment would change.

A refresh can route an eligible pull request for the first time after reading
all its comments and finding no router comment. A design issue gets its first
routing from a label event or a maintainer's manual run.

For an item with a routing record, a refresh uses the existing review rounds
and the maintainer options saved in the record.

- Reassesses and records the subject, its evidence, and the architecture
  triggers for the new head, base, title, or description.
- Records verdicts as reviews arrive.
- Keeps recorded reviewers, honours removals, and leaves open any role that
  a finished pass left open.
- Finishes work saved by an earlier pass, such as a missing review request or
  assignment, or a pending reopen.

A changed subject does not replace a reviewer who was already asked. If the
new subject needs someone else, a maintainer removes the request and reopens
the role.

A review event cannot start a job that has secrets directly: for a pull
request from a fork, `pull_request_review` runs with a read-only token.
`reviewer_router_review.yaml` therefore does nothing but run and finish, with
no permissions and no secrets, and its completion starts the router
workflow from the default branch. The `target` job, which can read pull
requests and has no secrets and no write permission, finds open pull requests
whose head branch and commit match the review run. GitHub can report the base
repository as the run's head repository for a fork. The `refresh` job receives
only the matching pull request numbers.

An hourly default-branch job also checks reviewer standings on recently
updated, ready PRs outside the backlog. It rotates through older eligible PRs
over a day to catch changes that did not update the PR timestamp. The job
uses the recorded roles and rounds, the same verdict rules, and the same
per-PR queue. In live mode its only write is an edit to an existing
completed routing comment for the same head, when a standing or recorded
verdict changes. The review-event workflow remains in use during rollout.

Runs for one item go one at a time. The `route` and `refresh` jobs are in one
concurrency group per item, `reviewer-router-item-<number>`, with
`queue: max`: a run waits for the runs queued before it, and a waiting run is
not cancelled when another arrives (up to 100 can wait). Without `queue: max`
GitHub keeps only the newest waiting run, which could drop a first routing or
a maintainer's manual run.

A person can still change the item while a pass runs: tick a box, edit the
description, remove a request. So each pass also reads the item and the
router's comment again just before it writes, and starts over if either
changed. If they changed again on the second try, the pass is given up: it
requests nobody and does not rewrite a comment that is already there, since
that comment may hold a tick or a record the pass has not read. If the pass
was asked to reopen a role, it adds only that to the record of the comment as
it stands, with a line saying the reopen is still to be carried out. Where
there is no comment yet, it posts one marked incomplete. The job summary says
to run the router again. On a design issue, the update that follows the
assignment changes reads the comment once more first, and is made only if the
comment reads back as what the pass wrote. If it changed, a tick or an edit
made meanwhile stands, and the refresh that edit queues brings the comment up
to date. If it cannot be read back, it is left as it is, and the next run
finds the router's assignments from the requests on record.

A refresh that finds a record marked as "requests are being sent" less than
15 minutes old does nothing; after that it treats the run that saved it as
stopped and completes it.

If nothing changed, the comment is not edited. The pass that makes a request
words it as later passes do ("awaiting"), so the first refresh after a
routing does not rewrite the comment either.

### The classifier

Off in the committed configuration. When it is on, each pass on a routable
item sends one request to the Anthropic Messages API with:

- the roster's area ids, titles, and paths (no people);
- the item's title and description;
- for a pull request, the changed paths with their declarations and the diff;
  for a design issue, the library paths its text names.

Everything the contributor wrote counts toward one limit, `max_input_chars`
(60,000 characters by default, roughly 20,000 tokens at most): the title, the
description, the listing of paths and declarations, and the diff. What does
not fit is left out, the request says so, and the record says the input was
cut. The roster's list of areas is sent on top of that. The model returns
a primary area (or `unclear`, or `none-listed`), one or two cited paths or
declarations per area, secondary areas with a reason each, architecture
concerns, and a one-sentence rationale.

The answer is advice that the rules check:

- the primary area must be on the roster. For a pull request it must also be
  an area of the changed paths, with at least one cited path that is one of
  them. A design issue has no changed paths and its evidence may be a
  proposal: a cited path counts when the issue's text names it, or when the
  roster lists it for that area (the comment then says the classifier
  proposes it as the place the work belongs). Otherwise the subject goes to a
  maintainer, with the reason;
- it cannot name a person: reviewers come from the roster by the usual rules;
- an architecture concern it raises is shown to a maintainer and never
  requests anyone;
- its rationale is shown in code formatting, cut to plain characters, with
  links removed, and dropped if it repeats 24 or more characters of a changed
  line.

The title, description, and diff are untrusted text. They are sent as data
inside a marked block that they cannot close, the model is told to ignore
instructions in them, it has no tools, and its answer must fit a fixed JSON
schema. On a pull request a steered answer can at most choose among the areas
the changed paths already belong to. On a design issue the text is all there
is to classify, so the check there is the person who gave the issue the
`ready for review` label.

An answer is used again on later passes while the head, base, title,
description, and diff it was given are unchanged, so an unchanged item costs
one call in total. If the model gives no answer (an error, a timeout, a
refusal, a cut-off answer), or there is no key, the pass says so and reads the
subject from the paths. The key is the repository secret
`REVIEWER_ROUTER_CLASSIFIER_KEY`; it is used only for that one HTTPS request
and is never printed.

Switching the classifier on sends the title, description, and diff of each
routed item to a service outside GitHub. For a public repository that text is
public already. It is still a maintainers' decision, as is the cost.

The request is plain HTTPS from the Python standard library, not the
Anthropic SDK, because the job that holds the write token installs no
packages. It asks for low effort and a structured answer, and it opts in to
the API's fallback model for requests the main model declines.

### Architecture requests

The collector reports architecture triggers with their evidence. A trigger is
**clear** when it is one of: a new import across top-level layers, a removed
or renamed public declaration in a design-first path, a renamed module, a
removed module, or a new top-level layer. Everything else is not clear: a
changed signature line found by the hunk heuristic (it can also be a line of a
proof), a change to a stability pin, a concern raised by the classifier, and a
design-first path named by a design issue. A declaration's header line that
changes only after its `:=` (a one-line proof) is not a signature change.

When a pull request has a clear trigger, the router requests one reviewer
from the roster's Architecture list whose approved scope covers the trigger's
path: the least recently requested, by the usual rules. The comment names the
trigger. Someone already on the pull request whose scope covers it holds the
role instead, and nobody new is asked.

Coverage is decided per trigger. With several triggers, someone whose scope
covers all of them comes first. If nobody's does, the reviewer asked covers
some, the comment cites only those, and each trigger outside their scope is
listed for a maintainer, who decides whether to ask someone else.

Scopes are checked on every pass. A recorded architecture request that never
went out is made again, and a reopen asks the reviewer for another look, only
while their approved scope still covers a trigger. Once the scope is narrowed
or removed, the comment says the reviewer no longer holds the role (scopes are
private, so it gives no reason), or that a maintainer can ask them for another
look.

Approved scopes are private maintainer notes, so they are not in the roster.
They come from the repository secret `REVIEWER_ROUTER_ARCH_SCOPES`, a JSON
object from login to a list of paths:

```json
{"some-login": ["MathEconLib/Auction/", "MathEconLib/Mechanism/Vcg.lean"]}
```

A path ending in `/` covers everything under it; any other path covers that
file only. An entry counts only for a login on the Architecture list. The
scopes are never printed.

Everything else goes to a maintainer, with the trigger and its evidence in the
comment: no secret, a secret that cannot be read, no scope that covers the
path, or a trigger that is not clear. To ask an Architecture-list reviewer
about triggers that are not clear, a maintainer runs the workflow with
`reopen` set to `architecture`; that confirms the triggers reported, and the
reviewer is chosen by the same rules.

### Carryover from a design issue

When a pull request implements a design issue, the reviewer who did the
subject review of the design is asked for the subject review of the pull
request, if they are still eligible for it. Marking a design issue ready for
review and confirming that a pull request implements it are separate
decisions, so the carryover needs the second one: a maintainer runs the
workflow by hand with `carryover_from` set to the issue. The router must have
routed that issue, and its record must name the subject and the subject
reviewer who was asked. The record keeps the link and who confirmed it (the
person who started the run, who needs write access to start it), and later
passes use it.

Until then a link is only a candidate. When the description names a routed
design issue with a closing keyword (`Closes #123`) and the pull request's
author is the issue's author or one of its implementers, the comment says
"Carryover candidate: design issue #123" and how a maintainer confirms it.
When the author is neither, the comment says so; a maintainer can still
confirm the link. Without a confirmation the subject review is filled by the
usual rules.

Carryover fills an open subject role. It does not replace a reviewer the
record names for the subject review, whether their request is on the pull
request or still to be made again, also when the design's reviewer is already
on the pull request: for that, a maintainer removes the request and runs the
workflow with `reopen` set to `subject` and `carryover_from` set. Nor does it
move a recorded second reader into the subject role. The design's reviewer is
not carried over when they are away, the author, no longer listed for the
area, or when the pull request's subject is a different area; the comment
gives the reason unless it comes from the away list.

### Setting the subject

When the subject is unclear or wrong, a maintainer runs the workflow by hand
with `subject` set to an area id from the roster. That subject is used, the
subject and second-reader roles are filled if nobody holds them, and the
choice is kept in the record for later passes. `subject` set to `auto` hands
the subject back to the rules. A reviewer who was already asked is not
replaced.

The router never infers the subject from a request someone made by hand: it
stays with a maintainer until they set it. Setting it reuses an open request.
Someone already asked who is listed for that area and holds no role takes the
subject review, someone else already asked takes an open second reader role,
and the router asks only for a role still empty. For example, if a maintainer
has asked a Mechanism design reviewer on a pull request that also changes
Auctions, running the workflow with `subject` set to `mechanism-design` makes
that reviewer the subject reviewer without asking them again, and asks only
for a second reader.

### Core process documents

When a pull request changes a document listed under Core Docs and Contributor
Process, the comment says so and asks a maintainer to decide. The full group
is not requested by that pass. If the change alters policy, key guidance,
how people work, or what a template asks for, a maintainer runs the workflow
by hand for that pull request with `core_docs_group` ticked and `dry_run`
unticked; that run requests every eligible member of the group and adds nobody
else. If the pull request had not been routed before, that run leaves the
other roles open and says so, and an ordinary run fills them. An incidental edit, such as a README sentence about the result, needs no
further step: the subject reviewer covers it.

If the core documents are the only subject of the pull request, such as a
README typo, the usual subject-review rule applies: one reviewer from the
group, the least recently requested, and a second reader from outside it.
Once a maintainer confirms the change for the whole group, the group's
requests fill the subject slot, and the reviewer already asked stays.

The confirmation is for the revision the maintainer looked at. The record
keeps the head it was given on, and a later run uses it only on that head, to
make a group request again that did not go through or was held back (when
the request history could not be read, say). After new commits the group's
line asks a maintainer to decide again; the people already asked stay.

### Topic limits

A topic limit is the text under a reviewer's login in the roster. It decides
whether that reviewer can be asked about a change, for any role: the subject
review (a fresh request, a recorded request made again, a carryover from a
design issue, or another look after a reopen), the second reader, the
architecture review and the core docs group. One check decides all of them:

- **Clearly within the limit**: the limit links paths (a directory link
  covers everything under it), and every path of the change in that area is
  among them. The reviewer is a candidate like anyone else.
- **Clearly outside it**: the limit links paths and none of the change's
  paths in that area is among them. The reviewer is left out, and nothing is
  noted.
- **Unclear**: the limit is in words only, as all limits in the roster are
  today, or the change is partly inside it, or it has no path in the area
  (as for most second readers, who come from outside the change's areas).
  A maintainer decides. The comment notes on every pass that a listed
  reviewer with a topic limit was not requested, without the name, and a
  maintainer can ask them. If they are the only eligible reviewers for the
  area, the subject slot goes to a maintainer. A carryover the check does not
  clear is not applied. When a role needs a fresh request and its earlier
  reviewer no longer qualifies, the usual selection rules look for a clearly
  eligible replacement. An unfilled role goes to a maintainer.

So until maintainers add links to a limit, every limit is unclear and the
router names nobody with one, as before. The links in a limit add no paths to
the area. Someone with limits in more than one area is within them only if
every limit that applies to the change covers it. For the core docs group the
area's paths are its documents. An architecture reviewer needs both an approved
scope for the trigger and a topic limit, if they have one, that covers the
change.

### Configuration

`.github/reviewer-router.json`, read from the default branch:

| Key | Meaning |
| --- | --- |
| `mode` | `live` (the committed setting) requests reviewers and keeps the comment. `dry-run` only writes the job summary, with proposed names withheld. `off` does nothing. |
| `accept` | Assumptions the maintainers accept so that people can be named. Without them every slot goes to a maintainer. |
| `ledger_window` | How many of the most recently updated pull requests, and as many design issues, supply the request history (0 to 50). |
| `max_new_requests` | If the rules ask for more requests than this on one item, nobody is requested and a maintainer is told. The pass is left unfinished, so the next run after the limit is corrected routes as usual. |
| `tiebreak_salt`, `tiebreak_salt_id` | Key for the recorded tie-break draw. |
| `classifier` | `enabled` (`false` in the committed setting), `model` (a model id), and `max_input_chars` (2,000 to 400,000). |

Repository secrets, all optional:

| Secret | Meaning |
| --- | --- |
| `REVIEWER_ROUTER_AWAY` | Logins marked away, separated by commas. Never printed. |
| `REVIEWER_ROUTER_SALT` | A tie-break salt authors cannot predict. |
| `REVIEWER_ROUTER_ARCH_SCOPES` | Approved architecture scopes, as JSON (see [Architecture requests](#architecture-requests)). Never printed. |
| `REVIEWER_ROUTER_CLASSIFIER_KEY` | The API key for the classifier. Used only when the classifier is on. |

Inputs of a manual run: `pr` or `issue` (one of them), `dry_run` (on by
default), `reopen` (`subject`, `second_reader`, `architecture`, or `all`),
`reopen_note`, `core_docs_group`, `subject`, and `carryover_from`. No
automatic trigger can set any of them. A run with `carryover_from` records the
person who started it as the maintainer who confirmed the link.

The two assumptions that can be accepted:

- `availability-roster-default`: everyone on the roster is available unless
  marked away in `REVIEWER_ROUTER_AWAY`.
- `ledger-public-only`: request history comes from public pull request
  timelines and the router's records on design issues only. Requests made
  elsewhere are not seen.

No other missing input can be accepted. A timeline or request history that
is unreadable, or cut off at the page cap, always sends the slot to a
maintainer.

A dry run's job summary is public on a public repository, so it says "would
request a reviewer" without the name. People already on the item are
shown, since that is public already. To see the proposed names, run the script
locally with `--show-names`.

The committed tie-break salt is public, so anyone can reproduce a draw. Set
`REVIEWER_ROUTER_SALT` to make draws unpredictable to authors.

### Reruns

The script treats review requests made by `github-actions[bot]`, and its own
comment on the item, as its earlier routing. Three kinds of pass mark their
comment as incomplete and do not count: a first pass given up because the item
kept changing, a pass that could not name people because an input was
unreadable (the changed-file list or the comment list included), and a pass
that left a role as a pool (a tie with no salt to break it, for one). So
running the workflow again routes normally: requests the incomplete pass did
make stay, and the open roles are filled. On a rerun after a finished pass,
people already asked or reviewing stay in their recorded roles, removed
requests are not made again, and nobody new is added. The one exception is a
recorded request that is not on the item, which is made again.

After a substantive change a maintainer can reopen one role: run the workflow
by hand with `reopen` set to `subject`, `second_reader`, or `architecture`
(`all` reopens the subject and the second reader, and the architecture role
if it has a reviewer). That run routes the reopened role and no other:

- if a request to its reviewer is still outstanding, nothing is sent;
- if the reviewer has already reviewed, they are asked for another look, and
  their earlier verdict no longer counts for the new round;
- if the role is empty, its reviewer is marked away, or a fresh request would
  fall outside the reviewer's eligible topics or architecture scope, it is filled by the
  usual rules. Someone already requested on the item (by a maintainer,
  say) takes the role before anyone new is asked; the other roles keep their
  reviewers. The replacement must meet that role's eligibility checks.
  If nobody qualifies, a maintainer decides.
- on a confirmed core docs change the group is the subject review, so
  reopening `subject` asks every group reviewer on the pull request for
  another look, by the same rules, also when one of them was asked for the
  subject review before the group was confirmed. The reopen is done when all
  of them have been asked.

The new round starts when the request has gone out, or when the outstanding
request is confirmed. If the reopen cannot be carried out, for a role with a
reviewer or an empty one, it stays in the record with the role, the head it
was reopened at, and the reason: the request failed, the request history could
not be read, nobody could be named, the item kept changing (its head
moving during every read included), or the record could not be saved. The comment shows it as "Reopen not carried out
yet", and the next ordinary run retries it. The record also keeps when the
reopen was asked for: if a request to that reviewer is on the item
from that time on, the reopen was carried out and is not repeated, whatever
the reviewer has done since. A reopen to fill an empty role is
done once someone holds the role, including someone a maintainer asked by
hand; that person is not asked for another look. One case leaves no trace: if
the item or the routing inputs cannot be read at all, the run writes
nothing and its summary says to run it again.

A reopen needs a note saying what the reviewer should look at again, in
`reopen_note`: plain text of up to 200 characters, which may link to a review
thread, pull request or issue of this repository. Without a note, or with one
that has markup, a mention, a link elsewhere or too many characters, the
reopen is not carried out: the run reads nothing from the item, requests
nobody, leaves the comment and its rounds as they were, fails, and says why in
its summary. The note is kept for the roles that run reopened, through
retries of the reopen and for the round it opens, and the comment shows it
under "To look at again". A later reopen of the same role replaces it; other
roles' notes are not touched. The run is still for the reopened role only.

The comment notes the reopened role and the head or revision it was reopened
at. To request the core docs group, and nothing else, run the workflow with
`core_docs_group`. A manual run defaults to a dry run.

### Differences from the routing guidance

Where [`ReviewerRouting.md`](ReviewerRouting.md) leaves a choice open, or the
router does less than it says, this is what the router does. Each is a
decision for maintainers to confirm or change.

- **The classifier is built and switched off.** Until maintainers switch it
  on, subjects come from paths. An item that touches several areas, or any
  library path no area lists, goes to a maintainer. A renamed file counts
  under both its old and its new path.
- **On a pull request the classifier cannot pick an area outside the changed
  paths.** The guidance lets it classify from the title, description, and
  diff. The router accepts its primary area only when a changed path belongs
  to that area, so that contributor text cannot steer a review to an
  unrelated area.
- **The core docs group needs a maintainer's confirmation.** The guidance
  asks for the group when a change alters policy or guidance. The router
  cannot judge that, so it waits for `core_docs_group` and applies the usual
  subject-review rule in the meantime.
- **A reviewer with a topic limit is requested automatically only when the
  limit links paths that clearly cover the change**, for whatever role. The
  guidance allows it whenever the review covers one of their topics; a limit
  in words goes to a maintainer.
- **Architecture is requested automatically only for the clear triggers
  listed above**, and only with the scopes secret set. Which triggers count as
  clear is the router's reading of "a clear trigger".
- **Carryover needs a maintainer's confirmation in a manual run**, as the
  guidance asks. Marking the issue ready for review does not confirm the link;
  a closing keyword only makes the issue a candidate on the comment.
- **On a design issue, "review finished" is a ticked box.** An issue has no
  Approve or Request changes, so there is one finished state, and a reviewer
  without write access cannot tick their own box. A new comment by a reviewer
  shows as "commented so far" only at the next pass.
- **`ready for review` must be applied by a person with triage access or
  above.** The guidance says only that the label routes the issue.
- **A changed subject never replaces a reviewer who was asked.** The record
  and its evidence are updated; a maintainer decides whether someone else is
  needed.
- **`CODEOWNERS` still requests its owners.** Those people count as already on
  the pull request and keep a role if they are on the roster.

### Additional GitHub checks

The offline suite uses canned reads and recorded writes. The rollout smoke
tests exercised the workflow token and confirmed that reruns did not duplicate
a review request, assignment, or comment. Additional checks include:

- simultaneous runs on one item to confirm the order of the `queue: max`
  concurrency group;
- whether an assignment GitHub refuses is reported the way the router
  expects (an answer without the person among the assignees);
- whether editing the `Reviewers` comment to mention someone again notifies
  them;
- a manual run with `carryover_from`, to check that the person who started it
  is recorded as confirming the link;
- a manual run with `reopen_note` holding a link to a review thread;
- that the listing of recent design issues and their comments is read within
  the API limits as the number of design issues grows;
- one real classifier call, if the classifier is to be switched on.

### Checking it

```sh
for t in router policy collect assign classify issues features; do
  python3 scripts/tests/test_reviewer_$t.py           # offline
done
# What the workflow would do for one pull request, without writing:
python3 -I scripts/reviewer_assign.py --repo matheconlib/matheconlib --pr 451 --repo-dir . --mode-cap dry-run
# The same for a design issue:
python3 -I scripts/reviewer_assign.py --repo matheconlib/matheconlib --issue 797 --repo-dir . --mode-cap dry-run
# Printing the proposed names (keep the output private):
python3 -I scripts/reviewer_assign.py --repo matheconlib/matheconlib --pr 451 --repo-dir . --mode-cap dry-run --show-names
```

The seven offline suites under `scripts/tests/test_reviewer_*.py` run in the
CI build job on every pull request. `test_reviewer_issues.py` covers design
issues, including the recovery cases (a comment that cannot be saved, a pass
that stops after asking, an assignment that fails or is refused, an issue or
a tick that changes during a pass). `test_reviewer_features.py` covers the
classifier, architecture requests, a subject set by a maintainer, refresh
passes, carryover, and the two workflow files.
