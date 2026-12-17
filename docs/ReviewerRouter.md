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

Three further scripts implement the routing rules in
[`ReviewerRouting.md`](ReviewerRouting.md) (merged in
[#569](https://github.com/matheconlib/matheconlib/pull/569)), so they can be
tested and replayed before any request is sent. Two of those rules are applied
in their most cautious form: reviewers' topic limits, and asking the core docs
group only for policy changes. The parts not covered are listed under
[Differences from the routing guidance](#differences-from-the-routing-guidance).
The scripts sit beside
`scripts/reviewer_router.py`, which is unchanged apart from two small fixes:
how it splits a patch into lines, and reporting a `gh` call that times out or
cannot start as a failed read.

| Script | What it does |
| --- | --- |
| `scripts/reviewer_policy.py` | The rules as pure functions: strict roster parsing, subject resolution from paths, existing reviewers and removed requests, subject reviewer, core docs group, second reader, architecture flags, least-recently-requested order with recorded tie-breaks. No network code. |
| `scripts/reviewer_collect.py` | Builds the item snapshot the policy reads, with GET-only allowlisted `gh api` calls. A snapshot holds paths, counts, logins, SHAs, review states, request events, and declaration names. It holds no patch text and no title or body text. |
| `scripts/reviewer_replay.py` | Runs both over recent items and prints aggregate counts. Per-item reports go to a local directory. |

These three scripts are read-only: none of them requests a reviewer or posts a
comment. The write path is the separate entry point described under
[Live routing](#live-routing). Nothing here counts approvals.

- **Only the roster on `main` is approved.** That is
  [`ReviewerExpertise.md`](ReviewerExpertise.md), which the workflow reads
  through the API. A roster passed as a local file is a fixture: the CLI needs
  `--fixture`, every report carries a banner, and a fixture with real logins
  yields pools only, never a named person.
- **Missing data narrows the output.** Without availability, a request
  ledger, or a readable timeline, a slot shows its eligible pool instead of a
  name. An empty or unlisted subject area goes to a maintainer.
- **Path-only.** No classifier or language model is used. A PR that touches
  several areas is reported as unclear.
- **Architecture is a flag.** A maintainer decides whether to ask anyone. In
  the design-first paths the flag covers a removed or renamed public
  declaration and a changed line of a public declaration's signature. Where
  the patch does not show the declaration's first line, the signature check
  goes by the hunk header and the shape of the changed line, so it can also
  fire on a line of a proof.
- **A reviewer with a topic limit is never named.** The roster can put a
  paragraph under a username saying which topics that person reviews. Whether
  a change falls inside those topics is a judgement the rules do not make, so
  they never name that person for any role, in any area. The item is flagged
  so a maintainer can ask them. Someone already on the item keeps their role.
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

`.github/workflows/reviewer_router.yaml` runs `scripts/reviewer_assign.py` when
a pull request is opened, reopened, or marked ready for review. Drafts are
skipped. The script decides with `reviewer_policy.route`. What it does next is
set by `mode` in `.github/reviewer-router.json`.

### Rollout

**Stage 1, the committed setting: a path-based dry run.** `mode` is `dry-run`. Each run writes what it would do to
the job summary of the workflow run. It requests nobody and posts no comment,
and the summary withholds proposed names. A test in
`scripts/tests/test_reviewer_assign.py` fails if the committed mode is anything
else.

**Stage 2, requests switched on, is a maintainers' decision** and a change to
`mode`. Before it:

- the dry-run summaries should match what maintainers would have done on the
  same pull requests;
- review rounds should work as [`ReviewerRouting.md`](ReviewerRouting.md)
  describes them: the recorded reviewer keeps each role, **Comment** leaves a
  role awaiting, **Approve** and **Request changes** complete it, a failed
  request is made again, and a maintainer can reopen one role. The code for
  this is here and tested offline; it has not run against GitHub;
- maintainers decide which parts of the guidance the first live rollout
  covers. The parts this router does not do are listed under
  [Differences from the routing guidance](#differences-from-the-routing-guidance).

Follow-ups, not part of either stage yet: the LLM classifier and design
issues.

With no `docs/ReviewerExpertise.md` on `main`, no
`.github/reviewer-router.json`, or `"mode": "off"`, a run prints one line and
exits.

### What happens on a pull request

1. The workflow uses `pull_request_target`, so the workflow file and the
   scripts come from the default branch. It never checks out, builds, or runs
   the pull request's code.
2. The script reads the configuration, the roster, and `CODEOWNERS` from the
   default branch at one recorded commit, through the API.
3. `reviewer_collect` reads the pull request: changed paths, reviews, and who
   was requested or removed.
4. The request history of the most recent pull requests gives the
   "least recently requested" order.
5. The rules name people, or hand a slot to a maintainer with the reason.
   Just before writing anything, the comment included, the script reads the
   pull request again, even when it has nobody to request. If anything differs
   from what the decision used (head, base, state, pending requests, request
   and removal events, reviews, files), it discards the decision and tries
   once more; a second difference means nobody is requested.
6. In `dry-run` mode the script stops here and prints its report. In `live`
   mode it sends one review request per named person and posts or updates one
   comment listing who was asked in which role, where each review stands, and
   what needs a maintainer. The comment names people in code formatting,
   without `@`. It lists no pools and no availability, and it contains no text
   from the pull request. A live pass always leaves this comment, also when it
   requests nobody: the comment is the record that the pull request was routed.

A stacked pull request is routed against its own base branch: its changed
files are the diff against that base, and the record keeps the base branch
and SHA. The roster and the configuration always come from `main`. Design
issues are not handled yet.

### The routing record and review rounds

The comment ends with a hidden line holding the routing record: the pull
request number, base branch and SHA, head SHA, roster commit, the subject and
material areas, who holds the subject and second-reader roles, who was asked
from the core docs group, the head at which that group was confirmed, where
each role stands, which requests failed, when a role was last reopened and at
which head, and any reopen still to be carried out (the role, the head it was
reopened at, and why it is waiting). It holds no diff text. Only a comment by `github-actions[bot]` is read
back, each field is checked, and whether a recorded person may still hold a
role is decided by the rules again on every pass.

- **The recorded reviewer keeps the role.** A later pass takes the role
  holders from the record, so two reviewers do not swap roles when the pull
  request's subject changes. Someone asked by hand or through `CODEOWNERS`
  takes a role that is still open.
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
  its place. The states are as of the last run: a review submitted later shows
  up at the next run.
- **A deliberate removal is honoured.** If the request to a recorded reviewer
  was removed, the role is open again and that person is not asked again.
  Nobody replaces them until a maintainer reopens the role.
- **A failed request is made again.** A request that timed out or was refused
  leaves the pass marked incomplete. The next run asks the same person again
  and leaves the requests that went through alone. It does not pick someone
  else; to replace a person who cannot be requested, mark them away. A run for
  one role or for the core docs group leaves the missing request of another
  role alone and says so; an ordinary run makes it.
- **The intended roles are saved before any request is sent.** A pass that
  is about to request someone first writes the record, with the roles it
  intends, to the comment, then sends the requests, then completes the
  comment. If the record cannot be saved, nobody is requested. If the pass
  stops half way, or the closing comment cannot be written, the next run
  reads the saved roles, checks which requests are on the pull request, and
  makes the ones that are missing. If the first post of the comment fails or
  times out, the pass does not post a second one: it completes the first if
  it can find it, and otherwise leaves the next run to find what is there.
- **The comment gives no reason that comes from the away list.** When a
  recorded reviewer is replaced because they are marked away, the comment
  says only that they no longer hold the role.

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

A reviewer whose roster entry carries a topic limit is never requested by the
router, as subject reviewer, second reader, or group member. When such a
reviewer is listed for the pull request's area, the comment notes that a
listed reviewer with a topic limit was not requested, without the name, and a
maintainer can ask them. If they are the only eligible reviewers for the area,
the subject slot goes to a maintainer.

### Configuration

`.github/reviewer-router.json`, read from the default branch:

| Key | Meaning |
| --- | --- |
| `mode` | `dry-run` (the committed setting) only writes the job summary, with proposed names withheld. `live` requests reviewers and keeps the comment. `off` does nothing. |
| `accept` | Assumptions the maintainers accept so that people can be named. Without them every slot goes to a maintainer. |
| `ledger_window` | How many recent pull requests supply the request history (0 to 50). |
| `max_new_requests` | If the rules ask for more requests than this on one pull request, nobody is requested and a maintainer is told. The pass is left unfinished, so the next run after the limit is corrected routes as usual. |
| `tiebreak_salt`, `tiebreak_salt_id` | Key for the recorded tie-break draw. |

The two assumptions that can be accepted:

- `availability-roster-default`: everyone on the roster is available unless
  marked away. Maintainers mark people away in the optional repository secret
  `REVIEWER_ROUTER_AWAY` (logins separated by commas). The list is never
  printed.
- `ledger-public-only`: request history comes from public pull request
  timelines only. Requests made elsewhere are not seen.

No other missing input can be accepted. A timeline or request history that
is unreadable, or cut off at the page cap, always sends the slot to a
maintainer.

A dry run's job summary is public on a public repository, so it says "would
request a reviewer" without the name. People already on the pull request are
shown, since that is public already. To see the proposed names, run the script
locally with `--show-names`.

The committed tie-break salt is public, so anyone can reproduce a draw. Set the
optional secret `REVIEWER_ROUTER_SALT` to make draws unpredictable to authors.

### Reruns

The script treats review requests made by `github-actions[bot]`, and its own
comment on the pull request, as its earlier routing. A pass that was abandoned
because the pull request kept changing, that could not name people because
an input was unreadable (the changed-file list or the comment list included),
or that left a role
as a pool (a tie with no salt to break it, for one) marks its comment as
incomplete and does not count, so
running the workflow again routes normally: requests the incomplete pass did
make stay, and the open roles are filled. On a rerun after a finished pass,
people already asked or reviewing stay in their recorded roles, removed
requests are not made again, and nobody new is added. The one exception is a
recorded request that is not on the pull request, which is made again.

After a substantive change a maintainer can reopen one role: run the workflow
by hand with `reopen` set to `subject` or `second_reader` (or `all` for both).
That run routes the reopened role and no other:

- if a request to its reviewer is still outstanding, nothing is sent;
- if the reviewer has already reviewed, they are asked for another look, and
  their earlier verdict no longer counts for the new round;
- if the role is empty, or its reviewer is marked away, it is filled by the
  usual rules. Someone already requested on the pull request (by a maintainer,
  say) takes the role before anyone new is asked; the other role keeps its
  reviewer. A reviewer with a topic limit is left to a maintainer.
- on a confirmed core docs change the group is the subject review, so
  reopening `subject` asks each group reviewer already on the pull request for
  another look, by the same rules. The reopen is done when all of them have
  been asked.

The new round starts when the request has gone out, or when the outstanding
request is confirmed. If the reopen cannot be carried out, for a role with a
reviewer or an empty one, it stays in the record with the role, the head it
was reopened at, and the reason: the request failed, the request history could
not be read, nobody could be named, the pull request kept changing, or the
record could not be saved. The comment shows it as "Reopen not carried out
yet", and the next ordinary run retries it. The record also keeps when the
reopen was asked for: if a request to that reviewer is on the pull request
from that time on, the reopen was carried out and is not repeated, whatever
the reviewer has done since. A reopen to fill an empty role is
done once someone holds the role, including someone a maintainer asked by
hand; that person is not asked for another look. One case leaves no trace: if
the pull request or the routing inputs cannot be read at all, the run writes
nothing and its summary says to run it again.

The comment notes the reopened role and the head it was reopened at. To
request the core docs group, and nothing else, run the workflow with
`core_docs_group`. A manual run defaults to a dry run.

New commits do not trigger a run.

### Differences from the routing guidance

What [`ReviewerRouting.md`](ReviewerRouting.md) describes and this router does
not do, or does more cautiously:

- **No classifier.** Subjects come from changed paths. A pull request that
  touches several areas, or any library path no area lists, goes to a
  maintainer. A renamed file counts under both its old and its new path.
- **The core docs group needs a maintainer's confirmation.** The guidance
  asks for the group when a change alters policy or guidance. The router
  cannot judge that, so it waits for `core_docs_group` and applies the usual
  subject-review rule in the meantime.
- **A reviewer with a topic limit is never requested automatically.** The
  guidance allows it when the review covers one of their topics.
- **Architecture stays a maintainer's decision.** The guidance requests an
  Architecture-list reviewer automatically when their approved scope covers a
  clear trigger. The roster lists who the architecture reviewers are, but the
  scope each one is approved for is in private maintainer notes, so the router
  cannot tell whose scope covers a trigger. It reports the trigger with its
  evidence and leaves the request to a maintainer.
- **A retarget is picked up only at the next run.** The guidance reassesses
  when the target branch changes; no run is triggered by that yet.
- **Design issues are not routed.**
- **The comment is refreshed only when the router runs.** A review submitted
  between runs shows in the comment at the next run. The record has no free
  text, so a reopened role is noted with its head but not with what needs
  another look.
- **`CODEOWNERS` still requests its owners.** Those people count as already on
  the pull request and keep a role if they are on the roster.

### Checking it

```sh
python3 scripts/tests/test_reviewer_assign.py     # offline
# What the workflow would do for one pull request, without writing:
python3 -I scripts/reviewer_assign.py --repo matheconlib/matheconlib --pr 451 --repo-dir . --mode-cap dry-run
# The same, printing the proposed names (keep the output private):
python3 -I scripts/reviewer_assign.py --repo matheconlib/matheconlib --pr 451 --repo-dir . --mode-cap dry-run --show-names
```

The four offline suites under `scripts/tests/test_reviewer_*.py` run in the
CI build job on every pull request.

`pull_request_target` workflows run from the default branch, so this workflow
cannot run from the pull request that adds it. Its first real run is after
merge, as a dry run.
