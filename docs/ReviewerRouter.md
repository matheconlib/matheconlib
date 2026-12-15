# Reviewer router pilot

Status: **pilot, read-only, not deployed.** It is not wired into CI and has no
workflow, token, or schedule. Its output is advisory. It does not request or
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

Three further scripts implement the routing rules proposed in
[#569](https://github.com/matheconlib/matheconlib/pull/569) at `def6cace`, so
they can be tested and replayed before anything is enabled. They sit beside
`scripts/reviewer_router.py`, which is unchanged.

| Script | What it does |
| --- | --- |
| `scripts/reviewer_policy.py` | The rules as pure functions: strict roster parsing, subject resolution from paths, existing reviewers and removed requests, subject reviewer, core-process fan-out, second reader, architecture flags, least-recently-requested order with recorded tie-breaks. No network code. |
| `scripts/reviewer_collect.py` | Builds the item snapshot the policy reads, with GET-only allowlisted `gh api` calls. A snapshot holds paths, counts, logins, SHAs, review states, request events, and declaration names. It holds no patch text and no title or body text. |
| `scripts/reviewer_replay.py` | Runs both over recent items and prints aggregate counts. Per-item reports go to a local directory. |

Status: **pilot, read-only, not deployed.** No workflow, token, or schedule.
Nothing here requests a reviewer, posts a comment, or counts approvals.

- **No approved roster exists yet.** `main` has no
  `docs/ReviewerExpertise.md`. A roster passed as a local file is a fixture:
  the CLI needs `--fixture`, every report carries a banner, and a fixture with
  real logins yields pools only, never a named person.
- **Missing data narrows the output.** Without availability, a request
  ledger, or a readable timeline, a slot shows its eligible pool instead of a
  name. An empty or unlisted subject area goes to a maintainer.
- **Path-only.** No classifier or language model is used. A PR that touches
  several areas is reported as unclear.
- **Architecture is a flag.** A maintainer decides whether to ask anyone.

```sh
python3 scripts/reviewer_collect.py pr 451 > snapshot.json
python3 scripts/reviewer_policy.py --snapshot snapshot.json --roster ROSTER.md --fixture
python3 scripts/tests/test_reviewer_policy.py     # offline
python3 scripts/tests/test_reviewer_collect.py    # offline
```

`scripts/tests/fixtures/reviewer-routing/roster.synthetic.md` copies the area
structure of the #569 draft with placeholder logins. It is not a roster.
