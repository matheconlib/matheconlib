# Contributing to MathEconLib

Thanks for contributing! This is a short guide to how changes land in this repository.

New to Lean 4 or to this library? Start with
[*Lean 4 and `MathEconLib` — A Beginner's Manual*](docs/BeginnersManual.md),
which covers the toolchain, the editor loop, and how to read the library's
core files. Small, well-scoped additions to `ForMathlib/` can be suitable first
contributions; the folder also contains substantial results.

## Choosing a first task

For a small first task, look for an issue labelled
[good first issue](https://github.com/matheconlib/matheconlib/issues?q=is%3Aissue+state%3Aopen+label%3A%22good+first+issue%22).
These issues describe scoped tasks with a starting file and expected result.

If none of those is a good fit, browse
[all open issues](https://github.com/matheconlib/matheconlib/issues?q=is%3Aissue+is%3Aopen)
or ask for help choosing a task in
[GitHub Discussions](https://github.com/matheconlib/matheconlib/discussions).
If you use an LLM, ask it to suggest tasks that fit your Lean experience and to
link to the issues. Verify that an issue is still open and check whether someone
is already working on it.

## Design first for core layers

The project-wide framework for choosing abstractions, theorem scope,
transformations, and public interfaces lives in
[`DESIGN.md`](DESIGN.md).
For economic model families and their instances, also follow the
[economic model design principles](DESIGN.md#design-principles-for-economic-models).

Changes to the foundational layers — `Mechanism/`, `BidderProblem/`, `GameTheory/`,
`Auction/Basic.lean` — or the introduction of a new foundational layer start with a
**design issue** before implementation. Sketch the intended definitions and the main
statements, and get agreement on the shape before writing the proofs.

Use the [Design proposal form](https://github.com/matheconlib/matheconlib/issues/new?template=design-proposal.yml)
to open a design issue in the browser. The form applies the `design` label
automatically. When opening an issue through the CLI or API, fill in the
**Proposal** Markdown in the [design issue template](.github/ISSUE_TEMPLATE/design-proposal.yml)
and submit it as the issue body.

When a design proposal is ready for review, add `ready for review` to start
reviewer routing. If you lack triage access, ask a maintainer to apply the
label.

Apply design-first review when a contribution adds a shared abstraction, adds a
public representation of an existing concept, or introduces an import between
layers. This applies to extensions of existing foundations such as `Preferences`
and `Choice`.

Check for duplication against existing MathEconLib and Mathlib APIs.
Record the canonical API, one representative downstream theorem and its assumptions,
and the direction of any new imports. During PR review, if the downstream theorem
exposes an unresolved choice about a shared abstraction, a public representation,
or an import between layers, ask for a design issue or link an existing one that
covers the question. Agree on the scope there with the contributor before
requesting a refactor or downstream port.

Leaf contributions — new theorems in existing chapters, documentation, applications
built on the existing layers — can go straight to a PR.

## Roadmaps

Use the [Roadmap form](https://github.com/matheconlib/matheconlib/issues/new?template=roadmap.yml)
to plan a set of related contributions. The browser form applies the `roadmap`
label automatically. When opening a roadmap through the CLI or API, fill in
the **Roadmap** field from the [roadmap template](.github/ISSUE_TEMPLATE/roadmap.yml)
and submit the completed Markdown as the issue body.

Briefly describe the results you plan to cover and the literature they draw on.
Break the work into numbered items, suggest where to start, and record
dependencies. Aim for one PR per near-term item. Contributors can implement
roadmap items in a different order from the numbered list.

Where practical, use early items to develop the shared definitions,
infrastructure, and results that later applications can build on. Use each
item's dependencies to decide when it can start. Independent items can proceed
in any order or in parallel.

Follow the
[design principles](DESIGN.md#design-principles) and, for economic models, the
[modeling guidelines](DESIGN.md#design-principles-for-economic-models).
Indicate which items you plan to implement yourself and which are open to
other contributors.

When an item needs design agreement, open or link a focused design issue.
Link each design issue and implementation PR back to its numbered roadmap item.

Roadmap review is optional. Authors are welcome to request feedback at any
stage. As implementation progresses, mark completed items and revise or add
items as the plan develops. Once your roadmap is ready to share, post a link in
a comment on the
[MathEconLib roadmap index](https://github.com/matheconlib/matheconlib/issues/234).

## ForMathlib and upstream contributions

`ForMathlib/` contains general mathematical definitions and results needed by
MathEconLib that are missing from the Mathlib version we use and may be suitable
for upstream contribution. Keep this material independent of economics-specific
definitions, follow Mathlib conventions, and check for existing results before
adding duplicates. Economic models and economics-specific definitions and
theorems belong in the relevant topic folders.

Contributors are encouraged to submit suitable material to Mathlib when they
have the time and interest. Placement in `ForMathlib/` does not imply a commitment
to submit it, a deadline, or guaranteed acceptance. Upstream submission is not
required before merging into MathEconLib; the code must meet our usual review and
build requirements. Link any upstream PR from the corresponding file. Once an
upstream result is available in our Mathlib dependency, replace the local
duplicate through a reviewed change. A volunteer can open or select a scoped
issue to coordinate an upstream contribution.

## Examples and tests

- `MathEconLib/`: reusable definitions, results, constructions, and instances,
  alongside the relevant topic's core API.
- `MathEconLibExamples/`: worked demonstrations of the public API. Definitions
  and instances used only by an example may stay here; this is not the general
  home for instances.
- `MathEconLibTest/`: API and regression checks. When testing a worked example,
  import its development instead of maintaining a second copy.

Keep one canonical development. Move reusable parts of an example into the core
when another application needs them. Core code must not import examples or tests.

## Applying main results

For a new or materially changed theorem presented as a main result in the
README or website, include a checked theorem application: a Lean development
that compiles, constructs a concrete model, proves all the theorem's assumptions
for that model, and applies the named theorem to derive a meaningful conclusion.
An existing development can qualify. Checking only the theorem's type
(a "signature pin") does not.

Additional applications of older main results remain post-launch work under
[#47](https://github.com/matheconlib/matheconlib/issues/47).

## Style and naming

For new and substantially edited Lean code, use Mathlib's
[style guidelines](https://leanprover-community.github.io/contribute/style.html) and
[naming conventions](https://leanprover-community.github.io/contribute/naming.html)
as defaults for source formatting, documentation layout, and declaration names.
Prefer notation familiar to the mathematical or economic setting. Discuss
departures when they materially affect readability or consistency.

MathEconLib's documented policies on [namespaces and public APIs](#public-api),
[citations](#citing-sources), [copyright headers](#copyright-headers), and
[API stability](#api-stability-pins) take precedence.

## Citing sources

Use the author–year format shown below as the default, with complete references.

Contributions may cover selected results or complete papers, subject to our
integration and review standards. Paper-specific developments may remain downstream,
with reusable components contributed here following the [placement guidance](#examples-and-tests).

For work based on a paper or book, give the author, year, and title in the module
documentation, and include a DOI or stable link when available. Include the theorem
or section number when available. State which source results are covered, any
adapted assumptions, and important omissions, as in the example below:

```lean
/-!
# A Becker-inspired crime choice

This example specializes risk-neutral binary choice from the cited analysis:
offending gives payoff `v - p * f`; abstaining gives zero. It does not formalize
the full enforcement model.

## References

Gary S. Becker (1968), *Crime and Punishment: An Economic Approach*,
*Journal of Political Economy* **76**(2), 169–217.
[DOI: 10.1086/259394](https://doi.org/10.1086/259394).
-/
```

Standard textbook examples do not need to be cited. Sources without a DOI can use
a stable link. For ported Lean code, record its source and preserve author credit.

### Original and unpublished research

MathEconLib welcomes original research under the usual contribution and review
standards. You can contribute a result while a paper is in preparation or
without an accompanying manuscript. If a write-up is planned, please mention
it in the module documentation and add a citation when a public version is
available.

For joint unpublished work, coordinate disclosure and credit with your
collaborators before opening a public pull request, including a draft. Share
nonpublic drafts, links, or results only with permission. For independent
work, you can open a pull request when you’re ready.

For PRs formalizing new results, consider naming the people who contributed
to the mathematics or the Lean development in the PR description and saying
what they contributed. Follow the existing guidance for the copyright and
`Authors` lines. For jointly authored commits, you can also use GitHub’s
`Co-authored-by` trailer.

For a new Lean formalization of a known result, cite the source and explain
what the formalization contributes.

If you claim a novel mathematical result, economic application, or proof, use
the `novelty claim` label. Identify the specific contribution and explain
what is new. When citing related work, make clear what that work establishes
and what your claim adds. For example, “The cited theorem assumes finitely
many contracts. I demonstrate the extension to arbitrary contract types.” If
an earlier reference comes to light, update the citation and revise or
withdraw the novelty claim as appropriate.

To add the `novelty claim` label to a pull request or design issue you opened,
post `+novelty-claim` by itself in a new comment. On a pull request, use the
Conversation tab.

**Source discrepancies.** If you find a possible error or missing assumption
in a cited result, identify the version and the relevant theorem, section, or
page. Explain the discrepancy and link to a Lean counterexample or a corrected
statement when available.

If you have triage access, apply the `source discrepancy` label yourself.
Otherwise, request it in the description. These labels record what the
contributor is claiming or reporting.

Lean checks the proof against the formal statement and its hypotheses. The
library’s proof-integrity checks enforce its axiom policy. Maintainers review
the formalization, its economic interpretation, its documentation, and its API.

Scholarly peer review is a separate process. While MathEconLib reviewers may offer
feedback on novelty claims, a full assessment of novelty or literature priority
is generally beyond the scope of MathEconLib review.

## Copyright headers

Use the Mathlib-style header below for ordinary contributions. CI checks it.
Add your name to the copyright and `Authors` lines of a file you contribute to
substantially.

```lean
/-
Copyright (c) 2026 Your Name. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Your Name
-/
```

### U.S. Government work

For U.S. Government work prepared as part of official duties and covered by
17 U.S.C. § 105, use this header with your name on the `Authors` line.

```lean
/-
U.S. Government work. No U.S. copyright under 17 U.S.C. § 105.
See LICENSE for the repository's Apache 2.0 license.
Authors: Your Name
-/
```

In files using this notice, place the setting below immediately after the
imports and before the module docstring. It disables Mathlib's header linter
for that file. CI checks the notice with `scripts/check-headers.sh`.

```lean
-- The repository header checker validates the official-duty notice.
set_option linter.style.header false
```

For a file that contains both U.S. Government work covered by 17 U.S.C. § 105
and Apache-licensed material, use the standard header for the Apache-licensed
material. Preserve existing copyright notices and author credit. In the module
docstring, identify the Government contribution by author and link to the
relevant changes or declarations at a pinned commit. If switching from the
Government-only header, remove `set_option linter.style.header false`.

Suggested module docstring wording:

> The U.S. Government contribution by [name], identified in [commit-pinned link],
> is not protected by U.S. copyright under 17 U.S.C. § 105. The file’s copyright
> and Apache 2.0 notices apply to the Apache-licensed material.

## Public API

The statements, names, hypotheses, and binder names of existing public declarations
are API. Downstream files and external users rely on them, so any change to them —
however small — is called out explicitly in the PR description, with a sentence on
why the change is needed.

Project-owned declarations live under `MathEconLib`; see the
[public-name mapping](docs/NamespaceMigration.md). Following the naming ruling
in #45, general carrier structures keep short names in a sufficiently specific
topic namespace, such as `MathEconLib.Auction`.
Behavioral, optimality, and normalization predicates instead use precise,
setting-specific names that state the condition they impose. If two carriers with
the same short name routinely co-occur, distinguish the carrier names too.

## Verification bar

Every PR must satisfy:

- `lake build` is green.
- `lake lint` passes.
- The proof integrity check passes: no `sorry`, `admit`, or `native_decide` in
  project code, and compiled declarations use only `propext`, `Classical.choice`,
  and `Quot.sound` as axioms.
- Both library and test imports are regenerated and verified with
  `bash scripts/update-imports.sh`.

From the repository root, use:

```bash
lake exe cache get                 # first checkout, or after a dependency/toolchain change
git add path/to/NewFile.lean        # if adding a Lean file
bash scripts/update-imports.sh      # regenerate both root import files, then verify them
lake build                         # includes API pins and MathEconLibTest/Manual/HandsOn.lean
lake lint                          # environment linters against scripts/nolints.json
python3 scripts/check-proof-integrity.py
```

Omit the `git add` line if you have not added a file. Include changes to
`MathEconLib.lean` and `MathEconLibTest.lean` in your commit.
Use `bash scripts/update-imports.sh --check` to verify imports without changing files.
CI can commit regenerated imports on unprotected branches in this repository.
On protected branches and fork PRs, regenerate and commit the imports locally if needed.

CI runs the proof integrity check as a failing step in the build job. It builds
every project Lean source, including files missing from umbrella imports, then
examines compiled declarations and their transitive axiom dependencies. Private
declarations and unused custom axioms are included. A fresh source audit elaborates
the file and applies the same axiom collector to anonymous-example environments
retained in Lean's info trees. This covers `example`s and their auxiliary proofs discarded from
compiled files, even inside interpolated strings or generated by macros with warnings disabled. The
text scan provides early diagnostics; comments and literal strings are harmless.

The regular Lean workflow can reuse matching source audits from successful `build` jobs on pushes to `main`, even when the advisory documentation job is pending or unsuccessful. It reruns the compiled-declaration check and every missing source audit. The cache key includes transitive project imports, tracked non-Lean files, and the pinned Lean and Lake setup. Elaboration can also depend on untracked data or external state. The required merge-queue workflow and the standalone checker command above run the full source audit every time.

The local report is `.lake/proof-integrity/report.json`; CI saves it as the
`proof-integrity` artifact, including failures. It lists the sources, their hashes,
and a declaration reaching each forbidden axiom, including separate source
elaboration counts and violations. Dependencies in `.lake` and the
checker itself are excluded as audit roots; dependencies used by project
declarations are still followed. This checks proof assumptions, not whether an
economic definition or theorem statement is correct.

To test the checker, run `python3 scripts/tests/test_proof_integrity.py`. Its
deliberately invalid fixtures use `.lean.txt` filenames and are compiled only
inside temporary test projects.

### Windows

The commands above assume a Unix shell. On Windows without `bash`, the following worked in
PowerShell.

- **Imports.** `scripts/update-imports.sh` wraps `mk_all`. Run it directly for both libraries,
  then verify:

  ```powershell
  lake exe mk_all --lib MathEconLib --git
  lake exe mk_all --lib MathEconLibTest --git
  lake exe mk_all --lib MathEconLib --git --check
  lake exe mk_all --lib MathEconLibTest --git --check
  ```

  Without `--check`, `mk_all` exits with status 1 when it updates a file; that is not an error.
  The `--check` runs should exit with status 0.
- **Proof integrity.** The checker reads files with Python's default encoding, which fails with a
  `charmap` decode error on Windows. Enable UTF-8 mode first:

  ```powershell
  $env:PYTHONUTF8 = '1'
  python scripts/check-proof-integrity.py
  ```

  The checker also builds every `.lean` file in the repository, so remove scratch `.lean` files
  from the repository root before running it.
- **Line endings.** The repository uses LF line endings. Git for Windows converts them to CRLF by
  default, and then `mk_all --check` can report the root import files as out of date. Clone with
  `git clone -c core.autocrlf=false …`, or run `git config core.autocrlf false` in an existing
  clone before editing. Editors can still save files with CRLF; `git ls-files --eol` shows the
  ending of each file, and a diff that marks every line as changed usually means a file was
  converted.

### Environment linters

`lake lint` runs Batteries' environment linters on `MathEconLib` and fails CI on
any finding outside `scripts/nolints.json`. The `scripts/nolints.json` baseline
only shrinks: do not add new entries to it (you may remove resolved entries with
`lake lint -- --update`). For a deliberate new exception, annotate the declaration
in source with `@[nolint ...]` and a one-line comment giving the reason.

### Build warnings

Contributions should avoid introducing new compiler or linter warnings. Fix new
warnings where practical; otherwise explain in the PR why they are needed. Keep
any linter suppression narrow and justified.

CI's warning-count comparison is informational; an increase does not fail CI.
All verification requirements above still apply.

## Lean and Mathlib upgrades

The pins on `main` define the supported Lean/Mathlib combination. Upgrade work
is voluntary, with no fixed schedule or maximum version lag.

1. Open a focused PR stating the current and proposed versions and the reason
   for upgrading. Use the Lean version required by the chosen Mathlib revision.
   Keep `lean-toolchain`, the Mathlib requirement in `lakefile.toml`, and Lake's
   generated `lake-manifest.json` consistent.
2. Include the proof, import, and setup-documentation adaptations needed for the
   migration. Keep unrelated refactors and new features separate. Changes to
   public statements still follow the [API stability policy](#api-stability-pins).
3. Follow the [verification bar](#verification-bar) from a fresh checkout of the
   proposed revision, restoring its matching Mathlib cache and building all default
   targets. Record the tested commit and results in the PR, review any new warnings
   under the [warning policy](#build-warnings), and confirm applicable CI passes on
   the latest revision before merging.

## API stability pins

`ApiStability.lean` at the repository root pins the exact statements of the
library's core theorems and definitions; it is built by the default `lake build`.

If your change turns that file red, the change alters a public statement (an added
hypothesis, a changed conclusion, a renamed or deleted declaration). A red pin is a
question, not permission to change the contract: open a design issue and get
agreement before changing the statement, and do not edit the pin merely to make the
build pass. Once the API change is approved, update the signature and its pin
together in the same PR.

New layers pin their own public API next to themselves in `MathEconLibTest/` (see
`MathEconLibTest/Pricing/SingleParameter/Compatibility.lean`), so early iteration stays cheap
while a layer is young. Once a layer has downstream users inside the library, its
pins are promoted into `ApiStability.lean`; from then on its statements follow the
design-first rule.

## Branches and stacked PRs

Fill in the applicable sections of the
[pull request template](.github/pull_request_template.md) when you open a PR,
including through the CLI or API.

Start a short-lived topic branch from current `main`; ordinary PRs target `main`.
For dependent work, branch from the parent and target its branch so the child diff
shows only the dependent change. Each PR description names its base and links its
parent and any known children.

Maintainers can use `codex/maintainer/` for their protected topic branches and
`codex/shared/` for protected integration bases. Only the named branch owners
and merge maintainers may update protected shared branches. Ordinary contributor
topic branches remain available outside those reserved namespaces.

For example, a shared lemma and its application can be reviewed separately:

| PR | Head branch | Base branch | Description |
| --- | --- | --- | --- |
| A | `envelope-lemma` | `main` | Shared lemma; child: B |
| B | `envelope-example` | `envelope-lemma` | Application; depends on A |

1. Merge A first and fetch current `main`. Keep a reference to the last parent
   commit contained in B until the child is refreshed.
2. Refresh B onto `main` and retarget its PR to `main`. After a squash merge,
   replay only B's commits, using [git rebase --onto](https://git-scm.com/docs/git-rebase)
   with that parent commit as the boundary. Coordinate any rewrite of a shared
   branch; use `--force-with-lease` when pushing rewritten history. Check that B's
   diff contains only its intended application before deleting the parent branch.
3. After a refresh or conflict resolution, rerun the import checks and `lake build`
   from the [verification bar](#verification-bar), and wait for applicable CI on
   the latest revision. Verify against current `main` before merging: an old
   green check can predate changes to build requirements.
4. Leave a brief update naming the new base, conflicts resolved, substantive
   changes, and check results. Request another review when statements, APIs,
   implementation, or guidance changed substantively; carry forward
   earlier feedback and confirm that required changes are addressed.

The [stack-review guidance](docs/REVIEWING.md#how-to-write-the-review) explains
where to put shared feedback and which PR owns a blocker.

## Review

- PRs touching the core layers get a maintainer review before merge.
- We recommend getting approval from at least two reviewers before merging.
  Maintainers may make exceptions to this recommendation.
- After a PR changes, carry forward an earlier approval if the substance of
  that review still applies. If the revision materially changes something
  the reviewer assessed, check whether a later review covers the changed
  material. A maintainer decides whether another review is needed and may
  ask the original reviewer or another qualified reviewer.
- Before merging, confirm that the applicable GitHub Actions checks pass on the
  latest PR revision and that review requests have been addressed. Report the
  build, import checks, and any relevant axiom/API-pin checks in the PR description.
- Foundational changes require design agreement before implementation. If an
  API change breaks a stability pin, obtain design agreement and update the
  declaration and pin together. Leaf contributions can go straight to a PR;
  changes that also touch a core layer still need maintainer review.
- Keep PRs single-purpose and reviewable: one theme per PR, with a short
  description of what is proved and where it sits in the library.

### After receiving a review

1. Reply inline when the reviewer asks a question, when a change needs
   explanation, or when you propose a different fix or want to defer the
   feedback. A typo or formatting fix that is clear in the diff needs no reply.
2. Resolve straightforward fixes once they are in the diff. Give the reviewer
   another look before resolving if the fix needs judgment, a question remains,
   or the reviewer asked to verify it. If you’re unsure, ask in the thread.
   Resolve deferred feedback once the reviewer agrees, and link any follow-up.
3. When the revision is pushed and ready for another pass, use GitHub’s
   **Re-request review** control in the **Reviewers** sidebar. Include anyone
   who requested changes and any prior approver the maintainer asks to review
   again under the [review guidance](#review). Post one short PR update
   summarizing what changed and linking any threads that still need a decision.

### Maintainer merge queue

An allowlisted maintainer can queue an approved PR once its required checks pass.
Select **Merge when ready** on GitHub. The queue builds the PR together with the
latest `main` and merges only after the required `build` passes on that integration
commit. The queue build also runs the proof-integrity check.

To enqueue a ready PR from the command line, use the explicit GitHub queue
mutation. Set `pr` to the PR number.

```bash
pr=123
read -r pr_id head_sha < <(
  gh pr view "$pr" --repo matheconlib/matheconlib --json id,headRefOid \
    --jq '[.id, .headRefOid] | @tsv'
)
gh api graphql \
  -f 'query=mutation($id: ID!, $head: GitObjectID!) {
    enqueuePullRequest(input: {pullRequestId: $id, expectedHeadOid: $head}) {
      mergeQueueEntry { state position }
    }
  }' \
  -f id="$pr_id" -f head="$head_sha"
```

See the [main rulesets](https://github.com/matheconlib/matheconlib/rules) and
[GitHub's merge queue guide](https://docs.github.com/en/pull-requests/how-tos/merge-and-close-pull-requests/merging-a-pull-request-with-a-merge-queue).
