# Reviewing for MathEconLib

How review works here, written down for the second reviewer and everyone
after. This is observed practice from the first ~60 PRs, not aspiration.
Authoring rules live in CONTRIBUTING.md; this file is the other side of the
table. A case index at the end maps each rule to the PRs where it happened.
Project-wide design principles live in [`DESIGN.md`](../DESIGN.md); this file
describes how review applies them.
When reviewing an economic model family or instance, use the
[economic model design principles](../DESIGN.md#design-principles-for-economic-models)
alongside the review order below.

## What review is for

CI builds the library, API pins, tests, and examples and checks both import
lists. Its proof integrity check rejects incomplete proofs and nonstandard
axioms, including unused and private axioms; the report is saved with the build
artifacts. See [CONTRIBUTING.md](../CONTRIBUTING.md#verification-bar) for local
commands and coverage. Review checks meaning:
is the headline statement the theorem the cited paper states, are the
hypotheses honest and load-bearing,
and is the API something the next file can build on. A wrong hypothesis in a
docstring is treated as a pre-merge blocker.

## The review order

**Before step 1, check alignment with the design and roadmap.** Where
applicable, compare the PR’s scope, definitions, and public API with the
linked design issue or document and the relevant roadmap item. Flag
material departures and check whether they were agreed to.

1. Statements first. Read the headline against the cited economics:
   quantifiers, claimed generality, silently strong hypotheses. Junk values
   and edge behavior get documented, not engineered away. Assumptions enter
   where they become necessary: measure-level before density, division-free
   identities before quotient formulas, and pointwise derivatives before
   global smoothness.
2. Hypotheses. An assumption the proof never consumes is a defect. The
   strongest check is constructive: build an instance or a counterexample to
   show a guard is load-bearing and the hypotheses are satisfiable.
3. Useful abstractions. For a new public definition, ask which theorem needs
   it and wait for a [concrete second consumer](../DESIGN.md#p2-generalize-to-the-most-useful-shared-level-then-specialize).
   Ask whether the proposed definition or result is a special case of something
   useful elsewhere. Check whether restrictions on dimension, finiteness, or
   connectedness belong in shared definitions, in theorem hypotheses, or in
   the scope of a particular model. Distinguish a broader interface from a
   broader theorem. When a shared definition or theorem uses scalars or fixes
   the dimension, identify where that restriction first matters. If the
   proposed interface supports multiple dimensions, check a representative use
   that exercises that scope, such as a two-good model whose payoff depends on
   both goods. When asking for a change, identify another use or a shared
   result, explain how it fits, and say what the author can complete in this
   contribution. Raise choices about shared definitions and interfaces during
   [design review](../CONTRIBUTING.md#design-first-for-core-layers) when the
   contribution already calls for it.
4. API surface. Start by expressing a representative caller using the existing
   library or Mathlib API. Use notation or a local view for a change in
   presentation. Add a public bridge when both representations have a demonstrated
   role, and check that imports point from applications toward shared foundations.

   For example, better-first preference notation can use the existing comparison
   in reverse. A potentially cyclic majority outcome needs a raw relation with its
   own stated laws.

   At a transformation boundary,
   record what is preserved, which deviations remain expressible, and what is
   lost; reverse implications need an explicit bridge, and transport instances
   must not create search cycles. Check downstream use through the documented
   umbrella: a young layer's pin file imports only that umbrella, so a missing
   export or public dependency fails the build; what pins do not exercise stays
   a prose check. Approved signature changes and their pins move together; a
   red pin is a question, not a permit. Naming follows the #45 ruling recorded
   in CONTRIBUTING.md.
5. Witnesses. Headline hypotheses and advertised features are certified by an
   instance or end-to-end example that actually exercises them; constructing
   only the input certifies nothing. Reuse existing examples and cross-check an
   independent formula when available. Check the
   [placement rules](../CONTRIBUTING.md#examples-and-tests): reusable definitions,
   results, constructions, and instances belong with the core API; worked
   demonstrations belong in examples; API and regression checks belong in tests.
   Example-local definitions and instances may stay with their demonstration.
   Tests should import a worked example rather than duplicate it, and core code
   must not import examples or tests.
6. Machines first, then you. Do not relitigate what CI checks. When CI did
   not run, do the missing run yourself and say so in
   the review. Check the [warning comparison](../CONTRIBUTING.md#build-warnings)
   and review justifications for new warnings or linter suppressions. For Lean/Mathlib
   upgrades, check the [upgrade policy](../CONTRIBUTING.md#lean-and-mathlib-upgrades)
   and the recorded migration results.
7. Docs and attribution. Docstrings and README claims are checked against
   the actual declarations. Check the
   [citation guidance](../CONTRIBUTING.md#citing-sources): paper- or book-based
   work names its author, year, and title, and includes a DOI or stable link when
   available, with theorem or section numbers when available and adaptations
   stated. Standard toy examples
   need no invented citation. Ported files carry correct author lines and a
   provenance note.

## How to write the review

When you finish a requested review, open **Files changed**, choose
**Review changes**, and submit your verdict on the current PR head. Choose
**Approve** if you found no blockers, **Request changes** if a blocker remains,
or **Comment** for partial feedback. To include inline notes in the verdict,
choose **Start a review** on the first note and submit them together.

The [review guidelines](../CONTRIBUTING.md#review) recommend at least two
approvals that cover the current revision. An allowlisted maintainer decides
whether to [enqueue the PR](../CONTRIBUTING.md#maintainer-merge-queue) once the
required checks pass and review requests are addressed.

Verdict in the first sentence. Praise specifically, naming the verified
thing: it is evidence you read the work. Number the blocking asks, label
everything else ("Non-blocking:", "take or leave"); blockers and nits never
mix, and curation is kindness - a ten-item review is help, a forty-five-item
review is hostility.

Apply `awaiting-author` when review is waiting for the author to answer a
specific question or make a revision. Leave optional suggestions in the review
comments. Once the author has addressed the outstanding request, they can clear
the label with a standalone `-awaiting-author` comment on their issue or PR.
On an unlabeled PR, check the open threads and pending review requests to see
who should act next.

For a stack: systemic feedback is stated once on the tracking issue and the
per-PR reviews point back to it. Request Changes only on the PRs that own a
concrete blocker; siblings get Comment. For base branches, refreshes, and review
handoff after a parent merges, see the
[branch and stacked-PR guidance](../CONTRIBUTING.md#branches-and-stacked-prs).

Decide, do not deflect. State maintainer decisions so the author does not
have to guess; accept-now-with-bridge versus redesign-later is a ruling, and
the reviewer opens the follow-up issue. Open design questions move to a
design issue, never a review thread. Hand the author the fix, not just the
complaint. And own the project's gaps in the review itself: "our gap, not
yours."

## Reviewing with an LLM

Policy set at the 2026-09-03 meeting: LLM-assisted review is the normal
working mode here. A frontier model does the legwork of the review order
above - the statement audit against the cited paper, the duplication sweep,
building the branch when CI did not run, the linter census. Hold it to the
house grounding standard: every claim cites a file and line, and checkable
claims get compiled before they are asserted. Tooling for the legwork is
cataloged in TOOLING.md. What stays human: the design
judgment, the verdict, and the tone. If you are not a Lean expert, that is
fine - spend your judgment on the small definitional core where the modeling
choices live, not on the machine-checked derivation.

## Case index

- Statement audit: #58, #59. Doc-hypothesis blockers: #37, #39.
- Assumptions at the right layer: #37 (division-free weight first), #55
  (measure-level formulations), #61 (pointwise derivative).
- Constructive checks: the Dirac instance in #37, the uniform
  interior-optimum instance in #39, the tried-and-excluded sweep in #30.
- Unused-hypothesis sweep, restatements recompiled before asserting:
  #49 -> #53.
- Useful abstractions and transformation boundaries: #30. Downstream use
  through public imports: #35, #61.
- Duplication sweeps and bridge-over-coexistence: #55, #54, #57, #59.
- Pins moving with signatures: #53, #59; pins by named declaration: #56.
- Naming ruling: #45, implemented in #62.
- Witness policy: #47; meaningful theorem applications: #35, #39; delivered
  early in #59.
- Stack reviewed as a unit, systemic-once, local tip build where CI did not
  run: #54 over #55-#59.
- Verdict-first, decisions batched ("Two decisions so you do not have to
  guess"), merge plan at the end: the #54 comment.
- Design-first flow: #40 -> #61; off-GitHub decisions written back onto the
  issue: #40.
- Handing the fix: #15 (ready branch to cherry-pick).
