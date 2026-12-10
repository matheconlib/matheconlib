---
name: Design proposal
about: Discuss a proposed mathematical or economic contribution, or a library design change.
labels: design
---

## Proposal overview

<!--
What would you like to add or change? Name the main definitions, results, or modules involved.
If the proposal is part of a roadmap, link to the relevant item or section.
Link related issues or discussions.
-->

## Mathematical and economic specification

<!--
State the main definitions and results, their assumptions, and their intended
interpretation. For an economic model, describe the setting and the conventions
that affect the conclusions.

Follow the [design principles](https://github.com/matheconlib/matheconlib/blob/main/DESIGN.md#design-principles)
and, where applicable, the [modeling guidelines](https://github.com/matheconlib/matheconlib/blob/main/DESIGN.md#design-principles-for-economic-models).
-->

## Foundations

<!--
We expect new contributions to build on existing MathEconLib infrastructure
wherever it fits. Name or link the MathEconLib or Mathlib definitions, theorems,
or interfaces you plan to use or extend. If you propose a new shared abstraction,
identify the closest existing API and explain what the new abstraction adds.
-->

## Proposed Lean interface

<!--
Sketch the main definitions and theorem statements. Identify the public API and
explain any new imports between layers. Name any existing declarations, callers,
or stability pins the proposal affects, and identify new declarations to pin.
-->

## Examples and applications (optional)

<!--
If useful, sketch an example and the conclusion it illustrates. If a broader
result would serve another concrete use, explain how this result would follow.
Name any existing result the proposed API could simplify and sketch how.
-->

## Prior work and citations

<!--
Cite the closest sources and give the exact theorem or section when available.
Note any adaptations to assumptions or scope, and credit any Lean formalization
you adapt. Follow the [citation guidance](https://github.com/matheconlib/matheconlib/blob/main/CONTRIBUTING.md#citing-sources).
-->

## Novelty claims

<!--
If you are contributing original results that are not in the prior literature, state this
here (see the [review guidance](https://github.com/matheconlib/matheconlib/blob/main/docs/REVIEWING.md#the-review-order)).
If your proposal includes a novelty claim, add the `novelty claim` label after
opening the issue by posting `+novelty-claim` as a standalone comment. Post
`-novelty-claim` on its own to remove it.
Please include extensions of existing results, even if the result is not large enough
for a standalone paper.
-->

## Alternatives and decisions (optional)

<!--
What alternatives did you consider? What trade-offs or open questions should
reviewers resolve before implementation?
-->

## JEL codes

<!--
List any relevant JEL codes. After opening the issue, post a standalone comment
such as `+jel:D44` for each code. [AEA JEL classification](https://www.aeaweb.org/econlit/jelCodes.php?view=jel)

You can also add arXiv or MSC codes with `+arxiv:econ.TH` or `+msc:91B26`.
-->

## Implementation

- [ ] I plan to implement this design in MathEconLib.
- [ ] This issue is up for grabs. I’d like someone else to implement it.

If you plan to implement it and have a **target date or rough timeframe**, add
it here. A non-binding estimate helps us coordinate.
