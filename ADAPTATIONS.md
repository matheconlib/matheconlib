# Adaptations from other Lean libraries

If your pull request adapts code from another Lean library, follow the
[contributor guidance](CONTRIBUTING.md#adapting-other-lean-formalizations)
and add a short entry here crediting the original formalization.

Include the following information.

- **Original formalization.** Name the upstream library and the original
  formalizers. Link to the relevant upstream declarations at a pinned commit.
- **Reuse permission.** Link to the license that applies to the specific
  material at that revision or record other permission from someone
  authorized to grant it.
- **Required attribution and notices.** Identify where the required
  attribution, license, and notices appear, including any required notices
  of changes.
- **MathEconLib adaptation.** Name the contributors and link to the pull
  request that contains the adaptation. Give the Lean declaration names when
  available. If the adaptation has merged, you can also add commit-pinned
  source links to those declarations.
- **Scope.** Summarize what was reused and what changed, including significant
  changes to theorem statements, assumptions, notation or names, proofs,
  dependencies, or the toolchain.
- **Coordination.** Link to a relevant design issue or other public record of
  coordination, and note any additional credit agreed with upstream authors.

## Worked example for a finite-state Bellman operator

- **Original formalization.** Robert Kirkby, LeanEconomics, at
  `75806a31efa5`.
  [`Blackwell.contractingWith`](https://github.com/LeanEconomics/LeanEconomics/blob/75806a31efa54219defb2a5f3ad154f54ec7784a/LeanEconomics/DynamicProgramming/Blackwell.lean#L112),
  [`Blackwell.norm_iterate_sub_valueFunction_le`](https://github.com/LeanEconomics/LeanEconomics/blob/75806a31efa54219defb2a5f3ad154f54ec7784a/LeanEconomics/DynamicProgramming/Blackwell.lean#L140),
  [`DynamicProgram.blackwell`](https://github.com/LeanEconomics/LeanEconomics/blob/75806a31efa54219defb2a5f3ad154f54ec7784a/LeanEconomics/DynamicProgramming/Bellman.lean#L153),
  [`DynamicProgram.exists_optimal_action`](https://github.com/LeanEconomics/LeanEconomics/blob/75806a31efa54219defb2a5f3ad154f54ec7784a/LeanEconomics/DynamicProgramming/Bellman.lean#L180),
  [`DynamicProgram.bellman_valueFunction`](https://github.com/LeanEconomics/LeanEconomics/blob/75806a31efa54219defb2a5f3ad154f54ec7784a/LeanEconomics/DynamicProgramming/Bellman.lean#L270).
- **Reuse permission.** Both upstream files identify
  [Apache-2.0 at the pinned revision](https://github.com/LeanEconomics/LeanEconomics/blob/75806a31efa54219defb2a5f3ad154f54ec7784a/LICENSE).
- **Required attribution and notices.** The
  [merged file header](https://github.com/matheconlib/matheconlib/blob/f26d9352463393c3b51fe5f30f4847acbda172d8/MathEconLib/DynamicProgramming/Bellman.lean#L1-L5)
  names Robert Kirkby and Sven Benson in the copyright and `Authors` lines
  and identifies the Apache 2.0 license.
- **MathEconLib adaptation.** Sven Benson’s [PR #463](https://github.com/matheconlib/matheconlib/pull/463)
  merged at `f26d9352`. The results include
  [`FiniteDecisionProblem.bellman_contractingWith`](https://github.com/matheconlib/matheconlib/blob/f26d9352463393c3b51fe5f30f4847acbda172d8/MathEconLib/DynamicProgramming/Bellman.lean#L133-L136),
  [`FiniteDecisionProblem.bellman_valueFunction`](https://github.com/matheconlib/matheconlib/blob/f26d9352463393c3b51fe5f30f4847acbda172d8/MathEconLib/DynamicProgramming/Bellman.lean#L142-L144), and
  [`FiniteDecisionProblem.norm_iterate_sub_valueFunction_le`](https://github.com/matheconlib/matheconlib/blob/f26d9352463393c3b51fe5f30f4847acbda172d8/MathEconLib/DynamicProgramming/Bellman.lean#L157-L162).
- **Scope.** The upstream development uses bounded continuous value functions
  and nonempty compact feasible sets with a hemicontinuous correspondence.
  The PR specializes the results to finite states and nonempty finite menus.
  It uses MathEconLib’s choice API for attainment and Mathlib’s sup norm and
  `ContractingWith` API for the fixed point and iteration bounds.
- **Coordination.** [The public coordination record](https://github.com/matheconlib/matheconlib/issues/447#issuecomment-7464952146)
  records Kirkby’s agreement to adaptations with attribution.
  [The design discussion](https://github.com/matheconlib/matheconlib/issues/459#issuecomment-7464956816) records the scope of #463.
