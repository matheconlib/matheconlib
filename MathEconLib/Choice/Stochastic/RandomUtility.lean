/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.FalmagneAdapter
public import MathEconLib.Choice.Stochastic.RankingScores

/-!
# Block–Marschak inequalities for MathEconLib finite lotteries

The full-domain sufficiency argument comes from the Falmagne formalization by
Arthur Freitas Ramos, David Barros Hulak and Ruy Jose Guerra Barretto de Queiroz.
The application here expresses their theorem for a menu-indexed family of
MathEconLib lotteries, and gives its exact projection onto observed menus.

## References and provenance

Menu-indexed adapter developed by Victor H. Aguiar for MathEconLib.

The ranking-law and Block–Marschak results are imported from the Apache-2.0
formalization by Arthur Freitas Ramos, David Barros Hulak, and
Ruy Jose Guerra Barretto de Queiroz,
[Falmagne–Block–Marschak Lean](https://github.com/Arthur742Ramos/falmagne-block-marschak-lean),
based on upstream commit `e6078b9b11af9010386207890fb79b792617e65e`.
Lake uses the [Lean 4.36 port](https://github.com/vaguiarl/falmagne-block-marschak-lean/tree/841db4ad57a9c9235f85fcc0e5e548a337c66496).
Their declarations remain in the `Falmagne` namespace.

Jean-Claude Falmagne (1978), *A Representation Theorem for Finite Random Scale
Systems*, Journal of Mathematical Psychology **18**(1), 52–72.
[DOI: 10.1016/0022-2496(78)90048-2](https://doi.org/10.1016/0022-2496(78)90048-2).
-/

@[expose] public section

set_option autoImplicit false

open MathEconLib.Probability

namespace MathEconLib.Choice.Stochastic.RandomUtility

open Menus FullMenus

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

/-- Partial data admit one ranking lottery exactly when one normalized completion
matches all observations and has nonnegative Block–Marschak coefficients for
every menu `A` and every alternative `x ∈ A`. -/
theorem partialMenu_iff_blockMarschak_completion (D : Set (Menu X)) (p : Rule D) :
    IsCommonMixture (Ranking.choose (X := X)) p ↔
      ∃ q : FullRule X, (∀ x A, x ∈ A → 0 ≤ Falmagne.blockMarschak (probOfFinset q) x A) ∧
        restrict (Set.subset_univ D) q = p := by
  rw [commonMixture_iff_full_extension]
  simp only [fullMenu_iff_blockMarschak]

end MathEconLib.Choice.Stochastic.RandomUtility
