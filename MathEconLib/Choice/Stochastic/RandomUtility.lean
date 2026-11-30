/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.Rankings
public import MathEconLib.Choice.Stochastic.Scores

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
commit `e6078b9b11af9010386207890fb79b792617e65e`.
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

omit [Nonempty X] [Fintype X] in
theorem raw_isChoiceRule (p : FullRule X) : Falmagne.IsChoiceRule (raw p) :=
  ⟨raw_nonneg p, fun _ _ hx => raw_of_not_mem p hx, raw_sum p⟩

/-- A normalized rule is a common lottery over all strict rankings exactly when
every signed, observable Block–Marschak coefficient is nonnegative. -/
theorem fullMenu_iff_blockMarschak (p : FullRule X) :
    IsCommonMixture (Ranking.choose (X := X)) p ↔
      ∀ x A, x ∈ A → 0 ≤ Falmagne.blockMarschak (raw p) x A :=
  (Ranking.randomUtility_iff_commonMixture p).symm.trans
    (Falmagne.falmagne_blockMarschak (raw_isChoiceRule p))

/-- Partial data can be explained by rankings exactly when the missing menu
probabilities admit one normalized, Block–Marschak-nonnegative completion. -/
theorem partialMenu_iff_blockMarschak_completion (D : Set (Menu X)) (p : Rule D) :
    IsCommonMixture (Ranking.choose (X := X)) p ↔
      ∃ q : FullRule X, (∀ x A, x ∈ A → 0 ≤ Falmagne.blockMarschak (raw q) x A) ∧
        restrict (Set.subset_univ D) q = p := by
  rw [commonMixture_iff_full_extension]
  simp only [fullMenu_iff_blockMarschak]

open scoped Classical in
omit [Nonempty X] in
/-- A directly observable alternative to solving for the unobserved menus:
in any scoring system, the expected data score cannot beat every strict ranking. -/
theorem partialMenu_iff_scores (D : Set (Menu X)) (p : Rule D) :
    IsCommonMixture (Ranking.choose (X := X)) p ↔
      ∀ w : Scores.Coordinate D → ℝ,
        FiniteMixture.dot w (Scores.vector p) ≤
          FiniteMixture.supportValue (Scores.vertex (D := D) Ranking.choose) w :=
  Scores.commonMixture_iff_scores _ p

omit [Nonempty X] in
/-- Under a shared ranking law, a coefficient is the mass of the rankings for
which exactly the alternatives in A are weakly below x. -/
theorem coefficient_eq_lowerContour_mass {p : FullRule X} {w : Falmagne.RankingLaw X}
    (hw : Falmagne.IsRankingLaw w) (hp : Falmagne.Represents w (raw p))
    {x : X} {A : Finset X} (hx : x ∈ A) :
    Falmagne.blockMarschak (raw p) x A = Falmagne.lawFlow w x A :=
  Falmagne.mobius_eq_lawFlow hw.2.1 hp x A hx

end MathEconLib.Choice.Stochastic.RandomUtility
