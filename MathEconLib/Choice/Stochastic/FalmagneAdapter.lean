/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.FullMenus
public import MathEconLib.Choice.Stochastic.Rankings
public import EconomicsNextProof.Falmagne

/-!
# Adapting the Falmagne theorem to menu-indexed lotteries

A finite distribution on strict rankings induces a finitely supported law on lists.
Converting between these laws transfers the full-domain Block–Marschak theorem
to normalized menu-indexed choice rules.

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

open BigOperators MathEconLib.Probability
namespace MathEconLib.Choice.Stochastic.Ranking
variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma contour_choice (r : Order X) (A : Menus.Menu X) :
    A.val ⊆ Falmagne.lowerContour r.val (choose r A) :=
  (Falmagne.lowerContour_subset_iff r.property).mpr (choose_spec r A)

lemma rankingChoice_choose (r : Order X) (A : Menus.Menu X) (x : ↥A.val) :
    Falmagne.rankingChoice r.val A.val x = (FinDist.pure (choose r A)).pmf x := by
  classical
  by_cases h : choose r A = x
  · subst x
    rw [Falmagne.rankingChoice, ite_eq_left ⟨(choose r A).property, contour_choice r A⟩,
      FinDist.pure_pmf_self]
  · have hn : ¬ ((x : X) ∈ A.val ∧ A.val ⊆ Falmagne.lowerContour r.val x) := by
      intro hx
      exact h (Subtype.ext (Falmagne.chosen_unique r.property
        ⟨(choose r A).property, contour_choice r A⟩ hx))
    rw [Falmagne.rankingChoice, ite_eq_right hn, FinDist.pure_pmf_of_ne h]

/-- Embed a finite distribution on rankings as a finitely supported law on lists. -/
noncomputable def toLaw (d : FinDist (Order X)) : Falmagne.RankingLaw X :=
  (Finsupp.equivFunOnFinite.symm d.pmf).embDomain (Function.Embedding.subtype _)

lemma toLaw_apply (d : FinDist (Order X)) (r : Order X) : toLaw d r.val = d.pmf r := by
  exact Finsupp.embDomain_apply_self
    (Function.Embedding.subtype (fun l : List X => l.Nodup ∧ l.toFinset = Finset.univ))
    (Finsupp.equivFunOnFinite.symm d.pmf) r

lemma toLaw_sum (d : FinDist (Order X)) (g : List X → ℝ) :
    (toLaw d).sum (fun l a => a * g l) = ∑ r, d.pmf r * g r.val := by
  rw [toLaw, Finsupp.sum_embDomain, Finsupp.sum_fintype]
  · rfl
  · intro r; simp

lemma toLaw_valid (d : FinDist (Order X)) : Falmagne.IsRankingLaw (toLaw d) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro l
    by_cases h : l.Nodup ∧ l.toFinset = Finset.univ
    · rw [toLaw_apply d ⟨l, h⟩]
      exact d.nonneg ⟨l, h⟩
    · have hr : l ∉ Set.range (Function.Embedding.subtype
        (fun l : List X => l.Nodup ∧ l.toFinset = Finset.univ)) := by
        simpa using h
      rw [toLaw, Finsupp.embDomain_of_notMem_range _ _ _ hr]
  · intro l hl
    by_contra h
    have hr : l ∉ Set.range (Function.Embedding.subtype
        (fun l : List X => l.Nodup ∧ l.toFinset = Finset.univ)) := by
      simpa [Falmagne.IsRanking] using h
    have hz : toLaw d l = 0 := Finsupp.embDomain_of_notMem_range _ _ _ hr
    exact (Finsupp.mem_support_iff.mp hl) hz
  · simpa using (toLaw_sum d (fun _ => 1)).trans (by simp)

lemma law_sum (w : Falmagne.RankingLaw X) (hw : Falmagne.IsRankingLaw w)
    (g : List X → ℝ) : w.sum (fun l a => a * g l) = ∑ r : Order X, w r.val * g r.val := by
  let e : Order X ↪ List X := Function.Embedding.subtype _
  have he : ↑w.support ⊆ Set.range e := by
    intro l hl
    exact ⟨⟨l, hw.2.1 l hl⟩, rfl⟩
  conv_lhs => rw [← Finsupp.embDomain_comapDomain (f := e) he]
  rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by intro r; simp)]
  rfl

/-- Convert a normalized law supported on rankings to a finite distribution on rankings. -/
noncomputable def ofLaw (w : Falmagne.RankingLaw X) (hw : Falmagne.IsRankingLaw w) :
    FinDist (Order X) :=
  ⟨fun r => w r.val, fun r => hw.1 r.val, by
    simpa using (law_sum w hw (fun _ => 1)).symm.trans (by simpa using hw.2.2)⟩

theorem randomUtility_iff_commonMixture (p : FullMenus.FullRule X) :
    Falmagne.RandomUtilityRepresentable (FullMenus.probOfFinset p) ↔
      Menus.IsCommonMixture (choose (X := X)) p := by
  classical
  constructor
  · rintro ⟨w, hw, hp⟩
    refine ⟨ofLaw w hw, ?_⟩
    funext A
    apply Subtype.ext
    funext x
    have h := hp A.val.val x.val
    rw [FullMenus.probOfFinset_of_mem p x.property, law_sum w hw] at h
    change (p A).pmf x = (Menus.mixedRule Set.univ choose (ofLaw w hw) A).pmf x
    simp only [Menus.mixedRule, FinDist.finMixture_pmf]
    rw [h]
    apply Finset.sum_congr rfl
    intro r _
    rw [rankingChoice_choose r A.val x]
    by_cases he : choose r A.val = x <;> simp [he, ofLaw]; rfl
  · rintro ⟨d, rfl⟩
    refine ⟨toLaw d, toLaw_valid d, ?_⟩
    intro A x
    rw [toLaw_sum]
    by_cases hx : x ∈ A
    · rw [FullMenus.probOfFinset_of_mem _ hx]
      simp only [Menus.mixedRule, FinDist.finMixture_pmf]
      apply Finset.sum_congr rfl
      intro r _
      rw [rankingChoice_choose r ⟨A, ⟨x, hx⟩⟩ ⟨x, hx⟩]
      by_cases he : choose r ⟨A, ⟨x, hx⟩⟩ = ⟨x, hx⟩ <;> simp [he]
    · rw [FullMenus.probOfFinset_of_not_mem _ hx]
      simp [Falmagne.rankingChoice_eq_zero_of_not_mem hx]

end MathEconLib.Choice.Stochastic.Ranking

namespace MathEconLib.Choice.Stochastic.RandomUtility

open Menus FullMenus

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

omit [Nonempty X] [Fintype X] in
theorem probOfFinset_isChoiceRule (p : FullRule X) : Falmagne.IsChoiceRule (probOfFinset p) :=
  ⟨probOfFinset_nonneg p, fun _ _ hx => probOfFinset_of_not_mem p hx, probOfFinset_sum p⟩

/-- A normalized full-menu rule admits one lottery over strict rankings exactly
when the Block–Marschak coefficient is nonnegative for every menu `A` and every
alternative `x ∈ A`. The test places no sign restriction on off-menu coefficients. -/
theorem fullMenu_iff_blockMarschak (p : FullRule X) :
    IsCommonMixture (Ranking.choose (X := X)) p ↔
      ∀ x A, x ∈ A → 0 ≤ Falmagne.blockMarschak (probOfFinset p) x A :=
  (Ranking.randomUtility_iff_commonMixture p).symm.trans
    (Falmagne.falmagne_blockMarschak (probOfFinset_isChoiceRule p))

omit [Nonempty X] in
/-- Under a shared ranking law, a coefficient is the mass of the rankings for
which exactly the alternatives in A are weakly below x. -/
theorem coefficient_eq_lowerContour_mass {p : FullRule X} {w : Falmagne.RankingLaw X}
    (hw : Falmagne.IsRankingLaw w) (hp : Falmagne.Represents w (probOfFinset p))
    {x : X} {A : Finset X} (hx : x ∈ A) :
    Falmagne.blockMarschak (probOfFinset p) x A = Falmagne.lawFlow w x A :=
  Falmagne.mobius_eq_lawFlow hw.2.1 hp x A hx


end MathEconLib.Choice.Stochastic.RandomUtility
