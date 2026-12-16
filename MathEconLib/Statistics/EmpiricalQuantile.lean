/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Empirical lower quantiles

Each observation has the same weight. Dependence, ties, and atoms are allowed.
The two useful orders are pointwise domination of the sample and a bound on the
mass strictly below a proposed cutoff.
-/

@[expose] public section

namespace MathEconLib.Statistics.Quantile

/-- The lower quantile of an estimated distribution function. -/
noncomputable def cutoff (G : ℝ → ℝ) (p : ℝ) : ℝ := sInf {x | p ≤ G x}

/-- Monotonicity and a nonempty crossing set give the lower bracket. -/
theorem le_cutoff {G : ℝ → ℝ} {p a : ℝ} (hG : Monotone G)
    (hne : {x | p ≤ G x}.Nonempty) (ha : G a < p) : a ≤ cutoff G p := by
  apply le_csInf hne
  intro x hx
  by_contra h
  have := hG (le_of_not_ge h)
  exact (not_le_of_gt ha) (le_trans hx this)

/-- A crossing point bounds the lower quantile from above. -/
theorem cutoff_le {G : ℝ → ℝ} {p b : ℝ}
    (hbd : BddBelow {x | p ≤ G x}) (hb : p ≤ G b) : cutoff G p ≤ b :=
  csInf_le hbd hb

/-- The empirical CDF of a finite family of subsample statistics. The indices
may represent all subsets or any selected finite collection of subsamples. -/
noncomputable def empiricalCDF {ι : Type*} [Fintype ι] (z : ι → ℝ) (x : ℝ) : ℝ :=
  (∑ i, if z i ≤ x then (1 : ℝ) else 0) / Fintype.card ι

/-- The empirical subsampling CDF is monotone without any independence premise. -/
theorem empiricalCDF_monotone {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    Monotone (empiricalCDF z) := by
  classical
  intro x y hxy
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hx hy
  · exact le_rfl
  · exact False.elim (hy (hx.trans hxy))
  · exact zero_le_one
  · exact le_rfl

/-- A nonempty finite empirical CDF crosses every probability level at most one. -/
theorem empiricalCDF_crossing_nonempty {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℝ) {p : ℝ} (hp : p ≤ 1) :
    {x | p ≤ empiricalCDF z x}.Nonempty := by
  classical
  obtain ⟨u, hu⟩ := (Set.finite_range z).bddAbove
  refine ⟨u, ?_⟩
  have hz : ∀ i, z i ≤ u := fun i => hu (Set.mem_range_self i)
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simpa [empiricalCDF, hz, hcard] using hp

/-- A positive empirical probability requires the threshold to exceed or
equal every common lower bound on the observations. -/
theorem le_of_le_empiricalCDF {ι : Type*} [Fintype ι] {z : ι → ℝ} {l p x : ℝ}
    (hl : ∀ i, l ≤ z i) (hp : 0 < p) (hx : p ≤ empiricalCDF z x) : l ≤ x := by
  by_contra h
  have hz : ∀ i, ¬ z i ≤ x := fun i hi => h ((hl i).trans hi)
  have hzero : empiricalCDF z x = 0 := by simp [empiricalCDF, hz]
  exact (not_le_of_gt hp) (hzero ▸ hx)

/-- Every common lower bound on the scores also bounds their lower quantile. -/
theorem le_empirical_cutoff {ι : Type*} [Fintype ι] [Nonempty ι] {z : ι → ℝ} {l p : ℝ}
    (hl : ∀ i, l ≤ z i) (hp : 0 < p) (hp1 : p ≤ 1) :
    l ≤ cutoff (empiricalCDF z) p :=
  le_csInf (empiricalCDF_crossing_nonempty z hp1)
    (fun _ hx => le_of_le_empiricalCDF hl hp hx)

/-- Positive probability levels prevent a finite empirical quantile escaping
below all the observed subsample statistics. -/
theorem empiricalCDF_crossing_bddBelow {ι : Type*} [Fintype ι]
    (z : ι → ℝ) {p : ℝ} (hp : 0 < p) :
    BddBelow {x | p ≤ empiricalCDF z x} := by
  obtain ⟨l, hl⟩ := (Set.finite_range z).bddBelow
  exact ⟨l, fun _ hx => le_of_le_empiricalCDF (fun j => hl (Set.mem_range_self j)) hp hx⟩

variable {ι : Type*} [Fintype ι]

/-- The empirical mass strictly below a threshold, excluding ties. -/
noncomputable def below (z : ι → ℝ) (c : ℝ) : ℝ :=
  (∑ i, if z i < c then (1 : ℝ) else 0) / Fintype.card ι

/-- The lower empirical quantile, with the weak crossing convention. -/
noncomputable def empiricalCutoff (z : ι → ℝ) (p : ℝ) : ℝ :=
  cutoff (empiricalCDF z) p

/-- Moving any of the observations upward can only decrease the CDF. -/
theorem empiricalCDF_anti {z w : ι → ℝ} (h : ∀ i, z i ≤ w i) (x : ℝ) :
    empiricalCDF w x ≤ empiricalCDF z x := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hw hz
  · exact le_rfl
  · exact (hz ((h i).trans hw)).elim
  · exact zero_le_one
  · exact le_rfl

/-- Monotonicity of the empirical cutoff holds pathwise, even with ties. -/
theorem empiricalCutoff_mono [Nonempty ι] {z w : ι → ℝ} {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (h : ∀ i, z i ≤ w i) :
    empiricalCutoff z p ≤ empiricalCutoff w p := by
  apply le_csInf (empiricalCDF_crossing_nonempty w hp1)
  intro x hx
  exact cutoff_le (empiricalCDF_crossing_bddBelow z hp)
    (le_trans hx (empiricalCDF_anti h x))

/-- A small strict lower tail suffices. In particular, a large atom at the
threshold itself does not force the empirical quantile below the threshold. -/
theorem le_empiricalCutoff_of_below [Nonempty ι] {z : ι → ℝ} {c p : ℝ}
    (hp1 : p ≤ 1) (h : below z c < p) :
    c ≤ empiricalCutoff z p := by
  apply le_csInf (empiricalCDF_crossing_nonempty z hp1)
  intro x hx
  by_contra! hxc
  apply (not_le_of_gt h)
  refine le_trans hx ?_
  change empiricalCDF z x ≤ below z c
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hi hj
  · exact le_rfl
  · exact (hj (hi.trans_lt hxc)).elim
  · exact zero_le_one
  · exact le_rfl

end MathEconLib.Statistics.Quantile
