/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Statistics.EmpiricalQuantile
public import MathEconLib.Statistics.OrderStatistics

/-!
# Robustness of empirical quantiles

The empirical lower quantile at level `p` is the order statistic at the
one-based rank `⌈p * n⌉`. If at most `r` scores change by more than a tolerance,
moving the rank by `r` on either side gives bounds on the new quantile whenever
the shifted rank lies in the sample. For one-based rank `k`, the lower bound
applies when `r < k` and the upper bound applies when `k + r ≤ n`. The bounds
include tied scores.

Sven Benson (Svyable) proposed the rank bounds in
[PR #748](https://github.com/matheconlib/matheconlib/pull/748#pullrequestreview-6556175453).
-/

@[expose] public section

open scoped BigOperators

namespace MathEconLib.Statistics.Quantile

/-- The lower empirical quantile at level `p` is the order statistic with
one-based rank `⌈p * n⌉`, after any enumeration of the scores. -/
theorem empiricalCutoff_eq_orderStatistics {ι : Type*} [Fintype ι] {n : ℕ}
    (e : Fin n ≃ ι) (z : ι → ℝ) (k : Fin n) {p : ℝ}
    (hk : k.val + 1 = ⌈p * (n : ℝ)⌉₊) :
    empiricalCutoff z p = orderStatistics (z ∘ e) k := by
  classical
  have hcard : Fintype.card ι = n := by
    simpa using Fintype.card_congr e.symm
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  have hcross : {x | p ≤ empiricalCDF z x} = Set.Ici (orderStatistics (z ∘ e) k) := by
    ext x
    change p ≤ empiricalCDF z x ↔ orderStatistics (z ∘ e) k ≤ x
    rw [orderStatistics_le_iff, hk, Nat.ceil_le, empiricalCDF, hcard, le_div_iff₀ hn]
    rw [← Equiv.sum_comp e (fun i ↦ if z i ≤ x then (1 : ℝ) else 0)]
    simp only [Function.comp_apply, Finset.sum_boole]
  rw [empiricalCutoff, cutoff, hcross, csInf_Ici]

private theorem count_le_shifted_count_add_errors {n : ℕ} (z w : Fin n → ℝ) (x ε : ℝ) :
    (Finset.univ.filter (fun i ↦ z i ≤ x)).card ≤
      (Finset.univ.filter (fun i ↦ w i ≤ x + ε)).card +
        (Finset.univ.filter (fun i ↦ ε < |z i - w i|)).card := by
  classical
  let S := Finset.univ.filter (fun i ↦ w i ≤ x + ε)
  let B := Finset.univ.filter (fun i ↦ ε < |z i - w i|)
  have hsubset : Finset.univ.filter (fun i ↦ z i ≤ x) ⊆ S ∪ B := by
    intro i hi
    have hz := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_union]
    by_cases hb : ε < |z i - w i|
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    · have herror := (abs_le.mp (le_of_not_gt hb)).1
      exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  exact (Finset.card_le_card hsubset).trans (Finset.card_union_le S B)

/-- If at most `r` scores change by more than `ε`, the order statistic of
the new scores at `i` is at most the old one at `j` plus `ε` whenever
`j` is at least `r` ranks above `i`. -/
theorem orderStatistics_le_add_of_card_errors_le {n : ℕ} {z w : Fin n → ℝ}
    {i j : Fin n} {r : ℕ} {ε : ℝ}
    (herrors : (Finset.univ.filter (fun l ↦ ε < |z l - w l|)).card ≤ r)
    (hij : i.val + r ≤ j.val) :
    orderStatistics w i ≤ orderStatistics z j + ε := by
  rw [orderStatistics_le_iff]
  have hcount := (orderStatistics_le_iff z j (orderStatistics z j)).mp le_rfl
  have hshift := count_le_shifted_count_add_errors z w (orderStatistics z j) ε
  omega

/-- If at most `r` scores change by more than `ε`, the order statistic of
the new scores at `j` is at least the old one at `i` minus `ε` whenever
`i` is at least `r` ranks below `j`. -/
theorem sub_le_orderStatistics_of_card_errors_le {n : ℕ} {z w : Fin n → ℝ}
    {i j : Fin n} {r : ℕ} {ε : ℝ}
    (herrors : (Finset.univ.filter (fun l ↦ ε < |z l - w l|)).card ≤ r)
    (hij : i.val + r ≤ j.val) :
    orderStatistics z i - ε ≤ orderStatistics w j := by
  apply sub_le_iff_le_add.mpr
  apply orderStatistics_le_add_of_card_errors_le (r := r) ?_ hij
  rwa [show Finset.univ.filter (fun l ↦ ε < |w l - z l|) =
    Finset.univ.filter (fun l ↦ ε < |z l - w l|) by
      ext l
      rw [Finset.mem_filter, Finset.mem_filter, abs_sub_comm (w l) (z l)]]

end MathEconLib.Statistics.Quantile
