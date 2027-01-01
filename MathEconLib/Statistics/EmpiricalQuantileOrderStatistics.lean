/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Statistics.EmpiricalQuantile
public import MathEconLib.Statistics.OrderStatistics

/-!
# Empirical cutoffs at rank fractions

On a nonempty finite score vector, the lower empirical cutoff at a rank
fraction equals the order statistic at that rank, including when scores tie.
-/

public section

namespace MathEconLib.Statistics.Quantile

/-- For the zero-based index `k`, the empirical cutoff at level `(k + 1) / n`
is the `(k + 1)`-st smallest score. -/
theorem empiricalCutoff_eq_orderStatistics {n : ℕ} (z : Fin n → ℝ) (k : Fin n) :
    empiricalCutoff z ((↑(k.val + 1) : ℝ) / (n : ℝ)) = orderStatistics z k := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  have hcross (x : ℝ) : (↑(k.val + 1) : ℝ) / (n : ℝ) ≤ empiricalCDF z x ↔
      orderStatistics z k ≤ x := by
    unfold empiricalCDF
    rw [Fintype.card_fin, div_le_div_iff_of_pos_right hn, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one, orderStatistics_le_iff]
    exact_mod_cast Iff.rfl
  unfold empiricalCutoff cutoff
  rw [show {x : ℝ | (↑(k.val + 1) : ℝ) / (n : ℝ) ≤ empiricalCDF z x} =
    Set.Ici (orderStatistics z k) from Set.ext hcross]
  exact csInf_Ici

end MathEconLib.Statistics.Quantile
