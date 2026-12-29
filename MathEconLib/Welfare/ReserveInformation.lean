/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Optimization.QuadraticKnapsack
public import MathEconLib.Probability.FinDist.Expect

/-!
# The value of information for a divisible public reserve

District i has exposure c i before a reserve is allocated. Sending c i − v i units
leaves residual exposure v i. A fixed reserve therefore fixes the total residual X.
For example, mobile pumps can be assigned before a storm or dispatched after a warning.
Given report s, the conditional expected loss in district i is η s i times (v i)².
The report changes the coefficients, while the feasible set is common to all reports.

Following the decision-value comparison of Blackwell (1953), *Equivalent Comparisons
of Experiments*, compare a fixed action with a report-dependent action. Here the
action set is continuous. The information fee is paid outside the physical reserve.

* `fee_iff` tests whether some contingent plan weakly beats every fixed plan after fees.
* `value_eq` splits the gain into squared reallocations and cap multiplier terms.
* `value_pos_iff` requires two positive-probability reports with different optimal plans.
-/

@[expose] public section

namespace MathEconLib.Welfare.ReserveInformation

open MathEconLib.Probability QuadraticKnapsack

variable {S I : Type*} [Fintype S] [Fintype I]
  (d : FinDist S) (η : S → I → ℝ)

/-- Conditional loss coefficients averaged before seeing the report. -/
noncomputable def meanWeight (i : I) : ℝ := d.expect fun s => η s i

/-- Expected savings from replacing a fixed residual vector with a contingent one. -/
noncomputable def savings (v : I → ℝ) (w : S → I → ℝ) : ℝ :=
  cost (meanWeight d η) v - d.expect (fun s => cost (η s) (w s))

/-- Averaging coefficients gives the exact objective for a committed allocation. -/
theorem cost_meanWeight (v : I → ℝ) :
    cost (meanWeight d η) v = d.expect (fun s => cost (η s) v) := by
  simp only [cost, meanWeight, FinDist.expect_eq_sum, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

variable {d η} {c v : I → ℝ} {w : S → I → ℝ} {X : ℝ}

/-- With positive coefficients, nonnegative exposures and `0 ≤ X ≤ ∑ i, c i`, both benchmarks
are attained. The contingent plan is optimal even on null reports, although its expected cost
does not depend on those choices. -/
theorem exists_optima (d : FinDist S) (hη : ∀ s i, 0 < η s i) (hc : ∀ i, 0 ≤ c i)
    (h₀ : 0 ≤ X) (hX : X ≤ ∑ i, c i) :
    ∃ (v : I → ℝ) (w : S → I → ℝ), IsOptimal (meanWeight d η) c X v ∧
      ∀ s, IsOptimal (η s) c X (w s) := by
  have hm (i : I) : 0 < meanWeight d η i := by
    obtain ⟨s, hs⟩ := d.exists_pmf_pos
    simp only [meanWeight, FinDist.expect_eq_sum, smul_eq_mul]
    exact Finset.sum_pos' (fun t _ => mul_nonneg (d.nonneg t) (hη t i).le)
      ⟨s, Finset.mem_univ _, mul_pos hs (hη s i)⟩
  obtain ⟨v, hv⟩ := (existsUnique_isOptimal hm hc h₀ hX).exists
  have hw (s : S) := (existsUnique_isOptimal (hη s) hc h₀ hX).exists
  exact ⟨v, fun s => (hw s).choose, hv, fun s => (hw s).choose_spec⟩

/-- A feasible contingent plan weakly beats every commitment after paying the fee
exactly up to the difference between the two optimal expected losses. -/
theorem fee_iff (hv : IsOptimal (meanWeight d η) c X v)
    (hw : ∀ s, IsOptimal (η s) c X (w s)) (fee : ℝ) :
    (∃ u : S → I → ℝ, (∀ s, IsFeasible c X (u s)) ∧
      ∀ z, IsFeasible c X z →
        fee + d.expect (fun s => cost (η s) (u s)) ≤ d.expect (fun s => cost (η s) z)) ↔
      fee ≤ savings d η v w := by
  rw [savings, le_sub_iff_add_le, cost_meanWeight]
  constructor
  · rintro ⟨u, hu, h⟩
    exact (add_le_add le_rfl (d.expect_mono _ _ fun s => (hw s).cost_le (hu s))).trans
      (h v hv.1)
  · intro h
    refine ⟨w, fun s => (hw s).1, fun z hz => h.trans ?_⟩
    rw [← cost_meanWeight, ← cost_meanWeight]
    exact hv.cost_le hz

/-- For arbitrary feasible plans and any `μ`, the exact savings split into squared reallocations
and a multiplier term. For the value of information, take an optimal commitment
and an optimal response to each report. Arbitrary feasible plans compare only their own costs. -/
theorem value_eq (d : FinDist S) (η : S → I → ℝ) (hv : IsFeasible c X v)
    (hw : ∀ s, IsFeasible c X (w s)) (μ : S → ℝ) :
    savings d η v w = d.expect (fun s =>
      (∑ i, η s i * (v i - w s i) ^ 2) +
        2 * ∑ i, (μ s - η s i * w s i) * (w s i - v i)) := by
  rw [savings, cost_meanWeight, ← FinDist.expect_sub]
  exact congrArg d.expect (funext fun s =>
    cost_sub_cost_eq (η s) (w s) v (μ s) (hv.2.2.trans (hw s).2.2.symm))

/-- With positive coefficients and optimal contingent dispatch, the squared reallocation term
alone is a lower bound on savings against any feasible commitment. -/
theorem reallocation_le_savings (d : FinDist S) (hη : ∀ s i, 0 < η s i)
    (hv : IsFeasible c X v) (hw : ∀ s, IsOptimal (η s) c X (w s)) :
    d.expect (fun s => ∑ i, η s i * (v i - w s i) ^ 2) ≤ savings d η v w := by
  rw [savings, cost_meanWeight, ← FinDist.expect_sub]
  apply d.expect_mono
  intro s
  have hc (i : I) := (hv.1 i).trans (hv.2.1 i)
  obtain ⟨μ, _, hsum, he⟩ := (isOptimal_iff (hη s) hc).mp (hw s)
  rw [he]
  exact sum_sq_le_cost_sub (hη s) hv.2.1 (hv.2.2.trans hsum.symm)

/-- With positive coefficients, information has strictly positive value precisely when two reports
of positive probability call for different optimal residual allocations. A change in the
absolute size of expected losses need not change the optimal allocation. -/
theorem value_pos_iff (hη : ∀ s i, 0 < η s i)
    (hv : IsOptimal (meanWeight d η) c X v) (hw : ∀ s, IsOptimal (η s) c X (w s)) :
    0 < savings d η v w ↔ ∃ s t, 0 < d.pmf s ∧ 0 < d.pmf t ∧ w s ≠ w t := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := d.exists_pmf_pos
    by_contra hn
    have he : d.expect (fun t => cost (η t) (w s)) ≤ d.expect (fun t => cost (η t) (w t)) := by
      apply d.expect_mono_of_support
      intro t ht
      have heq : w s = w t := by
        by_contra hne
        exact hn ⟨s, t, hs, (Finset.mem_filter.mp ht).2, hne⟩
      rw [heq]
    rw [← cost_meanWeight] at he
    exact (not_lt_of_ge ((hv.cost_le (hw s).1).trans he)) (sub_pos.mp h)
  · rintro ⟨s, t, hs, ht, hne⟩
    have hex : ∃ r, 0 < d.pmf r ∧ v ≠ w r := by
      by_cases h : v = w s
      · exact ⟨t, ht, fun he => hne (h.symm.trans he)⟩
      · exact ⟨s, hs, h⟩
    obtain ⟨r, hr, hdiff⟩ := hex
    have hc (i : I) := (hv.1.1 i).trans (hv.1.2.1 i)
    obtain ⟨μ, _, hsum, he⟩ := (isOptimal_iff (hη r) hc).mp (hw r)
    have hlt : cost (η r) (w r) < cost (η r) v := by
      rw [he] at hdiff ⊢
      exact cost_clipped_lt (hη r) hv.1.2.1 (hv.1.2.2.trans hsum.symm) hdiff
    rw [savings, cost_meanWeight, ← FinDist.expect_sub, FinDist.expect_eq_sum]
    simp only [smul_eq_mul]
    exact Finset.sum_pos'
      (fun a _ => mul_nonneg (d.nonneg a) (sub_nonneg.mpr ((hw a).cost_le hv.1)))
      ⟨r, Finset.mem_univ _, mul_pos hr (sub_pos.mpr hlt)⟩

end MathEconLib.Welfare.ReserveInformation
