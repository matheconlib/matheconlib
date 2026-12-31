/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Ring

/-!
# Stationary energy and identification of potential differences

Two value functions can price the same reward without differing by a global constant.
Nevertheless their changes agree on each transition with positive stationary flow.
This makes the one-step innovations used in variance calculations independent of the
choice of Poisson solution. Neither reversibility nor full support is needed.

## Main statements

* `FinDist.stationary_energy`: the mean squared change equals twice the mean
  product of the current value and its expected decrease.
* `FinDist.eq_on_stationary_edges_of_harmonic`: harmonic values are constant along
  transitions with positive stationary flow.
* `FinDist.poisson_increment_eq`: potential changes agree on those transitions.
* `FinDist.poisson_variance_eq`: the stationary innovation variance is well defined.
-/

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] {μ : FinDist α} {P : α → FinDist α}

public section

/-- The stationary energy identity for a possibly nonreversible transition. -/
theorem stationary_energy (hμ : finMixture μ P = μ) (v : α → ℝ) :
    μ.expect (fun i ↦ (P i).expect fun j ↦ (v j - v i) ^ 2) =
      2 * μ.expect (fun i ↦ v i * (v i - (P i).expect v)) := by
  have hs : μ.expect (fun i ↦ (P i).expect fun j ↦ v j ^ 2) =
      μ.expect (fun i ↦ v i ^ 2) := by rw [← expect_finMixture, hμ]
  have step (i : α) : (P i).expect (fun j ↦ (v j - v i) ^ 2) =
      (P i).expect (fun j ↦ v j ^ 2) - v i ^ 2 + 2 * (v i * (v i - (P i).expect v)) := by
    simp only [expect_eq_sum, smul_eq_mul]
    rw [show ∑ j, (P i).pmf j * (v j - v i) ^ 2 =
        ∑ j, ((P i).pmf j * v j ^ 2 - 2 * v i * ((P i).pmf j * v j) +
          v i ^ 2 * (P i).pmf j) from Finset.sum_congr rfl fun _ _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_one]
    ring
  simp_rw [step]
  change μ.expect ((fun i ↦ (P i).expect (fun j ↦ v j ^ 2) - v i ^ 2) +
    fun i ↦ 2 * (v i * (v i - (P i).expect v))) = _
  rw [expect_add, expect_sub, hs, sub_self, zero_add]
  exact μ.expect_smul 2 (fun i ↦ v i * (v i - (P i).expect v))

/-- Harmonicity is needed only where the stationary law puts positive mass. -/
theorem eq_on_stationary_edges_of_harmonic (hμ : finMixture μ P = μ) {v : α → ℝ}
    (hv : ∀ i, 0 < μ.pmf i → (P i).expect v = v i)
    {i j : α} (hi : 0 < μ.pmf i) (hij : 0 < (P i).pmf j) : v j = v i := by
  have hz := stationary_energy hμ v
  have he : μ.expect (fun k ↦ v k * (v k - (P k).expect v)) = 0 := by
    rw [expect_eq_sum_support]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [hv k (Finset.mem_filter.mp hk).2, sub_self, mul_zero, smul_zero]
  rw [he, mul_zero] at hz
  have eq_zero_on_support (d : FinDist α) {f : α → ℝ}
      (hn : ∀ k ∈ d.support, 0 ≤ f k) (hzero : d.expect f = 0)
      (k : α) (hk : 0 < d.pmf k) : f k = 0 := by
    have h := (d.expect_eq_expect_iff_of_le_on_support (f := fun _ ↦ 0) hn).mp
      ((d.expect_const 0).trans hzero.symm)
    exact (h k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)).symm
  have hrow := eq_zero_on_support μ
    (fun k _ ↦ (P k).expect_nonneg _ (fun l ↦ sq_nonneg (v l - v k))) hz i hi
  exact sub_eq_zero.mp
    (sq_eq_zero_iff.mp (eq_zero_on_support (P i) (fun l _ ↦ sq_nonneg (v l - v i)) hrow j hij))

/-- All solutions for the same reward and gain give the same realized changes
on stationary transitions, even when the chain has multiple closed classes. -/
theorem poisson_increment_eq (hμ : finMixture μ P = μ) {r v w : α → ℝ} {g : ℝ}
    (hv : ∀ i, 0 < μ.pmf i → r i + ((P i).expect v - v i) = g)
    (hw : ∀ i, 0 < μ.pmf i → r i + ((P i).expect w - w i) = g)
    {i j : α} (hi : 0 < μ.pmf i) (hij : 0 < (P i).pmf j) :
    v j - v i = w j - w i := by
  have hh (k : α) (hk : 0 < μ.pmf k) :
      (P k).expect (fun l ↦ v l - w l) = v k - w k := by
    rw [expect_sub]
    linarith only [hv k hk, hw k hk]
  have h := eq_on_stationary_edges_of_harmonic hμ hh hi hij
  linarith only [h]

/-- The stationary mean of the conditional variance does not depend on which
Poisson solution is used. The two equations need only hold on the support. -/
theorem poisson_variance_eq (hμ : finMixture μ P = μ) {r v w : α → ℝ} {g : ℝ}
    (hv : ∀ i, 0 < μ.pmf i → r i + ((P i).expect v - v i) = g)
    (hw : ∀ i, 0 < μ.pmf i → r i + ((P i).expect w - w i) = g) :
    μ.expect (fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2) =
      μ.expect (fun i ↦ (P i).expect fun j ↦ (w j - (P i).expect w) ^ 2) := by
  conv_lhs => rw [expect_eq_sum_support]
  conv_rhs => rw [expect_eq_sum_support]
  refine Finset.sum_congr rfl fun i hi ↦ congrArg (μ.pmf i • ·) ?_
  conv_lhs => rw [expect_eq_sum_support]
  conv_rhs => rw [expect_eq_sum_support]
  refine Finset.sum_congr rfl fun j hj ↦ congrArg ((P i).pmf j • ·) ?_
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  have h := poisson_increment_eq hμ hv hw hi' hj'
  exact congrArg (fun x : ℝ ↦ x ^ 2) (show v j - (P i).expect v = w j - (P i).expect w by
    linarith only [h, hv i hi', hw i hi'])

end

end MathEconLib.Probability.FinDist
