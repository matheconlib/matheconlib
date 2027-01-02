/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.ConditionalExpect
public import MathEconLib.Probability.FinDist.Map

import MathEconLib.Probability.FinDist.ConditionalProjection

/-!
# Finite stratification

The covariate marginal and stratum means disintegrate a finite population law.
Zero-mass strata have mean zero and contribute nothing to population expectations.
The weighted residual identity allows arbitrary real stratum weights.
-/

@[expose] public section

open BigOperators MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Strata

variable {Ω X : Type*} [Fintype Ω] [Fintype X]

attribute [local instance] Classical.propDecidable

/-- The pushforward of a population law to its finite covariate strata. -/
noncomputable def marginal (d : FinDist Ω) (x : Ω → X) : FinDist X :=
  d.map x

/-- A stratum mean, with value zero on zero-mass strata. -/
noncomputable def condMean (d : FinDist Ω) (x : Ω → X) (f : Ω → ℝ) (s : X) : ℝ :=
  if h : 0 < d.probEvent {i | x i = s} then
    (d.conditionalOn {i | x i = s} h).expect f
  else 0

/-- The marginal mass is the probability of the corresponding stratum. -/
theorem marginal_apply (d : FinDist Ω) (x : Ω → X) (s : X) :
    marginal d x s = d.probEvent {i | x i = s} := by
  rw [marginal, FinDist.map_apply, FinDist.probEvent_eq_sum_filter]
  congr 1

/-- Expectations of stratum functions can be taken under either law. -/
theorem expect_marginal (d : FinDist Ω) (x : Ω → X) (r : X → ℝ) :
    (marginal d x).expect r = d.expect (fun i ↦ r (x i)) :=
  FinDist.expect_map d x r

omit [Fintype X] in
/-- Conditional means depend only on values at positive-mass population points. -/
theorem condMean_congr (d : FinDist Ω) (x : Ω → X) {f g : Ω → ℝ}
    (h : ∀ i, 0 < d i → f i = g i) : condMean d x f = condMean d x g := by
  funext s
  unfold condMean
  split_ifs with hs
  · rw [FinDist.expect_conditionalOn, FinDist.expect_conditionalOn]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rcases eq_or_lt_of_le (d.nonneg i) with hi | hi
    · change 0 = d i at hi
      simp only [← hi, zero_smul]
    · rw [h i hi]
  · rfl

omit [Fintype X] in
/-- Conditional means preserve subtraction, including on zero-mass strata. -/
theorem condMean_sub (d : FinDist Ω) (x : Ω → X) (f g : Ω → ℝ) :
    condMean d x (f - g) = condMean d x f - condMean d x g := by
  funext s
  simp only [condMean, Pi.sub_apply]
  split_ifs
  · exact FinDist.expect_sub _ f g
  · simp only [sub_zero]

omit [Fintype X] in
private theorem isFiberMean (d : FinDist Ω) (x : Ω → X) (f : Ω → ℝ) :
    d.IsFiberMean x f (condMean d x f) := by
  intro s hs
  rw [condMean, dite_eq_left hs]

/-- Multiplying a stratum mean by its mass recovers its unnormalized sum. -/
theorem marginal_mul_condMean (d : FinDist Ω) (x : Ω → X) (f : Ω → ℝ) (s : X) :
    marginal d x s * condMean d x f s =
      ∑ i ∈ Finset.univ.filter (fun i ↦ x i = s), d i * f i := by
  rw [marginal_apply, (isFiberMean d x f).probEvent_mul s]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, FinDist.pmf_eq_coe, Finset.sum_filter,
    mul_ite, mul_zero]

/-- Stratum weights can be taken outside conditional means. -/
theorem expect_weighted_condMean (d : FinDist Ω) (x : Ω → X) (f : Ω → ℝ)
    (ρ : X → ℝ) :
    (marginal d x).expect (fun s ↦ ρ s * condMean d x f s) =
      d.expect (fun i ↦ ρ (x i) * f i) := by
  rw [expect_marginal]
  exact ((isFiberMean d x f).expect_mul_eq ρ).symm

/-- Averaging stratum means recovers the population mean. -/
theorem expect_condMean (d : FinDist Ω) (x : Ω → X) (f : Ω → ℝ) :
    (marginal d x).expect (condMean d x f) = d.expect f := by
  simpa using expect_weighted_condMean d x f (fun _ ↦ 1)

/-- A weighted population residual equals its weighted stratum-mean residual. -/
theorem weighted_residual (d : FinDist Ω) (x : Ω → X) (f : Ω → ℝ)
    (r ρ : X → ℝ) :
    d.expect (fun i ↦ ρ (x i) * (f i - r (x i))) =
      (marginal d x).expect (fun s ↦ ρ s * (condMean d x f s - r s)) := by
  rw [expect_marginal]
  exact (isFiberMean d x f).weighted_residual r ρ

end MathEconLib.Examples.Econometrics.StaggeredDiD.Strata
