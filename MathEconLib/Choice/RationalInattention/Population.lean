/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.RationalInattention.Optimality

/-!
# Known consumer types and uncertain payoff states

The population distribution is over known types. Each type has its own prior,
payoffs, and information choice. Aggregation mixes their choices without assuming
a representative consumer. Welfare uses the standardized
payoff and information units supplied to each type's problem.
-/

@[expose] public section

noncomputable section
open MathEconLib.Probability
namespace MathEconLib.Choice.RI.Population

variable {K Ω J : Type*} [Fintype K] [Fintype Ω] [Fintype J]

/-- Average one type's conditional rule over that type's state prior. -/
def typeMarginal (μ : K → FinDist Ω) (p : K → Ω → FinDist J) (k : K) : FinDist J :=
  (μ k).finMixture (p k)

/-- Mix the type-specific marginals using population weights. -/
def aggregate (ν : FinDist K) (μ : K → FinDist Ω)
    (p : K → Ω → FinDist J) : FinDist J :=
  ν.finMixture (typeMarginal μ p)

omit [Fintype K] in
/-- Every individually optimal type has its own certified endogenous weights. -/
theorem type_marginal_certified (μ : K → FinDist Ω) (u : K → Ω → J → ℝ)
    (p : K → Ω → FinDist J) (hp : ∀ k, Optimal (μ k) (u k) (p k)) (k : K) :
    Certified (μ k) (u k) (typeMarginal μ p k) :=
  ((optimal_iff (μ k) (u k) (p k)).mp (hp k)).2

/-- A product has population mass exactly when some positive-weight type considers it. -/
theorem aggregate_support_iff (ν : FinDist K) (μ : K → FinDist Ω)
    (p : K → Ω → FinDist J) (j : J) :
    0 < (aggregate ν μ p).pmf j ↔
      ∃ k, 0 < ν.pmf k ∧ 0 < (typeMarginal μ p k).pmf j := by
  rw [aggregate, FinDist.finMixture_pmf]
  rw [Finset.sum_pos_iff_of_nonneg (fun k _ ↦
    mul_nonneg (ν.nonneg k) ((typeMarginal μ p k).nonneg j))]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k, pos_of_mul_pos_left hk ((typeMarginal μ p k).nonneg j),
      pos_of_mul_pos_right hk (ν.nonneg k)⟩
  · rintro ⟨k, hk, hj⟩
    exact ⟨k, Finset.mem_univ k, mul_pos hk hj⟩

/-- Population shares conditional on a common observed payoff state. -/
def stateShare (ν : FinDist K) (p : K → Ω → FinDist J) (ω : Ω) : FinDist J :=
  ν.finMixture (fun k ↦ p k ω)

/-- With a common state law, averaging state-conditional shares gives ex ante demand. -/
theorem aggregate_common_prior (ν : FinDist K) (μ : FinDist Ω)
    (p : K → Ω → FinDist J) :
    aggregate ν (fun _ ↦ μ) p = μ.finMixture (stateShare ν p) := by
  apply FinDist.ext
  intro j
  simp only [aggregate, typeMarginal, stateShare, FinDist.finMixture_pmf, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Population average of type-specific net payoffs in normalized units. -/
def welfare (ν : FinDist K) (μ : K → FinDist Ω) (u : K → Ω → J → ℝ)
    (p : K → Ω → FinDist J) : ℝ :=
  ν.expect (fun k ↦ net (μ k) (u k) (p k))

/-- Type-specific score tolerances yield a population-weighted welfare error bound. -/
theorem welfare_error_bound (ν : FinDist K) (μ : K → FinDist Ω)
    (u : K → Ω → J → ℝ) (m : K → FinDist J) (δ : K → ℝ)
    (h : ∀ k j, score (μ k) (u k) (m k) j ≤ 1 + δ k)
    (r : K → Ω → FinDist J) :
    welfare ν μ u r - welfare ν μ u (fun k ↦ policy (m k) (u k)) ≤ ν.expect δ := by
  unfold welfare
  rw [← FinDist.expect_sub]
  exact ν.expect_mono _ δ fun k ↦ policy_error_bound (μ k) (u k) (m k) (δ k) (h k) (r k)

end MathEconLib.Choice.RI.Population
