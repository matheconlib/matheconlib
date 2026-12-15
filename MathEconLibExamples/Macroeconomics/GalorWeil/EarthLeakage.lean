/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthLimits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

/-!
# Rising services with a finite nonrenewable reserve

Services grow geometrically while unrecovered nonrenewable use per service
declines geometrically. Their product is actual unrecovered use. Every finite
prefix fits the reserve exactly when the product of the two growth factors is
below one and the reserve covers total lifetime use. Equality in the lifetime
budget is allowed. These are supplied paths, not an endogenous recycling or
innovation technology; their physical feasibility is a separate premise.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth

def servicePath (Y₀ G : ℝ) (t : ℕ) : ℝ := Y₀ * G ^ t

def leakagePerService (ℓ₀ q : ℝ) (t : ℕ) : ℝ := ℓ₀ * q ^ t

def unrecoveredUse (ℓ₀ q Y₀ G : ℝ) (t : ℕ) : ℝ :=
  leakagePerService ℓ₀ q t * servicePath Y₀ G t

/-- Use at dates `0, …, N - 1`. -/
def cumulativeUnrecovered (ℓ₀ q Y₀ G : ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, unrecoveredUse ℓ₀ q Y₀ G t

theorem unrecoveredUse_eq (ℓ₀ q Y₀ G : ℝ) (t : ℕ) :
    unrecoveredUse ℓ₀ q Y₀ G t = (ℓ₀ * Y₀) * (q * G) ^ t := by
  simp only [unrecoveredUse, leakagePerService, servicePath, mul_pow]
  ring

/-- The elementary geometric-budget criterion, independent of the economic
decomposition into services and leakage per service. -/
theorem geometric_budget_iff {A ρ W : ℝ} (hA : 0 < A) (hρ : 0 ≤ ρ) :
    (∀ N : ℕ, (∑ t ∈ Finset.range N, A * ρ ^ t) ≤ W) ↔
      ρ < 1 ∧ A ≤ (1 - ρ) * W := by
  constructor
  · intro hbudget
    have hρ1 : ρ < 1 := by
      by_contra h
      have hge : 1 ≤ ρ := le_of_not_gt h
      apply no_bounded_cumulative_positive_leakage hA (leakage := fun t => A * ρ ^ t)
        (S := W) _ hbudget
      intro t
      have hp : 1 ≤ ρ ^ t := one_le_pow₀ hge
      nlinarith
    have hs := (hasSum_geometric_of_lt_one hρ hρ1).mul_left A
    have htotal : A * (1 - ρ)⁻¹ ≤ W := le_of_tendsto' hs.tendsto_sum_nat hbudget
    refine ⟨hρ1, ?_⟩
    have hdiv : A / (1 - ρ) ≤ W := by simpa only [div_eq_mul_inv] using htotal
    have h := (div_le_iff₀ (sub_pos.mpr hρ1)).mp hdiv
    simpa only [mul_comm] using h
  · rintro ⟨hρ1, hcapacity⟩ N
    have hs := (hasSum_geometric_of_lt_one hρ hρ1).mul_left A
    have hpartial : (∑ t ∈ Finset.range N, A * ρ ^ t) ≤ A * (1 - ρ)⁻¹ :=
      sum_le_hasSum (Finset.range N) (fun t _ => mul_nonneg hA.le (pow_nonneg hρ t)) hs
    apply hpartial.trans
    change A / (1 - ρ) ≤ W
    apply (div_le_iff₀ (sub_pos.mpr hρ1)).mpr
    simpa only [mul_comm] using hcapacity

/-- Exact compatibility of rising services and a finite nonrenewable reserve.
The upper bound on `q` gives its declining-intensity interpretation; the
mathematical criterion itself only needs `q ≥ 0`. -/
theorem finite_nonrenewable_iff {ℓ₀ q Y₀ G W : ℝ}
    (hℓ₀ : 0 < ℓ₀) (hY₀ : 0 < Y₀) (hG : 1 < G) (hq : 0 ≤ q) (_hq1 : q ≤ 1) :
    (∀ N : ℕ, cumulativeUnrecovered ℓ₀ q Y₀ G N ≤ W) ↔
      q * G < 1 ∧ ℓ₀ * Y₀ ≤ (1 - q * G) * W := by
  simp only [cumulativeUnrecovered, unrecoveredUse_eq]
  exact geometric_budget_iff (mul_pos hℓ₀ hY₀) (mul_nonneg hq (by linarith))

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth
end
