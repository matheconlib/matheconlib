/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Duopoly
public import MathEconLibExamples.Econometrics.QuantalPricing.Logistic
import Mathlib.Tactic

/-!
# Real branches for the two-price market

Increasing profit differences make symmetry endogenous. The affine index
then gives every branch, including equilibria that iteration can miss.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Examples.Econometrics.QuantalPricing
namespace Duopoly

/-- Normalized intercept of the high price's profit advantage. -/
def intercept (τ : ℝ) := (-2 / 63) / τ

/-- Normalized slope of the high price's profit advantage. -/
def slope (τ : ℝ) := (4 / 45) / τ

/-- At positive noise both firms charge the high price with the same probability.
Its possible values are -z/b over the real branches at -r b. -/
theorem pair_iff_lambert {τ : ℝ} (ht : 0 < τ) (x y : ℝ) :
    IsQREPair τ x y ↔ x = y ∧
      ∃ z ∈ rLambert (Real.exp (intercept τ)) (-(Real.exp (intercept τ)) * slope τ),
        x = -z / slope τ := by
  have hb : 0 < slope τ := by unfold slope; positivity
  apply binary_pair_iff_lambert (f := highResponse τ) hb
  intro t
  rw [highResponse_eq_logistic, ← neg_sub (highProfit t), profit_difference]
  unfold intercept slope
  congr 3
  ring

/-- Uniqueness holds even for some noise levels below the contraction cutoff 1/45. -/
theorem unique_pair_via_lambert {τ : ℝ} (ht : 1 / 63 < τ) :
    ∃! p : ℝ × ℝ, IsQREPair τ p.1 p.2 := by
  have ht' : 0 < τ := by linarith
  have hr : Real.exp (-2) < Real.exp (intercept τ) := by
    apply Real.exp_lt_exp.mpr
    exact (lt_div_iff₀ ht').mpr (by linarith)
  obtain ⟨x, hx⟩ := exists_symmetric_qre τ
  refine ⟨(x, x), hx, ?_⟩
  rintro ⟨u, v⟩ hu
  obtain ⟨huv, z, hz, huz⟩ := (pair_iff_lambert ht' u v).mp hu
  obtain ⟨_, w, hw, hxw⟩ := (pair_iff_lambert ht' x x).mp hx
  rw [rLambert_single_valued hr hz hw] at huz
  have hux := huz.trans hxw.symm
  exact Prod.ext hux (huv.symm.trans hux)

end Duopoly
end MathEconLib.Examples.Econometrics.QuantalPricing
