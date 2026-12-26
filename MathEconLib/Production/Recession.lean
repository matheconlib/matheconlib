/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Recession directions of production sets -/

@[expose] public section

namespace MathEconLib.Production

open Filter
open scoped Topology

variable {D : Type*} [Fintype D]

/-- Every limiting normalized direction of feasible netputs escaping to infinity
lies in the nonpositive orthant. Applying the condition to subsequences covers
all accumulation points of the sequence of directions. -/
def RecessionCondition (Y : Set (D → ℝ)) : Prop :=
  ∀ (z : ℕ → D → ℝ), (∀ k, z k ∈ Y) → Tendsto (fun k => ‖z k‖) atTop atTop →
    ∀ d, Tendsto (fun k => ‖z k‖⁻¹ • z k) atTop (𝓝 d) → d ≤ 0

/-- Coordinatewise upper bounds imply the recession restriction on normalized
escaping sequences, including along any convergent subsequence. -/
theorem normalized_limit_nonpos_of_bddAbove
    {Y : Set (D → ℝ)} (hY : BddAbove Y) (z : ℕ → D → ℝ) (hz : ∀ n, z n ∈ Y)
    (hdiv : Filter.Tendsto (fun n ↦ ‖z n‖) Filter.atTop Filter.atTop)
    {v : D → ℝ} (hv : Filter.Tendsto (fun n d ↦ z n d / ‖z n‖) Filter.atTop (nhds v)) :
    v ≤ 0 := by
  obtain ⟨u, hu⟩ := hY
  intro d
  apply le_of_tendsto_of_tendsto' (tendsto_pi_nhds.mp hv d)
    (tendsto_const_nhds.div_atTop hdiv : Filter.Tendsto (fun n ↦ u d / ‖z n‖) _ _)
  exact fun n ↦ div_le_div_of_nonneg_right (hu (hz n) d) (norm_nonneg _)

/-- Coordinatewise upper bounds ensure the production set satisfies the recession condition. -/
theorem recessionCondition_of_bddAbove {Y : Set (D → ℝ)} (hY : BddAbove Y) :
    RecessionCondition Y := by
  intro z hz hdiv v hv
  apply normalized_limit_nonpos_of_bddAbove hY z hz hdiv
  apply tendsto_pi_nhds.mpr
  intro j
  simpa only [div_eq_inv_mul, Pi.smul_apply, smul_eq_mul] using tendsto_pi_nhds.mp hv j

end MathEconLib.Production
