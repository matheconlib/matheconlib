/-
Copyright (c) 2026 Raphael Coelho, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Bo Cowgill
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Exponent inclusion on probability spaces

For `1 ≤ p ≤ q`, the inclusion from `L^q(μ)` into `L^p(μ)` preserves the underlying
almost-everywhere equivalence class and has operator norm at most one.
-/

open scoped ENNReal

namespace MeasureTheory.Lp

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

private theorem norm_le_of_val_eq {μ : Measure Ω} [IsProbabilityMeasure μ] {p q : ℝ≥0∞}
    (hpq : p ≤ q) {f : Lp E p μ} {g : Lp E q μ}
    (h : f.val = g.val) : ‖f‖ ≤ ‖g‖ := by
  change (eLpNorm f.val p μ).toReal ≤ (eLpNorm g.val q μ).toReal
  rw [h]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) (eLpNorm_le_eLpNorm_of_exponent_le hpq)

variable [NormedSpace ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The contractive inclusion from `L^q(μ)` into `L^p(μ)` for a probability measure and `p ≤ q`. -/
@[expose] public noncomputable def toLpOfExponentLE (hpq : p ≤ q) : Lp E q μ →L[ℝ] Lp E p μ :=
  let L : Lp E q μ →ₗ[ℝ] Lp E p μ :=
    { toFun := fun f ↦ ⟨f.val, Lp.antitone hpq f.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  L.mkContinuous 1 fun f ↦ by
    rw [one_mul]
    exact norm_le_of_val_eq hpq rfl

/-- Exponent inclusion preserves the almost-everywhere equivalence class of a function. -/
public theorem toLpOfExponentLE_val (hpq : p ≤ q) (f : Lp E q μ) :
    (toLpOfExponentLE hpq f).val = f.val :=
  rfl

/-- Exponent inclusion on a probability space has operator norm at most one. -/
public theorem norm_toLpOfExponentLE_le (hpq : p ≤ q) :
    ‖(toLpOfExponentLE hpq : Lp E q μ →L[ℝ] Lp E p μ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    exact norm_le_of_val_eq hpq (toLpOfExponentLE_val hpq f)

end MeasureTheory.Lp
