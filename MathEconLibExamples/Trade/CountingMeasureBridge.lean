/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Spatial.Gravity
public import MathEconLibExamples.Trade.Resistance
import Mathlib.Tactic.Ring

/-!
# Trade equations and finite gravity tables

For positive incomes and expenditures, satisfying the trade equations under counting measure is
equivalent to positively scaling the trade kernel to those margins. The origin and destination
types may differ, and a zero kernel entry forces zero sales on that route.

The equivalence follows Feng Lin's counting-measure comparison in
[#1045](https://github.com/matheconlib/matheconlib/issues/1045#issuecomment-8021020425),
using Victor Aguiar's finite gravity table representation.
-/

@[expose] public section

open MeasureTheory MathEconLib.Spatial.Gravity

namespace MathEconLib.Examples.Trade

variable {I J : Type*} [Fintype I] [Fintype J]
  [MeasurableSpace I] [MeasurableSpace J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]

/-- A finite sales table at positive incomes and expenditures has positive producer and basket
prices satisfying the trade equations exactly when it scales the kernel to the given margins.
The elasticity must be nonzero to recover prices from the positive scaling factors. -/
theorem exists_tradeEquations_count_iff_gravity_and_margins
    {K : TradeKernel I J} {ϕ : ℝ} {X : I → J → ℝ} {Y : I → ℝ} {E : J → ℝ}
    (hϕ : ϕ ≠ 0) (hY : ∀ i, 0 < Y i) (hE : ∀ j, 0 < E j) :
    (∃ p P, TradeEquations .count .count K ϕ p P Y E X) ↔
      Gravity X (fun i j ↦ K i j) ∧ Margins X Y E := by
  constructor
  · rintro ⟨p, P, h⟩
    refine ⟨⟨fun i ↦ p i ^ (-ϕ), fun j ↦ P j ^ ϕ * E j,
      fun i ↦ Real.rpow_pos_of_pos (h.p_pos i) _,
      fun j ↦ mul_pos (Real.rpow_pos_of_pos (h.P_pos j) _) (hE j), ?_⟩, ?_⟩
    · intro i j
      rw [h.demand, sales]
      ring
    · have hsum := (tradeEquations_iff_sums hϕ h.p_pos h.P_pos hY hE).mp h
      refine ⟨fun i ↦ (hsum.2.2 i).symm, fun j ↦ ?_⟩
      simpa only [integral_count] using (h.integral_sales_eq_expenditure j).2
  · rintro ⟨⟨u, v, hu, hv, hX⟩, hm⟩
    let p (i : I) : ℝ := u i ^ (-ϕ)⁻¹
    let P (j : J) : ℝ := (v j / E j) ^ ϕ⁻¹
    have hp (i : I) : 0 < p i := Real.rpow_pos_of_pos (hu i) _
    have hP (j : J) : 0 < P j := Real.rpow_pos_of_pos (div_pos (hv j) (hE j)) _
    have hp_pow (i : I) : p i ^ (-ϕ) = u i :=
      Real.rpow_inv_rpow (hu i).le (neg_ne_zero.mpr hϕ)
    have hP_pow (j : J) : P j ^ ϕ = v j / E j :=
      Real.rpow_inv_rpow (div_pos (hv j) (hE j)).le hϕ
    refine ⟨p, P, (tradeEquations_iff_sums hϕ hp hP hY hE).mpr
      ⟨fun j ↦ ?_, ?_, fun i ↦ (hm.1 i).symm⟩⟩
    · have hcolumn : (∑ i, K i j * u i) * v j = E j := by
        rw [← hm.2 j, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hX]
        ring
      simp_rw [hp_pow]
      rw [Real.rpow_neg (hP j).le, hP_pow, inv_div]
      exact ((eq_div_iff (hv j).ne').2 hcolumn).symm
    · have hfactor (j : J) : P j ^ ϕ * E j = v j := by
        rw [hP_pow, div_mul_cancel₀ _ (hE j).ne']
      funext i j
      calc
        X i j = K i j * u i * v j := by
          rw [hX]
          ring
        _ = sales K ϕ p P E i j := by
          rw [sales, hp_pow, mul_assoc (K i j * u i), hfactor]

end MathEconLib.Examples.Trade
