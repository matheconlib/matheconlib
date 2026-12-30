/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Transportation.Freight
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reserving access to an alternative port

The buyer pays a reservation fee before observing the state. After observing it, the
buyer can keep the original routing or pay a call-out charge for the alternative.
Diversion changes lane capacities at fixed freight rates. In each regime the supplied
bill should be the cheapest feasible bill. The rent bound only needs the original
plan certified and the alternative plan feasible.
-/

@[expose] public section

namespace MathEconLibExamples.AlternativePort

open MathEconLib.Probability MathEconLibExamples.Freight

variable {Ω : Type*} [Fintype Ω] (π : FinDist Ω) (base alt charge : Ω → ℝ)

/-- Expected operating expenditure under a state-contingent diversion rule. -/
noncomputable def cost (usePort : Ω → Bool) : ℝ :=
  π.expect fun w ↦ if usePort w then alt w + charge w else base w

/-- Divert only when the freight saving strictly exceeds the call-out charge. -/
noncomputable def divert (w : Ω) : Bool := decide (alt w + charge w < base w)

/-- Gross willingness to pay for access. The call-out charge is paid only upon use. -/
noncomputable def premium : ℝ :=
  π.expect fun w ↦ max (base w - alt w - charge w) 0

/-- The threshold rule attains the lowest expected expenditure among all rules. -/
theorem divert_optimal (rule : Ω → Bool) :
    cost π base alt charge (divert base alt charge) ≤ cost π base alt charge rule := by
  apply π.expect_mono
  intro w
  simp only [divert, decide_eq_true_eq]
  split <;> split <;> linarith

/-- Optimal dispatch realizes the entire option premium. -/
theorem cost_divert :
    cost π base alt charge (divert base alt charge) =
      π.expect base - premium π base alt charge := by
  unfold cost premium
  rw [← FinDist.expect_sub]
  apply congrArg π.expect
  funext w
  simp only [divert, decide_eq_true_eq]
  split
  · rw [max_eq_left (by linarith : 0 ≤ base w - alt w - charge w)]
    linarith
  · rw [max_eq_right (by linarith : base w - alt w - charge w ≤ 0), sub_zero]

/-- An affordable contingent plan exists exactly up to the premium, including the tie. -/
theorem reserve_iff (fee : ℝ) :
    (∃ rule, fee + cost π base alt charge rule ≤ π.expect base) ↔
      fee ≤ premium π base alt charge := by
  constructor
  · rintro ⟨rule, hr⟩
    have h := divert_optimal π base alt charge rule
    rw [cost_divert] at h
    linarith
  · intro h
    refine ⟨divert base alt charge, ?_⟩
    rw [cost_divert]
    linarith

/-- Before solving the alternative dispatch, original lane rents bound the fee ceiling
for any feasible alternative, hence also for an optimal one when it exists. -/
theorem premium_le_rents {I J : Type*} [Fintype I] [Fintype J]
    {c k k' x y r : Ω → I → J → ℝ} {u s : Ω → I → ℝ} {v d : Ω → J → ℝ}
    (cert : ∀ w, Certificate (c w) (k w) (x w) (r w) (u w) (v w))
    (hx : ∀ w, x w ∈ feasible (s w) (d w) (k w))
    (hy : ∀ w, y w ∈ feasible (s w) (d w) (k' w)) :
    premium π (fun w ↦ bill (c w) (x w)) (fun w ↦ bill (c w) (y w)) charge ≤
      π.expect (fun w ↦ max (bill (r w) (fun i j ↦ k' w i j - k w i j) - charge w) 0) := by
  exact π.expect_mono _ _ fun w ↦ max_le_max
    (sub_le_sub ((cert w).savings_le (hx w) (hy w)) le_rfl) le_rfl

open MathEconLibExamples.Freight.TwoDepots

/-- Local handling is unavailable in one of two equally likely states. Standby capacity
restores it at a call-out cost of four. The optimal freight plans are from TwoDepots.optimal. -/
theorem standby_fee (fee : ℝ) :
    let prior := FinDist.mixture (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval)
      (FinDist.pure true) (FinDist.pure false)
    let original := fun w : Bool ↦ bill rate (plan (if w then 0 else 1))
    let other := fun _ : Bool ↦ bill rate (plan 1)
    (∃ rule, fee + cost prior original other (fun _ ↦ 4) rule ≤ prior.expect original) ↔
      fee ≤ 3 := by
  dsimp only
  rw [reserve_iff]
  have h := (sharp_savings (t := 1) zero_le_one le_rfl).2.1
  norm_num [premium, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul, h]

end MathEconLibExamples.AlternativePort
