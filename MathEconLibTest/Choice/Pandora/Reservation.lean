/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Public reservation-value signatures and boundary cases
-/

open MathEconLib.Probability MathEconLib.Pandora

universe u v

namespace MathEconLibTest.Pandora

example : ∀ {I : Type u} {Ω : Type v} [Fintype Ω] (d : FinDist Ω) (X : Ω → I → ℝ)
    (c : I → ℝ) (i : I), 0 ≤ c i →
    d.expect (fun u ↦ excess (X u) (reservationValue d X c) i) = c i :=
  @expect_excess_reservationValue

example : ∀ {I : Type u} {Ω : Type v} [Fintype Ω] (d : FinDist Ω) (X : Ω → I → ℝ)
    (c z : I → ℝ) (i : I), 0 < c i →
    (d.expect (fun u ↦ excess (X u) z i) = c i ↔ reservationValue d X c i = z i) :=
  @expect_excess_eq_fee_iff

example : ∀ {I : Type u} {Ω : Type v} [Fintype Ω] (d : FinDist Ω) (X : Ω → I → ℝ)
    (c : I → ℝ) (i : I), c i = 0 → ∀ k : ℝ,
    reservationValue d X c i ≤ k ↔ ∀ u, 0 < d.pmf u → X u i ≤ k :=
  @reservationValue_le_iff_of_free

example : ∀ {I : Type u} {Ω : Type v} [Fintype Ω] (d : FinDist Ω) (X : Ω → I → ℝ)
    (z : I → ℝ) (i : I), d.expect (fun u ↦ excess (X u) z i) = 0 ↔
      ∀ u, 0 < d.pmf u → X u i ≤ z i :=
  @free_box_iff

example : ∀ {I : Type u} {Ω : Type v} [Fintype Ω] (d : FinDist Ω) (X : Ω → I → ℝ)
    (c : I → ℝ) [DecidableEq I] (s : Finset I) (a : ℝ), Independent d X → (∀ i, 0 ≤ c i) →
    d.expect (fun u ↦ payoff (rule (reservationValue d X c)) s a c (X u)) =
      d.expect (fun u ↦ covered s a (X u) (reservationValue d X c)) :=
  @expected_eq_reservationValue

example : ∀ {I : Type u} {Ω : Type v} [Fintype Ω] (d : FinDist Ω) (X : Ω → I → ℝ)
    (c : I → ℝ) [DecidableEq I] (p : Policy I) (s : Finset I) (a : ℝ),
    Independent d X → (∀ i, 0 ≤ c i) →
    d.expect (fun u ↦ payoff p s a c (X u)) ≤
      d.expect (fun u ↦ payoff (rule (reservationValue d X c)) s a c (X u)) :=
  @optimal_reservationValue

-- A free box can only pay −3. The listed prize of 100 has probability zero.
example :
    reservationValue (FinDist.pure false) (fun u _ ↦ if u then 100 else -3) (fun _ ↦ 0) () =
      -3 := by
  let X : Bool → Unit → ℝ := fun u _ ↦ if u then 100 else -3
  have h := reservationValue_le_iff_of_free (FinDist.pure false) X (fun _ ↦ 0) () rfl
  apply le_antisymm
  · apply (h _).mpr
    intro u
    cases u <;> simp [X]
  · exact (h _).mp le_rfl false (by simp)

-- With a sure prize of one, a fee of two gives a negative reservation value.
example :
    reservationValue (FinDist.pure ()) (fun _ _ ↦ 1) (fun _ ↦ 2) () = -1 := by
  apply (expect_excess_eq_fee_iff (FinDist.pure ()) (fun _ _ ↦ 1) (fun _ ↦ 2)
    (fun _ ↦ -1) () (by norm_num)).mp
  norm_num [FinDist.expect_pure, excess]

end MathEconLibTest.Pandora
