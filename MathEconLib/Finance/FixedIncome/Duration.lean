/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Duration matching for a single liability

Let `w i` be today's discounted value of a fixed payment at date `t i`. A liability
at date `T` has the same initial present value as the portfolio. After a parallel
shift `r` in continuously compounded spot rates, divide both present values by
`exp (-r * T)`. The liability then stays at `∑ i, w i`, while each asset contributes
`w i * exp ((T - t i) * r)`. The initial curve need not be flat.

For nonnegative weights, local coverage around zero, zero dollar duration gap and
coverage for all shifts are equivalent. At any nonzero shift a matched portfolio
has a strict surplus exactly when some positive payment falls off the liability date.
The derivative and necessary condition also apply to signed positions.

The sufficient condition is the single-liability Fisher–Weil immunization theorem.
See L. Fisher and R. L. Weil (1971), “Coping with the Risk of Interest-Rate
Fluctuations: Returns to Bondholders from Naive and Optimal Strategies”.
-/

@[expose] public section

namespace MathEconLib.FixedIncome

variable {ι : Type*} [Fintype ι] (w t : ι → ℝ) (T : ℝ)

/-- Asset value after a parallel shift, in units that keep the liability value fixed. -/
noncomputable def shiftedValue (r : ℝ) : ℝ :=
  ∑ i, w i * Real.exp ((T - t i) * r)

/-- Liability dollar duration less asset dollar duration at equal initial values. -/
noncomputable def durationGap : ℝ := ∑ i, w i * (T - t i)

@[simp] theorem shiftedValue_zero : shiftedValue w t T 0 = ∑ i, w i := by
  simp [shiftedValue]

/-- The dollar gap is the exact first-order exposure, including for short positions. -/
theorem hasDerivAt_shiftedValue_zero :
    HasDerivAt (shiftedValue w t T) (durationGap w t T) 0 := by
  unfold shiftedValue durationGap
  apply HasDerivAt.fun_sum
  intro i _
  simpa using ((((hasDerivAt_id' (0 : ℝ)).const_mul (T - t i)).exp).const_mul (w i))

/-- Even local coverage against two-sided shifts requires a duration match. -/
theorem durationGap_eq_zero_of_isLocalMin (h : IsLocalMin (shiftedValue w t T) 0) :
    durationGap w t T = 0 :=
  h.hasDerivAt_eq_zero (hasDerivAt_shiftedValue_zero w t T)

private theorem tangent_sum (r : ℝ) :
    ∑ i, w i * ((T - t i) * r + 1) = durationGap w t T * r + ∑ i, w i := by
  simp only [durationGap, Finset.sum_mul, mul_add, mul_one, mul_assoc, Finset.sum_add_distrib]

/-- The linear duration estimate bounds the shifted value from below at every shift. -/
theorem tangent_le_shiftedValue (hw : ∀ i, 0 ≤ w i) (r : ℝ) :
    durationGap w t T * r + ∑ i, w i ≤ shiftedValue w t T r := by
  rw [← tangent_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hw i)

/-- Fisher–Weil immunization and its converse, without dividing by total portfolio value. -/
theorem covers_iff_durationGap_eq_zero (hw : ∀ i, 0 ≤ w i) :
    (∀ r, ∑ i, w i ≤ shiftedValue w t T r) ↔ durationGap w t T = 0 := by
  constructor
  · intro h
    apply durationGap_eq_zero_of_isLocalMin
    exact (show IsMinOn (shiftedValue w t T) Set.univ 0 from
      fun r _ ↦ by rw [shiftedValue_zero]; exact h r).isLocalMin (by simp)
  · intro h r
    simpa [h] using tangent_le_shiftedValue w t T hw r

/-- A matched portfolio earns a strict surplus precisely when it has positive value
away from the target date and the shift is nonzero. -/
theorem strict_surplus_iff (hw : ∀ i, 0 ≤ w i) (hm : durationGap w t T = 0) (r : ℝ) :
    ∑ i, w i < shiftedValue w t T r ↔ r ≠ 0 ∧ ∃ i, 0 < w i ∧ t i ≠ T := by
  constructor
  · intro h
    refine ⟨fun hr ↦ by simp [hr] at h, ?_⟩
    by_contra hn
    apply h.not_ge
    apply Finset.sum_le_sum
    intro i _
    rcases (hw i).eq_or_lt with hi | hi
    · simp [← hi]
    · have ht : t i = T := Classical.byContradiction fun he ↦ hn ⟨i, hi, he⟩
      simp [ht]
  · rintro ⟨hr, i, hi, ht⟩
    have he := tangent_sum w t T r
    rw [hm, zero_mul, zero_add] at he
    rw [← he]
    exact Finset.sum_lt_sum
      (fun j _ ↦ mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hw j))
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left
        (Real.add_one_lt_exp (mul_ne_zero (sub_ne_zero.mpr ht.symm) hr)) hi⟩

/-- For two ordered dates, the unique split of a given present
value is characterized by equal and opposite dollar exposures. -/
theorem two_date_covers_iff (a b s u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s < u) :
    (∀ r, a + b ≤ a * Real.exp ((T - s) * r) + b * Real.exp ((T - u) * r)) ↔
      a = (a + b) * (u - T) / (u - s) := by
  let v : Bool → ℝ := fun i ↦ if i then a else b
  let d : Bool → ℝ := fun i ↦ if i then s else u
  have hv : ∀ i, 0 ≤ v i := by
    rintro (_ | _)
    · exact hb
    · exact ha
  have h := covers_iff_durationGap_eq_zero v d T hv
  simp only [shiftedValue, durationGap, Fintype.sum_bool, v, d, ↓reduceIte, Bool.false_eq_true] at h
  rw [h, eq_div_iff (sub_pos.mpr hs).ne']
  constructor <;> intro he <;> linarith

end MathEconLib.FixedIncome
