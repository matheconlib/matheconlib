/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Choice.ExpenditureDuality
public import MathEconLib.RevealedPreference.UnitExpenditure

/-!
# Fixed-utility duality for unit-expenditure utility

At positive income `m`, a support with contact at `p` attains the expenditure
`m` for utility `m / e p`. The resulting Marshallian and Hicksian
correspondences contain the same nonnegative bundles.
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.RevealedPreference

/-- A support at the queried price gives the fixed-utility expenditure
characterization of every budget maximizer, including ties. -/
theorem maximizers_eq_expenditureMinimizers_of_unitExpenditure
    {L : ℕ} {P : Set (Bundle L)} {e : Bundle L → ℝ}
    (hprice : ∀ q ∈ P, Nonnegative q) (hepos : ∀ q ∈ P, 0 < e q)
    {p : Bundle L} (hp : p ∈ P) (hs : (unitExpenditureSupports P e p).Nonempty)
    {m : ℝ} (hm : 0 < m) :
    Choice.maximizers (Preferences.Preference.ofUtility (unitExpenditureUtility P e))
        (nonnegativeBudget p m) =
      {x | Nonnegative x ∧ m / e p ≤ unitExpenditureUtility P e x ∧
        IsMinOn (dot p) {y | Nonnegative y ∧ m / e p ≤ unitExpenditureUtility P e y} x} := by
  let a := m / e p
  have ha : 0 ≤ a := div_nonneg hm.le (hepos p hp).le
  have ham : a * e p = m := div_mul_cancel₀ m (hepos p hp).ne'
  have hbound {x : Bundle L} (hx : Nonnegative x) {t : ℝ}
      (ht : t ≤ unitExpenditureUtility P e x) : t * e p ≤ dot p x :=
    (le_unitExpenditureUtility_iff hprice hepos ⟨p, hp⟩ hx).mp ht p hp
  obtain ⟨h, hnonneg, hsupport, hcontact⟩ := hs
  have hscaled : Nonnegative (a • h) := fun i ↦ mul_nonneg ha (hnonneg i)
  have hmin : IsLeast (dot p '' {x | Nonnegative x ∧ a ≤ unitExpenditureUtility P e x}) m := by
    constructor
    · refine ⟨a • h, ⟨hscaled, ?_⟩, ?_⟩
      · apply (le_unitExpenditureUtility_iff hprice hepos ⟨p, hp⟩ hscaled).mpr
        intro q hq
        simpa [dot, dotProduct_smul, smul_eq_mul] using
          mul_le_mul_of_nonneg_left (hsupport q hq) ha
      · simpa [dot, dotProduct_smul, smul_eq_mul, hcontact] using ham
    · rintro _ ⟨x, ⟨hx, hu⟩, rfl⟩
      simpa only [ham] using hbound hx hu
  have hstrict (x : Bundle L) (hx : x ∈ {y : Bundle L | Nonnegative y})
      (hxu : a < unitExpenditureUtility P e x) : m < dot p x := by
    rw [← ham]
    exact (mul_lt_mul_of_pos_right hxu (hepos p hp)).trans_le (hbound hx le_rfl)
  exact Choice.maximizers_eq_expenditureMinimizers {x | Nonnegative x}
    (dot p) (unitExpenditureUtility P e) hmin hstrict

end MathEconLib.RevealedPreference
