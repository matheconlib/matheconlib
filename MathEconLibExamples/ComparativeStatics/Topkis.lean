/-
Copyright (c) 2026 Sven Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson, Bo Cowgill
-/
module

public import MathEconLib.ComparativeStatics
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Complementary inputs and joint supermodularity

A firm chooses two inputs from a fixed box. The signed net return per unit of the first
input varies. The examples compare optimal bundles, use joint supermodularity on a product,
and characterize choices consistent with observed input bundles.
-/

@[expose] public section

open MathEconLib.ComparativeStatics MathEconLib.Choice MathEconLib.Preferences

namespace MathEconLibExamples.ComparativeStatics.Topkis

/-! ## Complementary inputs -/

/-- Profit with signed net return `t` per unit of the first input and complementarity `a * b`. -/
def complementaryInputs (x : ℤ × ℤ) (t : ℤ) : ℤ := x.1 * x.2 + t * x.1

/-- The feasible input bundles: both inputs between `0` and `10`. -/
def inputBox : Set (ℤ × ℤ) := Set.Icc (0, 0) (10, 10)

theorem complementaryInputs_supermodular (t : ℤ) (x y : ℤ × ℤ) :
    complementaryInputs x t + complementaryInputs y t ≤
      complementaryInputs (x ⊔ y) t + complementaryInputs (x ⊓ y) t := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [complementaryInputs, Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total a c with hac | hca <;> rcases le_total b d with hbd | hdb
  · simp only [sup_eq_right.mpr hac, sup_eq_right.mpr hbd, inf_eq_left.mpr hac,
      inf_eq_left.mpr hbd]
    linarith
  · simp only [sup_eq_right.mpr hac, sup_eq_left.mpr hdb, inf_eq_left.mpr hac,
      inf_eq_right.mpr hdb]
    nlinarith [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hdb)]
  · simp only [sup_eq_left.mpr hca, sup_eq_right.mpr hbd, inf_eq_right.mpr hca,
      inf_eq_left.mpr hbd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hca) (sub_nonneg.mpr hbd)]
  · simp only [sup_eq_left.mpr hca, sup_eq_left.mpr hdb, inf_eq_right.mpr hca,
      inf_eq_right.mpr hdb]
    linarith

theorem complementaryInputs_increasingDifferences ⦃x y : ℤ × ℤ⦄ ⦃t t' : ℤ⦄ (hxy : x ≤ y)
    (ht : t ≤ t') :
    complementaryInputs y t + complementaryInputs x t' ≤
      complementaryInputs y t' + complementaryInputs x t := by
  simp only [complementaryInputs]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy.1) (sub_nonneg.mpr ht)]

/-- A higher net return raises the optimal input bundles in the strong set order. -/
theorem complementaryInputs_strongSetLE {t t' : ℤ} (ht : t ≤ t') :
    StrongSetLE (ChoiceFunction.ofValue (complementaryInputs · t) inputBox)
      (ChoiceFunction.ofValue (complementaryInputs · t') inputBox) :=
  strongSetLE_ofValue_of_supermodular complementaryInputs_supermodular
    complementaryInputs_increasingDifferences ht (strongSetLE_Icc le_rfl le_rfl)

/-- A jointly supermodular objective on `ℤ × ℤ`: the action `x` and the parameter `t` are
complements. -/
example {t t' : ℤ} (ht : t ≤ t') :
    StrongSetLE (ChoiceFunction.ofValue (fun x : ℤ ↦ x * t) (Set.Icc 0 10))
      (ChoiceFunction.ofValue (fun x : ℤ ↦ x * t') (Set.Icc 0 10)) := by
  refine strongSetLE_ofValue_of_supermodular_prod (g := fun p : ℤ × ℤ ↦ p.1 * p.2)
    (fun ⟨a, s⟩ ⟨c, r⟩ ↦ ?_) ht (strongSetLE_Icc le_rfl le_rfl)
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total a c with hac | hca <;> rcases le_total s r with hsr | hrs
  · simp only [sup_eq_right.mpr hac, sup_eq_right.mpr hsr, inf_eq_left.mpr hac,
      inf_eq_left.mpr hsr]
    linarith
  · simp only [sup_eq_right.mpr hac, sup_eq_left.mpr hrs, inf_eq_left.mpr hac,
      inf_eq_right.mpr hrs]
    nlinarith [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hrs)]
  · simp only [sup_eq_left.mpr hca, sup_eq_right.mpr hsr, inf_eq_right.mpr hca,
      inf_eq_left.mpr hsr]
    nlinarith [mul_nonneg (sub_nonneg.mpr hca) (sub_nonneg.mpr hsr)]
  · simp only [sup_eq_left.mpr hca, sup_eq_left.mpr hrs, inf_eq_right.mpr hca,
      inf_eq_right.mpr hrs]
    linarith


/-! ## Optimal policies consistent with observed input choices -/

private def inputPreference (t : ℤ) : CompletePreference (ℤ × ℤ) :=
  CompletePreference.ofUtility (complementaryInputs · t)

private def observedReturns : Set ℤ := {(-11 : ℤ), -9}

private def switchInputs (cutoff t : ℤ) : ℤ × ℤ :=
  if cutoff ≤ t then (10, 10) else (0, 5)

private def fitsInputObservations (z : ℤ → ℤ × ℤ) : Prop :=
  Monotone z ∧ Set.EqOn z (switchInputs (-9)) observedReturns ∧
    ∀ t, z t ∈ maximizers (inputPreference t) inputBox

private theorem lowInputs_optimal {t : ℤ} (ht : t ≤ -10) :
    (0, 5) ∈ maximizers (inputPreference t) inputBox := by
  refine (mem_maximizers _).2 ⟨?_, ?_⟩
  · norm_num [inputBox, Set.mem_Icc, Prod.le_def]
  · intro a ha
    have h1 : 0 ≤ a.1 := ha.1.1
    have h2 : a.2 ≤ 10 := ha.2.2
    change a.1 * a.2 + t * a.1 ≤ (0 : ℤ) * 5 + t * 0
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos h1 (show a.2 + t ≤ 0 by omega)]

private theorem highInputs_optimal {t : ℤ} (ht : -10 ≤ t) :
    (10, 10) ∈ maximizers (inputPreference t) inputBox := by
  refine (mem_maximizers _).2 ⟨?_, ?_⟩
  · norm_num [inputBox, Set.mem_Icc, Prod.le_def]
  · intro a ha
    have h1 : 0 ≤ a.1 := ha.1.1
    have h2 : a.1 ≤ 10 := ha.2.1
    have h3 : a.2 ≤ 10 := ha.2.2
    change a.1 * a.2 + t * a.1 ≤ (10 : ℤ) * 10 + t * 10
    have hm := mul_le_mul_of_nonneg_left (show a.2 + t ≤ 10 + t by omega) h1
    have hn := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 10 + t by omega)
    nlinarith only [hm, hn]

private theorem switchInputs_monotone (cutoff : ℤ) : Monotone (switchInputs cutoff) := by
  intro s t hst
  by_cases hs : cutoff ≤ s
  · simp [switchInputs, hs, hs.trans hst]
  · by_cases ht : cutoff ≤ t
    · norm_num [switchInputs, hs, ht, Prod.le_def]
    · simp [switchInputs, hs, ht]

private theorem switchInputs_fits {cutoff : ℤ} (h₁ : -10 ≤ cutoff) (h₂ : cutoff ≤ -9) :
    switchInputs cutoff ∈ {z | fitsInputObservations z} := by
  refine ⟨switchInputs_monotone _, ?_, ?_⟩
  · intro t ht
    simp only [observedReturns, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · simp [switchInputs, show ¬ cutoff ≤ (-11 : ℤ) by omega]
    · simp [switchInputs, h₂]
  · intro t
    by_cases ht : cutoff ≤ t
    · simpa only [switchInputs, ite_eq_left ht] using highInputs_optimal (h₁.trans ht)
    · simpa only [switchInputs, ite_eq_right ht] using lowInputs_optimal (t := t) (by omega)

private theorem inputChoices_iff (x : ℤ × ℤ) :
    (∃ z, fitsInputObservations z ∧ z (-10) = x) ↔
      x ∈ maximizers (inputPreference (-10)) inputBox ∩ Set.Icc (0, 5) (10, 10) := by
  have hq (t : ℤ) : Quasisupermodular (inputPreference t : Preference (ℤ × ℤ)) :=
    quasisupermodular_ofUtility_of_supermodular (complementaryInputs_supermodular t)
  have hc : SingleCrossing (fun t ↦ (inputPreference t : Preference (ℤ × ℤ))) :=
    singleCrossing_ofUtility_of_increasingDifferences complementaryInputs_increasingDifferences
  have hS ⦃s t : ℤ⦄ (_ : s ≤ t) : StrongSetLE inputBox inputBox :=
    strongSetLE_Icc le_rfl le_rfl
  have hfin : inputBox.Finite := Set.finite_Icc _ _
  have hne : inputBox.Nonempty := ⟨(0, 5), by norm_num [inputBox, Set.mem_Icc, Prod.le_def]⟩
  have hlate : switchInputs (-9) ∈ {z | fitsInputObservations z} :=
    switchInputs_fits (by decide) le_rfl
  have hearly : switchInputs (-10) ∈ {z | fitsInputObservations z} :=
    switchInputs_fits le_rfl (by decide)
  have hobs := fun t (_ : t ∈ observedReturns) ↦ hlate.2.2 t
  obtain ⟨lo, hlo⟩ := exists_least_monotone_maximizer_extension hq hc @hS
    (fun _ ↦ hfin) (fun _ ↦ hne) (hlate.1.monotoneOn (s := observedReturns)) hobs
  obtain ⟨hi, hhi⟩ := exists_greatest_monotone_maximizer_extension hq hc @hS
    (fun _ ↦ hfin) (fun _ ↦ hne) (hlate.1.monotoneOn (s := observedReturns)) hobs
  -- The two cutoff policies attain the bounds imposed by the observations at the middle return.
  have hloValue : lo (-10) = (0, 5) := by
    refine le_antisymm (by simpa [switchInputs] using hlo.2 hlate (-10)) ?_
    have h := hlo.1.1 (show (-11 : ℤ) ≤ -10 by decide)
    have heq := hlo.1.2.1 (show (-11 : ℤ) ∈ observedReturns by simp [observedReturns])
    simpa [heq, switchInputs] using h
  have hhiValue : hi (-10) = (10, 10) := by
    refine le_antisymm ?_ (by simpa [switchInputs] using hhi.2 hearly (-10))
    have h := hhi.1.1 (show (-10 : ℤ) ≤ -9 by decide)
    have heq := hhi.1.2.1 (show (-9 : ℤ) ∈ observedReturns by simp [observedReturns])
    simpa [heq, switchInputs] using h
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz.2.2 _, by simpa only [hloValue] using hlo.2 hz (-10),
      by simpa only [hhiValue] using hhi.2 hz (-10)⟩
  · rintro ⟨hx, hlow, hhigh⟩
    have hlow' : lo (-10) ≤ x := by simpa only [hloValue] using hlow
    have hhigh' : x ≤ hi (-10) := by simpa only [hhiValue] using hhigh
    obtain ⟨z, hz, heq, hopt, hzValue⟩ :=
      (exists_monotone_maximizer_eq_iff hq hc @hS hlo.1.1 hlo.1.2.1 hlo.1.2.2 (-10) x).2
        ⟨hx, fun s hs hst ↦ (hlo.1.2.1 hs).symm.le.trans ((hlo.1.1 hst).trans hlow'),
          fun s hs hts ↦ hhigh'.trans ((hhi.1.1 hts).trans (hhi.1.2.1 hs).le)⟩
    exact ⟨z, ⟨hz, heq, hopt⟩, hzValue⟩

/-- If a monotone optimal input policy chooses `(0, 5)` at return `-11` and `(10, 10)` at
return `-9`, its possible choices at return `-10` are the maximizers in the interval bounded by
the two observed bundles. Both bounds are attained by compatible policies. -/
example (x : ℤ × ℤ) :
    (∃ z : ℤ → ℤ × ℤ, Monotone z ∧ z (-11) = (0, 5) ∧ z (-9) = (10, 10) ∧
      (∀ t, z t ∈ maximizers (inputPreference t) inputBox) ∧ z (-10) = x) ↔
      x ∈ maximizers (inputPreference (-10)) inputBox ∩ Set.Icc (0, 5) (10, 10) := by
  rw [← inputChoices_iff]
  simp [fitsInputObservations, Set.EqOn, observedReturns, switchInputs, and_assoc]

/-- The interval alone also contains `(1, 5)`, a bundle with strictly lower profit than `(0, 5)`.
No compatible optimal policy chooses it at return `-10`. -/
example : (1, 5) ∈ Set.Icc ((0, 5) : ℤ × ℤ) (10, 10) ∧
    ¬ ∃ z, fitsInputObservations z ∧ z (-10) = (1, 5) := by
  refine ⟨by norm_num [Set.mem_Icc, Prod.le_def], ?_⟩
  rw [inputChoices_iff]
  rintro ⟨h, -⟩
  have hfeas : ((0, 5) : ℤ × ℤ) ∈ inputBox := by
    norm_num [inputBox, Set.mem_Icc, Prod.le_def]
  have hle := ((mem_maximizers _).1 h).2 (0, 5) hfeas
  change complementaryInputs (0, 5) (-10) ≤ complementaryInputs (1, 5) (-10) at hle
  norm_num [complementaryInputs] at hle

end MathEconLibExamples.ComparativeStatics.Topkis
