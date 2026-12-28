/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Identification.InformationBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Survey follow-up and auditing under a common budget

Minimize a policy-weighted sum of marginal interval widths. A successful survey
resolves a missing observation. A validation purchase tightens certified caps
on the two reporting errors at a fixed reported participation share. Purchases
have known effects. Each width reduction is counted only once.

The endpoint calculations use worst-case bounds as in Manski, *Partial Identification
of Probability Distributions* (2003), and the misclassification setting of Molinari,
*Partial identification of probability distributions with misclassified data* (2008).
No prior over hidden outcomes or sampling model is needed.
-/

public section

namespace MathEconLib.Identification.SurveyAudit

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {q a b a' b' : K}

omit [IsStrictOrderedRing K] [LinearOrder K] in
/-- Resolving a record removes its weighted band regardless of the revealed value
or of the other contributions to the two endpoints. -/
theorem survey_gain (L U w l u y : K) :
    ((U + w * u) - (L + w * l)) - ((U + w * y) - (L + w * y)) = w * (u - l) := by
  ring

/-- Tightening the false-positive cap raises the lower endpoint weakly. -/
theorem floor_mono (hq : q ≤ 1) (ha : a < 1) (h : a' ≤ a) :
    max 0 ((q - a) / (1 - a)) ≤ max 0 ((q - a') / (1 - a')) := by
  apply max_le_max le_rfl
  rw [div_le_div_iff₀ (sub_pos.mpr ha) (sub_pos.mpr (h.trans_lt ha))]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hq)]

/-- Tightening the false-negative cap lowers the upper endpoint weakly. -/
theorem ceiling_mono (hq : 0 ≤ q) (hb : b < 1) (h : b' ≤ b) :
    min 1 (q / (1 - b')) ≤ min 1 (q / (1 - b)) := by
  apply min_le_min le_rfl
  rw [div_le_div_iff₀ (sub_pos.mpr (h.trans_lt hb)) (sub_pos.mpr hb)]
  linarith only [mul_nonneg hq (sub_nonneg.mpr h)]

/-- Exact audit gain, split by error direction even at clipped endpoints. -/
theorem audit_gain (hq : 0 ≤ q) (hq' : q ≤ 1) (ha : a < 1) (hb : b < 1)
    (h : a' ≤ a) (k : b' ≤ b) :
    let L := max 0 ((q - a) / (1 - a))
    let U := min 1 (q / (1 - b))
    let L' := max 0 ((q - a') / (1 - a'))
    let U' := min 1 (q / (1 - b'))
    (U - L) - (U' - L') = (L' - L) + (U - U') ∧ 0 ≤ L' - L ∧ 0 ≤ U - U' := by
  exact ⟨by ring, sub_nonneg.mpr (floor_mono hq' ha h), sub_nonneg.mpr (ceiling_mono hq hb k)⟩

/-- With equal costs, eliminating false positives beats eliminating false negatives
weakly exactly when the reported share lies above the midpoint of the initial band.
The same condition works for asymmetric caps. -/
theorem direction (hq : 0 ≤ q) (hq' : q ≤ 1) (a b : K) :
    min 1 (q / (1 - b)) - max 0 ((q - 0) / (1 - 0)) ≤
      min 1 (q / (1 - 0)) - max 0 ((q - a) / (1 - a)) ↔
      min 1 (q / (1 - b)) + max 0 ((q - a) / (1 - a)) ≤ 2 * q := by
  simp only [sub_zero, div_one, max_eq_right hq, min_eq_right hq']
  constructor <;> intro h <;> linarith

variable {ι : Type*} [DecidableEq ι] {s x : Finset ι} {c g d e : ι → K} {B v : K}

omit [IsStrictOrderedRing K] [LinearOrder K] in
/-- Residual loss is initial loss minus the reductions on purchased offers.
Here d and e are the contributions before and after purchase. -/
theorem residual (hx : x ⊆ s) (hg : ∀ i ∈ s, d i - e i = g i) :
    (∑ i ∈ s, if i ∈ x then e i else d i) = s.sum d - x.sum g := by
  have h : s ∩ x = x := Finset.inter_eq_right.mpr hx
  calc
    _ = ∑ i ∈ s, (d i - if i ∈ x then g i else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      by_cases hm : i ∈ x
      · simp only [ite_eq_left hm, ← hg i hi, sub_sub_cancel]
      · simp [hm]
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, h]

/-- An attained budget frontier gives the exact minimum residual uncertainty,
including a purchase plan that realizes it. -/
theorem minimum (hg : ∀ i ∈ s, d i - e i = g i)
    (hv : IsGreatest ((fun t : Finset ι ↦ t.sum g) '' {t | t ⊆ s ∧ t.sum c ≤ B}) v) :
    IsLeast ((fun t : Finset ι ↦ ∑ i ∈ s, if i ∈ t then e i else d i) ''
      {t | t ⊆ s ∧ t.sum c ≤ B}) (s.sum d - v) := by
  obtain ⟨t, ⟨ht, hb⟩, rfl⟩ := hv.1
  refine ⟨⟨t, ⟨ht, hb⟩, residual ht hg⟩, ?_⟩
  rintro _ ⟨y, ⟨hy, hc⟩, rfl⟩
  dsimp only
  rw [residual hy hg]
  exact sub_le_sub le_rfl (hv.2 ⟨y, ⟨hy, hc⟩, rfl⟩)

/-- Optimize survey follow-ups and audits together. A survey-only offer has
zero audit weight r. An audit-only offer has zero survey weight w. A bundle
can have both. L and U denote the original reporting bounds, and L' and U'
the certified bounds after purchase. This identity also allows signed gains,
so the algebra needs no cap restrictions. For valid tightening see audit_gain. -/
theorem mixed (s : Finset ι) (c w l u r L U L' U' : ι → K) (hB : 0 ≤ B) :
    let d := fun i ↦ w i * (u i - l i) + r i * (U i - L i)
    let e := fun i ↦ r i * (U' i - L' i)
    let g := fun i ↦ w i * (u i - l i) + r i * ((L' i - L i) + (U i - U' i))
    ∃ t : Finset ι, (t ⊆ s ∧ t.sum c ≤ B) ∧
      IsGreatest ((fun x : Finset ι ↦ x.sum g) '' {x | x ⊆ s ∧ x.sum c ≤ B}) (t.sum g) ∧
      IsLeast ((fun x : Finset ι ↦ ∑ i ∈ s, if i ∈ x then e i else d i) ''
        {x | x ⊆ s ∧ x.sum c ≤ B}) (∑ i ∈ s, if i ∈ t then e i else d i) := by
  intro d e g
  have hg : ∀ i ∈ s, d i - e i = g i := by
    intro i _
    dsimp [d, e, g]
    ring
  obtain ⟨v, hv⟩ := InformationBudget.attain s c g hB
  obtain ⟨t, ht, rfl⟩ := hv.1
  refine ⟨t, ht, hv, ?_⟩
  rw [residual ht.1 hg]
  exact minimum hg hv

end MathEconLib.Identification.SurveyAudit
