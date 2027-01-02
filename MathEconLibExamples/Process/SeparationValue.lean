/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Value of a more selective separator

With pure product P and inert feed fraction a, write load = aP and let e be
the attainable purge assay ceiling minus a. The inert balance imposes
e * purge ≥ load. A larger e means better enrichment at fixed feed composition.
The total tail stream, return capacity and per-unit margin are held fixed.
The margin is avoided feed and disposal expense less return cost.
-/

@[expose] public section

namespace MathEconLibExamples.SeparationValue

open MathEconLib MathEconLib.Preferences

/-- Nonnegative return within capacity and the inert balance. -/
def feasible (load tailMass cap e : ℝ) : Set ℝ :=
  {r | 0 ≤ r ∧ r ≤ cap ∧ load ≤ (tailMass - r) * e}

/-- Maximum return at a positive enrichment spread. -/
noncomputable def limit (load tailMass cap e : ℝ) : ℝ :=
  min cap (tailMass - load / e)

/-- Best operating savings relative to no return, before the investment fee. -/
noncomputable def value (load tailMass cap e margin : ℝ) : ℝ :=
  max 0 margin * limit load tailMass cap e

variable {L T K e f m : ℝ}

theorem feasible_iff (he : 0 < e) (r : ℝ) :
    r ∈ feasible L T K e ↔ r ∈ Set.Icc 0 (limit L T K e) := by
  simp only [feasible, Set.mem_ofPred_eq, Set.mem_Icc, limit, le_min_iff,
    ← div_le_iff₀ he]
  constructor
  · rintro ⟨h, k, l⟩
    exact ⟨h, k, by linarith⟩
  · rintro ⟨h, k, l⟩
    exact ⟨h, k, by linarith⟩

/-- An optimal return exists and attains the stated operating value. -/
theorem attained (he : 0 < e) (h : 0 ≤ limit L T K e) (m : ℝ) :
    ∃ r ∈ Choice.maximizers (Preference.ofUtility fun x ↦ m * x) (feasible L T K e),
      m * r = value L T K e m := by
  rcases le_total 0 m with hm | hm
  · refine ⟨limit L T K e, ?_, by simp [value, max_eq_right hm]⟩
    rw [Choice.mem_maximizers_ofUtility]
    exact ⟨(feasible_iff he _).mpr ⟨h, le_rfl⟩, fun y hy ↦
      mul_le_mul_of_nonneg_left ((feasible_iff he y).mp hy).2 hm⟩
  · refine ⟨0, ?_, by simp [value, max_eq_left hm]⟩
    rw [Choice.mem_maximizers_ofUtility]
    exact ⟨(feasible_iff he _).mpr ⟨le_rfl, h⟩, fun y hy ↦
      mul_le_mul_of_nonpos_left ((feasible_iff he y).mp hy).1 hm⟩

/-- Improved enrichment preserves feasibility of the incumbent design. -/
theorem limit_mono (hL : 0 ≤ L) (he : 0 < e) (hef : e ≤ f) (T K : ℝ) :
    limit L T K e ≤ limit L T K f :=
  min_le_min_left _ (sub_le_sub_left (div_le_div_of_nonneg_left hL he hef) _)

/-- The gain is the positive margin times the smaller of freed mass and spare capacity. -/
theorem upgrade_gain (hL : 0 ≤ L) (he : 0 < e) (hef : e ≤ f) (T K m : ℝ) :
    value L T K f m - value L T K e m =
      max 0 m * min (L / e - L / f) (max 0 (K - (T - L / e))) := by
  have hd := div_le_div_of_nonneg_left hL he hef
  unfold value limit
  rw [← mul_sub]
  congr 1
  rcases le_total K (T - L / e) with h | h
  · rw [min_eq_left h, min_eq_left (show K ≤ T - L / f by linarith),
      max_eq_left (by linarith : K - (T - L / e) ≤ 0), min_eq_right (sub_nonneg.mpr hd)]
    ring
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    rcases le_total K (T - L / f) with k | k
    · rw [min_eq_left k, min_eq_right (by linarith : K - (T - L / e) ≤ L / e - L / f)]
    · rw [min_eq_right k, min_eq_left (by linarith : L / e - L / f ≤ K - (T - L / e))]
      ring

/-- Exact fee test against the best incumbent, with a feasible upgraded witness. -/
theorem worthwhile_iff (hL : 0 ≤ L) (he : 0 < e) (hef : e ≤ f)
    (h : 0 ≤ limit L T K e) (fee : ℝ) :
    (∃ r ∈ feasible L T K f, value L T K e m < m * r - fee) ↔
      fee < max 0 m * min (L / e - L / f) (max 0 (K - (T - L / e))) := by
  rw [← upgrade_gain hL he hef T K m]
  obtain ⟨r, hr, hv⟩ := attained (he.trans_le hef) (h.trans (limit_mono hL he hef T K)) m
  rw [Choice.mem_maximizers_ofUtility] at hr
  constructor
  · rintro ⟨s, hs, hx⟩
    have hu : m * s ≤ m * r := hr.2 hs
    linarith
  · intro hx
    exact ⟨r, hr.1, by linarith⟩

/-- With a positive load, strict enrichment creates value exactly when both
return margin and unused capacity are positive. -/
theorem strict_gain_iff (hL : 0 < L) (he : 0 < e) (hef : e < f) :
    value L T K e m < value L T K f m ↔ 0 < m ∧ T - L / e < K := by
  have hd := sub_pos.mpr (div_lt_div_of_pos_left hL he hef)
  rw [← sub_pos, upgrade_gain hL.le he hef.le T K m]
  constructor
  · intro h
    have h₁ := pos_of_mul_pos_left h (le_min hd.le (le_max_left _ _))
    have h₂ := pos_of_mul_pos_right h (le_max_left _ _)
    exact ⟨(lt_max_iff.mp h₁).resolve_left (lt_irrefl _),
      sub_pos.mp ((lt_max_iff.mp (lt_min_iff.mp h₂).2).resolve_left (lt_irrefl _))⟩
  · rintro ⟨hm, hk⟩
    exact mul_pos (hm.trans_le (le_max_right _ _))
      (lt_min hd ((sub_pos.mpr hk).trans_le (le_max_right _ _)))

/-- A one-unit purge saving produces only half a unit of additional return. -/
example : value 0.8 4 2.5 0.8 6 - value 0.8 4 2.5 0.4 6 = 3 := by
  norm_num [value, limit, min_def, max_def]

end MathEconLibExamples.SeparationValue
