/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.SharedStudy
import Mathlib.Tactic.Linarith

/-!
# Research paid from the construction budget

The original menu contains the bundles affordable before the study. A single
fee reduces the construction budget in every report and enters welfare once.
Each candidate cutoff is an actual construction bill. Only two numbers matter
at that cutoff: budget headroom and the gain over the best original fixed plan.

This extends MathEconLib #1699 to endogenous feasible menus. See #1726.
-/

@[expose] public noncomputable section

namespace MathEconLib.Optimization.StudyDisplacement

open Probability SharedStudy ServiceCover

variable {I T : Type*} [Fintype T] (π : FinDist T) (g : T → I → ℝ) (c : I → ℝ)
  {F : Finset (Finset I)} (h : F.Nonempty) (B : ℝ)

/-- The policy must fit the remaining budget in every report and recover the
study price in expectation relative to the best fixed plan at the original budget. -/
def Pays (p : ℝ) : Prop :=
  ∃ b : T → Finset I, (∀ t, b t ∈ F ∧ cost c (b t) + p ≤ B) ∧
    best c h (prior π g) ≤ π.expect (fun t ↦ ∑ i ∈ b t, (g t i - c i)) - p

/-- The cutoff bundle witnesses nonemptiness, including at exact equality. -/
theorem cutoff_nonempty (s : F) :
    (F.filter fun u ↦ cost c u ≤ cost c s.val).Nonempty :=
  ⟨s.val, Finset.mem_filter.mpr ⟨s.property, le_rfl⟩⟩

/-- Expected informed value when construction costs cannot exceed the bill for `s`. -/
def informed (s : F) : ℝ :=
  π.expect fun t ↦ best c (cutoff_nonempty c s) (g t)

/-- Maximum fee consistent with reserving the cutoff bill and breaking even. -/
def candidate (s : F) : ℝ :=
  min (B - cost c s.val) (informed π g c s - best c h (prior π g))

/-- Finite search over the original construction bills, with no fee grid. -/
def threshold : ℝ := F.attach.sup' h.attach (candidate π g c h B)

/-- A study pays exactly up to the finite cutoff maximum. The forward direction
uses the most expensive bundle chosen by the policy. The reverse direction
implements the informed optimum at a witnessing cutoff. -/
theorem pays_iff (p : ℝ) :
    Pays π g c h B p ↔ p ≤ threshold π g c h B := by
  rw [threshold, Finset.le_sup'_iff]
  constructor
  · rintro ⟨b, hb, hp⟩
    have hn : (Finset.univ : Finset T).Nonempty := by
      by_contra he
      have hu := Finset.not_nonempty_iff_eq_empty.mp he
      have hz := π.sum_one
      rw [hu, Finset.sum_empty] at hz
      exact zero_ne_one hz
    obtain ⟨t, _, ht⟩ := Finset.univ.exists_max_image (fun a ↦ cost c (b a)) hn
    let s : F := ⟨b t, (hb t).1⟩
    refine ⟨s, Finset.mem_attach _ _, le_min ?_ ?_⟩
    · exact le_sub_iff_add_le.mpr ((add_comm _ _).trans_le (hb t).2)
    · have hu : π.expect (fun a ↦ ∑ i ∈ b a, (g a i - c i)) ≤ informed π g c s :=
        (informed_optimum π g c (cutoff_nonempty c s)).2
          ⟨b, fun a ↦ Finset.mem_filter.mpr ⟨(hb a).1, ht a (Finset.mem_univ a)⟩, rfl⟩
      linarith
  · rintro ⟨s, _, hs⟩
    obtain ⟨hr, hv⟩ := le_min_iff.mp hs
    obtain ⟨b, hb, he⟩ := (informed_optimum π g c (cutoff_nonempty c s)).1
    refine ⟨b, fun t ↦ ?_, ?_⟩
    · obtain ⟨hm, hc⟩ := Finset.mem_filter.mp (hb t)
      exact ⟨hm, by linarith⟩
    · change p ≤ informed π g c s - best c h (prior π g) at hv
      unfold informed at hv
      rw [he]
      linarith

/-- The endpoint is included even if every higher price displaces a project. -/
theorem attained : IsGreatest {p | Pays π g c h B p} (threshold π g c h B) :=
  ⟨(pays_iff π g c h B _).mpr le_rfl, fun p hp ↦ (pays_iff π g c h B p).mp hp⟩

/-- If the original menu fits, ignoring the study is feasible at zero price. -/
theorem threshold_nonneg (hB : ∀ s ∈ F, cost c s ≤ B) :
    0 ≤ threshold π g c h B := by
  obtain ⟨s, hs, he⟩ := (fixed_optimum π g c h).1
  exact (pays_iff π g c h B 0).mp
    ⟨fun _ ↦ s, fun _ ↦ ⟨hs, by simpa using hB s hs⟩, by simpa using he.symm.le⟩

/-- Sharing the budget cannot increase willingness to pay. -/
theorem threshold_le_fee : threshold π g c h B ≤ fee π g c h := by
  obtain ⟨b, hb, hp⟩ := (attained π g c h B).1
  exact (study_pays_iff π g c h _).mp ⟨b, fun t ↦ (hb t).1, hp⟩

/-- The separate-budget fee survives precisely when a full-value informed policy
still fits after paying that fee. It suffices that one optimal policy fits. -/
theorem threshold_eq_fee_iff :
    threshold π g c h B = fee π g c h ↔
    ∃ b : T → Finset I, (∀ t, b t ∈ F ∧ cost c (b t) + fee π g c h ≤ B) ∧
      π.expect (fun t ↦ ∑ i ∈ b t, (g t i - c i)) = π.expect (fun t ↦ best c h (g t)) := by
  constructor
  · intro he
    obtain ⟨b, hb, hp⟩ := (pays_iff π g c h B _).mpr he.ge
    refine ⟨b, hb, le_antisymm ((informed_optimum π g c h).2
      ⟨b, fun t ↦ (hb t).1, rfl⟩) ?_⟩
    unfold fee at hp
    linarith
  · rintro ⟨b, hb, he⟩
    refine le_antisymm (threshold_le_fee π g c h B) ((pays_iff π g c h B _).mp ⟨b, hb, ?_⟩)
    rw [he]
    unfold fee
    linarith

/-- Expected loss of informed investment value from reserving the fee. -/
def displacement (p : ℝ) (hr : (F.filter fun s ↦ cost c s + p ≤ B).Nonempty) : ℝ :=
  π.expect (fun t ↦ best c h (g t)) - π.expect (fun t ↦ best c hr (g t))

/-- A smaller menu cannot improve the informed optimum. -/
theorem displacement_nonneg (p : ℝ) (hr : (F.filter fun s ↦ cost c s + p ≤ B).Nonempty) :
    0 ≤ displacement π g c h B p hr := by
  apply sub_nonneg.mpr
  apply π.expect_mono
  intro t
  exact Finset.sup'_le hr _ fun s hs ↦
    Finset.le_sup' (fun u ↦ ∑ i ∈ u, (g t i - c i)) (Finset.mem_filter.mp hs).1

/-- At a proposed price, compare the direct fee plus displaced investment
value to the original information value. An empty residual menu rules out purchase. -/
theorem pays_iff_displacement (p : ℝ)
    (hr : (F.filter fun s ↦ cost c s + p ≤ B).Nonempty) :
    Pays π g c h B p ↔ p + displacement π g c h B p hr ≤ fee π g c h := by
  unfold displacement fee
  constructor
  · rintro ⟨b, hb, hp⟩
    have hu : π.expect (fun t ↦ ∑ i ∈ b t, (g t i - c i)) ≤
        π.expect (fun t ↦ best c hr (g t)) :=
      (informed_optimum π g c hr).2 ⟨b, fun t ↦ Finset.mem_filter.mpr (hb t), rfl⟩
    linarith
  · intro hp
    obtain ⟨b, hb, he⟩ := (informed_optimum π g c hr).1
    exact ⟨b, fun t ↦ Finset.mem_filter.mp (hb t), by rw [he]; linarith⟩

end MathEconLib.Optimization.StudyDisplacement
