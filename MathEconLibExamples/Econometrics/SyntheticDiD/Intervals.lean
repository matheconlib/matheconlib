/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.JointTies
public import MathEconLibExamples.Econometrics.SyntheticDiD.LinearPrograms
import Mathlib.Tactic.Linarith

/-!
# The interval of exactly fitted synthetic DiD estimates

Nonnegative penalties make each axis's fitted contrast range a closed interval.
The joint-tie identity expresses every estimate as the sum of the two axis
contrasts minus the anchor contrast. Every intermediate sum is attainable.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

/-- Sums of two closed intervals, translated by a fixed anchor, fill a closed interval. -/
theorem interval_add_sub_iff {a b c d k θ : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc c d, x + y - k = θ) ↔
      θ ∈ Set.Icc (a + c - k) (b + d - k) := by
  constructor
  · rintro ⟨x, hx, y, hy, he⟩
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · intro hθ
    have hxa : a ≤ max a (θ + k - d) := le_max_left _ _
    have hxd : θ + k - d ≤ max a (θ + k - d) := le_max_right _ _
    have hxb : max a (θ + k - d) ≤ b := max_le hab (by linarith [hθ.2])
    have hxc : max a (θ + k - d) ≤ θ + k - c :=
      max_le (by linarith [hθ.1]) (by linarith)
    refine ⟨max a (θ + k - d), ⟨hxa, hxb⟩, θ + k - max a (θ + k - d), ?_, ?_⟩
    · constructor <;> linarith
    · linarith

/-- For nonnegative penalties, all exactly fitted estimates form a nonempty closed interval. -/
theorem estimates_eq_Icc {C I B A : Type*}
    [Fintype C] [Fintype I] [Fintype B] [Fintype A] [Nonempty C] [Nonempty B]
    (ν : FinDist I) (π : FinDist A) (Y : Panel C I B A)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ estimates ν π Y r s = Set.Icc lo hi := by
  classical
  obtain ⟨θ₀, ω, l, a, b, hw, hl, _⟩ := estimates_nonempty ν π Y r s
  obtain ⟨ulo, uhi, hu, hunit⟩ :=
    fit_range hr hw (Classical.choice inferInstance : B) (unitPayoff ν l π Y)
  obtain ⟨tlo, thi, ht, htime⟩ :=
    fit_range hs hl (Classical.choice inferInstance : C) (timePayoff ω ν π Y)
  have hunit' : (fun w : FinDist C ↦ contrast w ν l π Y) ''
      {w | ∃ a', unitFit ν Y r w a'} = Set.Icc ulo uhi := by
    simpa only [unitFit, contrast_eq_unit] using hunit
  have htime' : (fun v : FinDist B ↦ contrast ω ν v π Y) ''
      {v | ∃ b', timeFit π Y s v b'} = Set.Icc tlo thi := by
    simpa only [timeFit, contrast_eq_time] using htime
  refine ⟨ulo + tlo - contrast ω ν l π Y, uhi + thi - contrast ω ν l π Y,
    by linarith, ?_⟩
  ext θ
  rw [mem_estimates_joint_iff ω hs hl, ← interval_add_sub_iff hu ht]
  constructor
  · rintro ⟨w, v, hw', hv', he⟩
    refine ⟨contrast w ν l π Y, ?_, contrast ω ν v π Y, ?_, he⟩
    · rw [← hunit']
      exact ⟨w, hw', rfl⟩
    · rw [← htime']
      exact ⟨v, hv', rfl⟩
  · rintro ⟨x, hx, y, hy, he⟩
    rw [← hunit'] at hx
    rw [← htime'] at hy
    obtain ⟨w, hw', rfl⟩ := hx
    obtain ⟨v, hv', rfl⟩ := hy
    exact ⟨w, v, hw', hv', he⟩

end MathEconLib.Examples.Econometrics.SyntheticDiD
