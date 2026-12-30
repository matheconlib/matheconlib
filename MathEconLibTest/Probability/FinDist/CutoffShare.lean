/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

import MathEconLib

/-!
# Public API and boundary cases for cutoff participation

Check that one common return suffices, even when no endpoint can yield the target share.
-/

open MathEconLib.Probability

namespace MathEconLibTest.Probability.CutoffShare

variable {α : Type*} [Fintype α] (d : FinDist α) (c : α → ℝ)

example {t p : ℝ} :
    (∃ b : α → ℝ, (∀ a, b a ∈ Set.Icc 0 1 ∧ (c a < t → b a = 1) ∧ (t < c a → b a = 0)) ∧
      d.expect b = p) ↔
      p ∈ Set.Icc (d.probEvent {a | c a < t}) (d.probEvent {a | c a ≤ t}) :=
  d.exists_cutoff_share_iff c

example {l u p : ℝ} (hlu : l ≤ u) :
    (∃ t ∈ Set.Icc l u, ∃ b : α → ℝ,
      (∀ a, b a ∈ Set.Icc 0 1 ∧ (c a < t → b a = 1) ∧ (t < c a → b a = 0)) ∧
      d.expect b = p) ↔
      p ∈ Set.Icc (d.probEvent {a | c a < l}) (d.probEvent {a | c a ≤ u}) :=
  d.exists_cutoff_share_Icc_iff c hlu

-- Every type has the same cost. Only an interior return can induce half participation.
example : ∃ t ∈ Set.Icc (0 : ℝ) 2, ∃ b : α → ℝ,
    (∀ a, b a ∈ Set.Icc 0 1 ∧ (1 < t → b a = 1) ∧ (t < 1 → b a = 0)) ∧
    d.expect b = 1 / 2 := by
  apply (d.exists_cutoff_share_Icc_iff (fun _ ↦ 1) (by norm_num : (0 : ℝ) ≤ 2)).mpr
  norm_num [FinDist.probEvent_eq_sum_ite, d.sum_one]

-- A return below every cost has zero tied mass and rules out positive participation.
example {p : ℝ} (hp : 0 < p) :
    ¬ ∃ b : α → ℝ, (∀ a, b a ∈ Set.Icc 0 1 ∧ ((1 : ℝ) < 0 → b a = 1) ∧
      ((0 : ℝ) < 1 → b a = 0)) ∧ d.expect b = p := by
  rw [d.exists_cutoff_share_iff (fun _ ↦ 1) (t := 0)]
  norm_num [FinDist.probEvent_eq_sum_ite, hp.ne']

end MathEconLibTest.Probability.CutoffShare
