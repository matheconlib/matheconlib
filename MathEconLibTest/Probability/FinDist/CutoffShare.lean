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

-- At return 1/2 the tied type can supply the remaining one sixth of the total mass.
example :
    let cost : Fin 2 → ℝ := fun a ↦ if a = 0 then 1 / 4 else 1 / 2
    ∃ b : Fin 2 → ℝ,
      (∀ a, b a ∈ Set.Icc 0 1 ∧ (cost a < 1 / 2 → b a = 1) ∧
        (1 / 2 < cost a → b a = 0)) ∧
      (FinDist.uniform (α := Fin 2)).expect b = 2 / 3 := by
  intro cost
  let law : FinDist (Fin 2) := FinDist.uniform
  have bounds : Set.Icc (law.probEvent {a | cost a < 1 / 2})
      (law.probEvent {a | cost a ≤ 1 / 2}) = Set.Icc (1 / 2) 1 := by
    norm_num [law, cost, FinDist.probEvent_eq_sum_ite, FinDist.uniform_pmf, Fin.sum_univ_two]
  apply (law.exists_cutoff_share_iff cost).mpr
  rw [bounds]
  norm_num [Set.mem_Icc]

-- Between the two costs the attainable share is exactly one half.
example (p : ℝ) :
    let cost : Fin 2 → ℝ := fun a ↦ if a = 0 then 1 / 4 else 1 / 2
    (∃ b : Fin 2 → ℝ,
      (∀ a, b a ∈ Set.Icc 0 1 ∧ (cost a < 3 / 8 → b a = 1) ∧
        (3 / 8 < cost a → b a = 0)) ∧
      (FinDist.uniform (α := Fin 2)).expect b = p) ↔ p = 1 / 2 := by
  intro cost
  rw [FinDist.exists_cutoff_share_iff]
  norm_num [cost, FinDist.probEvent_eq_sum_ite, FinDist.uniform_pmf, Fin.sum_univ_two, Set.Icc_self]

-- The attainable cutoff witness realizes the Lorenz bottom mass and gives a
-- lower bound for every fractional rule at that share, even with negative costs.
example {t p : ℝ} (hl : d.probEvent {a | c a < t} ≤ p)
    (hu : p ≤ d.probEvent {a | c a ≤ t}) :
    ∃ u : α → ℝ, d.expect u = p ∧ d.expect (fun a ↦ c a * u a) = d.bottomMass c p ∧
      ∀ b : α → ℝ, (∀ a, b a ∈ Set.Icc 0 1) → d.expect b = p →
        d.bottomMass c p ≤ d.expect (fun a ↦ c a * b a) := by
  obtain ⟨u, hc, he⟩ := (d.exists_cutoff_share_iff c (t := t) (p := p)).mpr ⟨hl, hu⟩
  have atCost : d.expect (fun a ↦ c a * u a) = d.bottomMass c p := by
    have hw (a : α) : c a * u a = t * u a - max (t - c a) 0 := by
      rcases lt_trichotomy (c a) t with h | h | h
      · rw [(hc a).2.1 h, max_eq_left (sub_nonneg.mpr h.le), mul_one, mul_one, sub_sub_cancel]
      · simp [h]
      · simp [(hc a).2.2 h, max_eq_right (sub_nonpos.mpr h.le)]
    have hs : d.expect (fun a ↦ t * u a) = t * d.expect u := d.expect_smul t u
    simp only [hw, FinDist.expect_sub, hs, he, d.bottomMass_cutoff_eq c hl hu, mul_comm t p]
  refine ⟨u, he, atCost, ?_⟩
  intro b hb h
  rw [← atCost]
  exact d.cutoff_cost_le c hc hb (h.trans he.symm)

-- Two profiles may differ at every tied type without changing the total cost.
example (b u : α → ℝ) (hb : ∀ a, b a ∈ Set.Icc 0 1) (hu : ∀ a, u a ∈ Set.Icc 0 1)
    (he : d.expect b = d.expect u) :
    d.expect (fun a ↦ -2 * b a) = d.expect (fun a ↦ -2 * u a) := by
  apply (d.cutoff_cost_eq_iff (fun _ ↦ -2) (t := -2)
    (fun a ↦ ⟨hu a, by simp, by simp⟩) hb he).mpr
  exact fun _ _ h ↦ (h rfl).elim

end MathEconLibTest.Probability.CutoffShare
