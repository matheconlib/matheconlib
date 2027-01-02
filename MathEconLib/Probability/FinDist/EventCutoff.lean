/-
Copyright (c) 2027 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn

import Mathlib.Data.Finset.Max

/-!
# Cutoffs for finite event probabilities

A target share determines a cutoff on the positive-mass support of a finite distribution.
The search underlies the Lorenz cutoff in #774 and Sven Hardy Benson's strict tail cutoff in #2097.
-/

public section

namespace MathEconLib.Probability.FinDist

variable {α β : Type*} [Fintype α] [LinearOrder β]

/-- Every target share in `[0, 1]` lies between the strict and weak cumulative probabilities of
some value on the positive-mass support. For a positive target share the first bound is strict. -/
theorem exists_probEvent_cutoff_on_support (d : FinDist α) (f : α → β) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a ∈ d.support, d.probEvent {b | f b < f a} ≤ p ∧ p ≤ d.probEvent {b | f b ≤ f a} ∧
      (0 < p → d.probEvent {b | f b < f a} < p) := by
  classical
  have event_on_support (s : Set α) [DecidablePred (· ∈ s)] :
      d.probEvent s = ∑ b ∈ d.support, if b ∈ s then d b else 0 := by
    rw [probEvent_eq_sum_ite, support]
    symm
    apply Finset.sum_filter_of_ne
    intro b _ hb
    by_contra! h
    have hzero : d b = 0 := le_antisymm h (d.nonneg b)
    simp [hzero] at hb
  have hs : d.support.Nonempty := by
    obtain ⟨a, ha⟩ := d.exists_pmf_pos
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image d.support f hs
  have hfull : d.probEvent {b | f b ≤ f m} = 1 := by
    rw [event_on_support, ← d.sum_support_pmf]
    exact Finset.sum_congr rfl fun b hb ↦ ite_eq_left (hmax b hb)
  let reaches := d.support.filter (fun a ↦ p ≤ d.probEvent {b | f b ≤ f a})
  have hr : reaches.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, hfull ▸ hp.2⟩⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image reaches f hr
  have ⟨haSupport, haMass⟩ := Finset.mem_filter.mp ha
  let below := d.support.filter (fun b ↦ f b < f a)
  by_cases hb : below.Nonempty
  · obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image below f hb
    have ⟨hbSupport, hbLt⟩ := Finset.mem_filter.mp hb
    have he : d.probEvent {c | f c < f a} = d.probEvent {c | f c ≤ f b} := by
      rw [event_on_support, event_on_support]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hiff : f c < f a ↔ f c ≤ f b :=
        ⟨fun h ↦ hmax c (Finset.mem_filter.mpr ⟨hc, h⟩), fun h ↦ h.trans_lt hbLt⟩
      simp only [Set.mem_ofPred_eq, hiff]
    have hstrict : d.probEvent {c | f c < f a} < p := by
      rw [he]
      exact lt_of_not_ge fun h ↦ hbLt.not_ge (hmin b (Finset.mem_filter.mpr ⟨hbSupport, h⟩))
    exact ⟨a, haSupport, hstrict.le, haMass, fun _ ↦ hstrict⟩
  · have hzero : d.probEvent {c | f c < f a} = 0 := by
      rw [event_on_support]
      exact Finset.sum_eq_zero fun c hc ↦
        ite_eq_right fun h ↦ hb ⟨c, Finset.mem_filter.mpr ⟨hc, h⟩⟩
    refine ⟨a, haSupport, ?_, haMass, ?_⟩
    · simpa only [hzero] using hp.1
    · intro hp0
      simpa only [hzero] using hp0

end MathEconLib.Probability.FinDist
