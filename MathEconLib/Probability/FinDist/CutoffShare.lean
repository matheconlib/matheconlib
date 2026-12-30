/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.Expect

/-!
# Attainable participation shares under a common cutoff

A type with cost strictly below the common return participates, a type above it abstains,
and an indifferent type may mix. With a finite cost law, the attainable aggregate shares
at a given return fill the jump between the strict and weak cumulative probabilities.
When the return itself can range over a closed interval, **one** return still suffices
for every share between the outer bounds: there is no need to mix over returns.

These statements concern participation, not the cost of the lowest fraction of a population
as in the Lorenz bottom-mass formula. Costs may be negative, tied or have zero probability.
-/

public section

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] (d : FinDist α) (c : α → ℝ)

private theorem expect_event_weight (s : Set α) [DecidablePred (· ∈ s)] :
    d.expect (fun a ↦ if a ∈ s then (1 : ℝ) else 0) = d.probEvent s := by
  simp [expect_eq_sum, probEvent_eq_sum_ite, smul_eq_mul, mul_ite]

/-- At a common return, free mixing exactly at indifference fills the jump in participation. -/
theorem exists_cutoff_share_iff {t p : ℝ} :
    (∃ b : α → ℝ, (∀ a, b a ∈ Set.Icc 0 1 ∧ (c a < t → b a = 1) ∧ (t < c a → b a = 0)) ∧
      d.expect b = p) ↔
      p ∈ Set.Icc (d.probEvent {a | c a < t}) (d.probEvent {a | c a ≤ t}) := by
  let lo : α → ℝ := fun a ↦ if c a < t then 1 else 0
  let hi : α → ℝ := fun a ↦ if c a ≤ t then 1 else 0
  have hlo : d.expect lo = d.probEvent {a | c a < t} := d.expect_event_weight {a | c a < t}
  have hhi : d.expect hi = d.probEvent {a | c a ≤ t} := d.expect_event_weight {a | c a ≤ t}
  rw [← hlo, ← hhi]
  constructor
  · rintro ⟨b, hb, rfl⟩
    constructor
    · apply d.expect_mono
      intro a
      by_cases h : c a < t
      · simp [lo, h, (hb a).2.1 h]
      · simpa [lo, h] using (hb a).1.1
    · apply d.expect_mono
      intro a
      by_cases h : c a ≤ t
      · simpa [hi, h] using (hb a).1.2
      · simp [hi, h, (hb a).2.2 (lt_of_not_ge h)]
  · rintro ⟨hl, hu⟩
    let r := (p - d.expect lo) / (d.expect hi - d.expect lo)
    have hr : r ∈ Set.Icc (0 : ℝ) 1 ∧ r * (d.expect hi - d.expect lo) = p - d.expect lo := by
      rcases (hl.trans hu).eq_or_lt with h | h
      · have hp := le_antisymm hl (hu.trans h.ge)
        simp [r, ← h, hp]
      · have hpos := sub_pos.mpr h
        exact ⟨⟨div_nonneg (sub_nonneg.mpr hl) hpos.le,
          (div_le_one hpos).mpr (by linarith)⟩,
          div_mul_cancel₀ _ hpos.ne'⟩
    refine ⟨lo + r • (hi - lo), ?_, ?_⟩
    · intro a
      rcases lt_trichotomy (c a) t with h | h | h
      · simp [lo, hi, h, h.le]
      · simp [lo, hi, h, hr.1]
      · simp [lo, hi, h.not_ge, h.not_gt]
    · rw [expect_add, expect_smul,
        show d.expect (hi - lo) = _ from d.expect_sub hi lo, smul_eq_mul, hr.2, add_sub_cancel]

/-- A single common return in a given interval can support exactly the shares between
the strict participation probability at the low end and the weak one at the high end. -/
theorem exists_cutoff_share_Icc_iff {l u p : ℝ} (hlu : l ≤ u) :
    (∃ t ∈ Set.Icc l u, ∃ b : α → ℝ,
      (∀ a, b a ∈ Set.Icc 0 1 ∧ (c a < t → b a = 1) ∧ (t < c a → b a = 0)) ∧
      d.expect b = p) ↔
      p ∈ Set.Icc (d.probEvent {a | c a < l}) (d.probEvent {a | c a ≤ u}) := by
  simp_rw [exists_cutoff_share_iff, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨hlt, htu⟩, hlo, hhi⟩
    exact ⟨le_trans (d.probEvent_mono fun _ ha ↦ lt_of_lt_of_le ha hlt) hlo,
      le_trans hhi (d.probEvent_mono fun _ ha ↦ le_trans ha htu)⟩
  · rintro ⟨hl, hu⟩
    -- Choose the first candidate where weak participation reaches the target.
    let s := insert l (insert u (Finset.univ.image c))
    let good := s.filter fun t ↦ t ∈ Set.Icc l u ∧ p ≤ d.probEvent {a | c a ≤ t}
    have hne : good.Nonempty :=
      ⟨u, Finset.mem_filter.mpr ⟨by simp [s], ⟨hlu, le_rfl⟩, hu⟩⟩
    let t := good.min' hne
    obtain ⟨_, ⟨hlt, htu⟩, hp⟩ := Finset.mem_filter.mp (good.min'_mem hne)
    refine ⟨t, ⟨hlt, htu⟩, ?_, hp⟩
    rcases hlt.eq_or_lt with he | he
    · rwa [show t = l from he.symm]
    -- At the predecessor, weak participation already includes every strictly cheaper type.
    let prev := s.filter (· < t)
    have hlp : l ∈ prev := Finset.mem_filter.mpr ⟨by simp [s], he⟩
    let r := prev.max' ⟨l, hlp⟩
    have hr := Finset.mem_filter.mp (prev.max'_mem ⟨l, hlp⟩)
    have hsub : {a | c a < t} ⊆ {a | c a ≤ r} := by
      intro a ha
      exact Finset.le_max' prev (c a) (Finset.mem_filter.mpr
        ⟨by simp [s, Finset.mem_image_of_mem c (Finset.mem_univ a)], ha⟩)
    by_contra! h
    have hgood : r ∈ good := Finset.mem_filter.mpr
      ⟨hr.1, ⟨Finset.le_max' prev l hlp, hr.2.le.trans htu⟩, h.le.trans (d.probEvent_mono hsub)⟩
    exact hr.2.not_ge (Finset.min'_le good r hgood)

end MathEconLib.Probability.FinDist
