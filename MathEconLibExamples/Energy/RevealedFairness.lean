/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Energy.FairnessPolicy
import Mathlib.Tactic.NormNum

/-!
# Revealed preferences for curtailment fairness

A common nonnegative weight must explain a finite panel of ceiling choices.
Cost and penalty scales are supplied in comparable units. Each observation gives
an interval test. Pairwise intersection suffices, even with an empty panel,
a flat marginal penalty or a missing upper bound.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.RevealedFairness

open MathEconLibExamples.FairnessFrontier MathEconLibExamples.FairnessPolicy Set

/-- Marginal data for one observation. -/
structure Test where
  /-- Required aggregate fraction. -/
  required : ℝ
  /-- Chosen ceiling. -/
  ceiling : ℝ
  /-- Marginal social penalty. -/
  slope : ℝ
  /-- Weakly increasing penalty at the observed choice. -/
  nonneg : 0 ≤ slope
  /-- Least active saving rate. -/
  low : ℝ
  /-- Greatest active saving rate. -/
  high : ℝ

/-- Only feasible directions constrain the weight. -/
def Test.fits (q : Test) (w : ℝ) : Prop :=
  0 ≤ w ∧ (q.required < q.ceiling → w * q.slope ≤ q.high) ∧
    (q.ceiling < 1 → q.low ≤ w * q.slope)

/-- One pair of active prices works simultaneously for every proposed weight. -/
theorem encode {I : Type*} [Fintype I] [Nonempty I] (a c : I → ℝ)
    {r t m : ℝ} {φ : ℝ → ℝ} (ht : t ∈ Icc r 1) (hφ : ConvexOn ℝ (Icc r 1) φ)
    (hd : HasDerivAt φ m t) (hm : 0 ≤ m) :
    ∃ q : Test, ∀ w, q.fits w ↔ 0 ≤ w ∧
      IsMinOn (objective a c (r * ∑ i, a i) φ w) (Icc r 1) t := by
  obtain ⟨i, j, hi, hj, he, _, _⟩ := marginal a c (r * ∑ i, a i) t
  refine ⟨⟨r, t, m, hm, saving a c i, saving a c j⟩, fun w ↦ ?_⟩
  constructor
  · rintro ⟨hw, hu, hl⟩
    exact ⟨hw, (optimal_iff a c _ ht hw hφ hd).mpr ⟨i, j, hi, hj, hu, hl⟩⟩
  · rintro ⟨hw, h⟩
    obtain ⟨k, b, hk, hb, hu, hl⟩ := (optimal_iff a c _ ht hw hφ hd).mp h
    exact ⟨hw, fun h ↦ (hu h).trans (he b hb).2, fun h ↦ (he k hk).1.trans (hl h)⟩

theorem Test.interval (q : Test) (h : 0 < q.slope) (w : ℝ) :
    q.fits w ↔ 0 ≤ w ∧ (q.required < q.ceiling → w ≤ q.high / q.slope) ∧
      (q.ceiling < 1 → q.low / q.slope ≤ w) := by
  simp only [Test.fits, le_div_iff₀ h, div_le_iff₀ h]

theorem Test.flat (q : Test) (h : q.slope = 0) (w : ℝ) :
    q.fits w ↔ 0 ≤ w ∧ (q.required < q.ceiling → 0 ≤ q.high) ∧
      (q.ceiling < 1 → q.low ≤ 0) := by
  simp [Test.fits, h]

/-- Necessary lower bound, including when the test is impossible. -/
def Test.floor (q : Test) : ℝ :=
  if q.ceiling < 1 ∧ 0 < q.slope then max 0 (q.low / q.slope) else 0

theorem Test.floor_le {q : Test} {w : ℝ} (h : q.fits w) : q.floor ≤ w := by
  unfold Test.floor
  split
  · rename_i hp
    exact max_le h.1 ((div_le_iff₀ hp.2).mpr (h.2.2 hp.1))
  · exact h.1

theorem Test.floor_nonneg (q : Test) : 0 ≤ q.floor := by
  unfold Test.floor
  split
  · exact le_max_left _ _
  · exact le_rfl

/-- Move down from any fitting weight to any point above the floor. -/
theorem Test.reduce {q : Test} {w v : ℝ} (h : q.fits w) (hl : q.floor ≤ v)
    (hu : v ≤ w) : q.fits v := by
  refine ⟨q.floor_nonneg.trans hl,
    fun ht ↦ (mul_le_mul_of_nonneg_right hu q.nonneg).trans (h.2.1 ht), fun ht ↦ ?_⟩
  rcases q.nonneg.eq_or_lt with hz | hp
  · simpa [← hz] using h.2.2 ht
  · have he : q.floor = max 0 (q.low / q.slope) := by simp [Test.floor, ht, hp]
    rw [he] at hl
    exact (div_le_iff₀ hp).mp ((le_max_right _ _).trans hl)

variable {T : Type*} (q : T → Test)

section

variable [Fintype T]

/-- Insert zero so even the empty panel has a least candidate. -/
def candidate : ℝ := (insert 0 (Finset.univ.image fun i ↦ (q i).floor)).max'
  (Finset.insert_nonempty _ _)

/-- All choices agree with the same nonnegative weight. -/
def consistent (w : ℝ) : Prop := 0 ≤ w ∧ ∀ i, (q i).fits w

theorem candidate_le {w : ℝ} (h : consistent q w) : candidate q ≤ w := by
  unfold candidate
  apply Finset.max'_le
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
  rcases hx with rfl | ⟨i, rfl⟩
  · exact h.1
  · exact Test.floor_le (h.2 i)

/-- The maximum lower bound works when each pair can be explained separately. -/
theorem of_pairs (h : ∀ i j, ∃ w, (q i).fits w ∧ (q j).fits w) :
    consistent q (candidate q) := by
  let S := insert 0 (Finset.univ.image fun i ↦ (q i).floor)
  have le (x : ℝ) (hx : x ∈ S) : x ≤ candidate q := S.le_max' x hx
  refine ⟨le 0 (Finset.mem_insert_self _ _), fun i ↦ ?_⟩
  have hl : (q i).floor ≤ candidate q :=
    le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hu : ∃ j, candidate q ≤ (q j).floor := by
    have hm : candidate q ∈ S := Finset.max'_mem S (Finset.insert_nonempty _ _)
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hm
    rcases hm with hz | ⟨j, hj⟩
    · exact ⟨i, hz.trans_le (q i).floor_nonneg⟩
    · exact ⟨j, hj.ge⟩
  obtain ⟨j, hj⟩ := hu
  obtain ⟨w, hi, hw⟩ := h i j
  exact Test.reduce hi hl (hj.trans (Test.floor_le hw))

theorem least_iff :
    (∃ w, consistent q w) ↔ IsLeast {w | consistent q w} (candidate q) := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨of_pairs q fun i j ↦ ⟨w, hw.2 i, hw.2 j⟩, fun _ h ↦ candidate_le q h⟩
  · exact fun h ↦ ⟨_, h.1⟩

end

/-- A single impossible choice can be cited twice. -/
theorem rejection_iff [Finite T] :
    (¬ ∃ w, consistent q w) ↔ ∃ i j, ¬ ∃ w, (q i).fits w ∧ (q j).fits w := by
  constructor
  · intro h
    let _ := Fintype.ofFinite T
    by_contra hn
    apply h
    refine ⟨_, of_pairs q fun i j ↦ ?_⟩
    exact Classical.byContradiction fun he ↦ hn ⟨i, j, he⟩
  · rintro ⟨i, j, hij⟩ ⟨w, hw⟩
    exact hij ⟨w, hw.2 i, hw.2 j⟩

theorem between {u v w : ℝ} (hu : consistent q u) (hw : consistent q w)
    (huv : u ≤ v) (hvw : v ≤ w) : consistent q v :=
  ⟨hu.1.trans huv, fun i ↦ Test.reduce (hw.2 i) ((Test.floor_le (hu.2 i)).trans huv) hvw⟩

/-- A common weight makes all observed ceilings optimal iff every pair can be
explained by some weight for that pair. Fleets may differ across observations. -/
theorem panel_iff [Finite T] {I : T → Type*} [∀ t, Fintype (I t)] [∀ t, Nonempty (I t)]
    (a c : (t : T) → I t → ℝ) (r x m : T → ℝ) (φ : T → ℝ → ℝ)
    (hx : ∀ t, x t ∈ Icc (r t) 1) (hc : ∀ t, ConvexOn ℝ (Icc (r t) 1) (φ t))
    (hd : ∀ t, HasDerivAt (φ t) (m t) (x t)) (hm : ∀ t, 0 ≤ m t) :
    let best := fun t w ↦ IsMinOn
      (objective (a t) (c t) (r t * ∑ i, a t i) (φ t) w) (Icc (r t) 1) (x t)
    (∃ w, 0 ≤ w ∧ ∀ t, best t w) ↔
      ∀ i j, ∃ w, 0 ≤ w ∧ best i w ∧ best j w := by
  intro best
  constructor
  · rintro ⟨w, hw, h⟩ i j
    exact ⟨w, hw, h i, h j⟩
  · intro h
    let _ := Fintype.ofFinite T
    have he := fun t ↦ encode (a t) (c t) (hx t) (hc t) (hd t) (hm t)
    let tests := fun t ↦ Classical.choose (he t)
    have hf (t : T) (w : ℝ) : (tests t).fits w ↔ 0 ≤ w ∧ best t w :=
      Classical.choose_spec (he t) w
    have H : consistent tests (candidate tests) := by
      apply of_pairs
      intro i j
      obtain ⟨w, hw, hi, hj⟩ := h i j
      exact ⟨w, (hf i w).mpr ⟨hw, hi⟩, (hf j w).mpr ⟨hw, hj⟩⟩
    exact ⟨_, H.1, fun t ↦ ((hf t _).mp (H.2 t)).2⟩

private def conflict (i : Bool) : Test :=
  if i then ⟨1 / 4, 1 / 4, 1, zero_le_one, 4, 4⟩
  else ⟨1 / 4, 1, 1, zero_le_one, 2, 2⟩

example : (∀ i, ∃ w, (conflict i).fits w) ∧ ¬ ∃ w, consistent conflict w := by
  constructor
  · intro i
    cases i
    · exact ⟨2, by norm_num [conflict, Test.fits]⟩
    · exact ⟨4, by norm_num [conflict, Test.fits]⟩
  · rintro ⟨w, _, h⟩
    have h₁ := h true
    have h₂ := h false
    norm_num [conflict, Test.fits] at h₁ h₂
    exact (by norm_num : ¬ (4 : ℝ) ≤ 2) (h₁.2.trans h₂.2)

example (w : ℝ) : ¬ (Test.mk (1 / 4) (1 / 2) 0 le_rfl 1 1).fits w := by
  norm_num [Test.fits]

end MathEconLibExamples.RevealedFairness
