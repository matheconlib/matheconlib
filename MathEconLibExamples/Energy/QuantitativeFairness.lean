/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Energy.RevealedFairness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Minimum uniform error in revealed fairness

A marginal test measures errors in incentive units. Applying the same machinery
to a finite set of deviations instead measures regret in objective units.
The two tolerances need not agree.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.RevealedFairness

/-- Widen both feasible directions without changing the observation. -/
def Test.relax (q : Test) (e : ℝ) : Test :=
  { q with low := q.low - e, high := q.high + e }

/-- Cost of a flat lower constraint or a negative upper limit. -/
def Test.single (q : Test) : ℝ :=
  max (if q.ceiling < 1 ∧ q.slope = 0 then q.low else 0)
    (if q.required < q.ceiling then -q.high else 0)

/-- Lower demand at i against upper capacity at j, including one-row failures. -/
def gap (i j : Test) : ℝ :=
  max (max 0 i.single)
    (if i.ceiling < 1 ∧ 0 < i.slope ∧ j.required < j.ceiling then
      (i.low * j.slope - j.high * i.slope) / (i.slope + j.slope) else 0)

variable {e w : ℝ} {i j : Test}

theorem gap_le (hi : (i.relax e).fits w) (hj : (j.relax e).fits w) (he : 0 ≤ e) :
    gap i j ≤ e := by
  unfold gap Test.single
  refine max_le (max_le he (max_le ?_ ?_)) ?_
  · split
    · rename_i h
      have hl : i.low - e ≤ w * i.slope := hi.2.2 h.1
      rw [h.2, mul_zero] at hl
      exact sub_nonpos.mp hl
    · exact he
  · split
    · rename_i h
      have hu : w * i.slope ≤ i.high + e := hi.2.1 h
      linarith [mul_nonneg hi.1 i.nonneg]
    · exact he
  · split
    · rename_i h
      have hl : i.low - e ≤ w * i.slope := hi.2.2 h.1
      have hu : w * j.slope ≤ j.high + e := hj.2.1 h.2.2
      apply (div_le_iff₀ (add_pos_of_pos_of_nonneg h.2.1 j.nonneg)).mpr
      linarith [mul_le_mul_of_nonneg_right hl j.nonneg,
        mul_le_mul_of_nonneg_right hu i.nonneg]
    · exact he

private theorem upper (h : gap i j ≤ e) (hj : gap j j ≤ e)
    (ht : j.required < j.ceiling) : (i.relax e).floor * j.slope ≤ j.high + e := by
  have hz : 0 ≤ j.high + e := by
    have hu := (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp hj).1).2).2
    rw [ite_eq_left ht] at hu
    linarith
  by_cases hp : i.ceiling < 1 ∧ 0 < i.slope
  · have hc := (max_le_iff.mp h).2
    rw [ite_eq_left ⟨hp.1, hp.2, ht⟩] at hc
    have hb := (div_le_iff₀ (add_pos_of_pos_of_nonneg hp.2 j.nonneg)).mp hc
    simp only [Test.floor, Test.relax, hp, and_self, ↓reduceIte,
      max_mul_of_nonneg _ _ j.nonneg, zero_mul, sup_le_iff]
    refine ⟨hz, ?_⟩
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hp.2).mpr
    linarith
  · simpa [Test.floor, Test.relax, hp] using hz

variable {T : Type*} (q : T → Test)

/-- A single common weight passes every widened test. -/
def accepts (e : ℝ) : Prop := 0 ≤ e ∧ ∃ w, consistent (fun t ↦ (q t).relax e) w

theorem accepts_iff [Finite T] :
    accepts q e ↔ 0 ≤ e ∧ ∀ i j, gap (q i) (q j) ≤ e := by
  constructor
  · rintro ⟨he, w, hw⟩
    exact ⟨he, fun i j ↦ gap_le (hw.2 i) (hw.2 j) he⟩
  rintro ⟨he, h⟩
  let _ := Fintype.ofFinite T
  let f := fun i ↦ (q i).relax e
  let S := insert 0 (Finset.univ.image fun i ↦ (f i).floor)
  have hz : 0 ≤ candidate f := S.le_max' 0 (Finset.mem_insert_self _ _)
  refine ⟨he, candidate f, hz, fun j ↦ ⟨hz, ?_, ?_⟩⟩
  · intro ht
    have hm : candidate f ∈ S := Finset.max'_mem S (Finset.insert_nonempty _ _)
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hm
    rcases hm with h0 | ⟨i, hi⟩
    · exact (mul_le_mul_of_nonneg_right (h0.trans_le (f j).floor_nonneg)
        (q j).nonneg).trans (upper (h j j) (h j j) ht)
    · rw [← hi]
      exact upper (h i j) (h j j) ht
  · intro ht
    change (q j).ceiling < 1 at ht
    change (q j).low - e ≤ candidate f * (q j).slope
    rcases (q j).nonneg.eq_or_lt with h0 | hp
    · have hu := (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp (h j j)).1).2).1
      rw [ite_eq_left ⟨ht, h0.symm⟩] at hu
      rw [← h0, mul_zero]
      exact sub_nonpos.mpr hu
    · have hl : (f j).floor ≤ candidate f :=
        S.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
      simp only [Test.floor, Test.relax, ht, hp, and_self, ↓reduceIte, sup_le_iff, f] at hl
      exact (div_le_iff₀ hp).mp hl.2

/-- A fixed pair certifies the exact minimum, including all smaller failures. -/
theorem sharp_pair [Finite T] [Nonempty T] :
    ∃ i j, IsLeast {e | accepts q e} (gap (q i) (q j)) ∧
      ∀ d < gap (q i) (q j), 0 ≤ d →
        ¬ ∃ w, ((q i).relax d).fits w ∧ ((q j).relax d).fits w := by
  let _ := Fintype.ofFinite T
  obtain ⟨⟨i, j⟩, _, h⟩ := Finset.univ.exists_max_image
    (fun p : T × T ↦ gap (q p.1) (q p.2)) Finset.univ_nonempty
  refine ⟨i, j, ⟨(accepts_iff q).mpr ⟨(le_max_left _ _).trans (le_max_left _ _),
    fun a b ↦ h (a, b) (Finset.mem_univ _)⟩, fun _ he ↦ ((accepts_iff q).mp he).2 i j⟩, ?_⟩
  rintro d hd hn ⟨w, hi, hj⟩
  exact hd.not_ge (gap_le hi hj hn)

/-- Point identification requires a binding upper bound with positive slope. -/
theorem unique_iff [Fintype T] (h : consistent q (candidate q)) :
    (∀ w, consistent q w → w = candidate q) ↔
      ∃ i, (q i).required < (q i).ceiling ∧ 0 < (q i).slope ∧
        candidate q * (q i).slope = (q i).high := by
  constructor
  · intro hu
    by_contra hn
    let limit := fun i ↦ if (q i).required < (q i).ceiling ∧ 0 < (q i).slope then
      (q i).high / (q i).slope else candidate q + 1
    let S := insert (candidate q + 1) (Finset.univ.image limit)
    have hs : S.Nonempty := Finset.insert_nonempty _ _
    have gt : candidate q < S.min' hs := by
      have hm := S.min'_mem hs
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hm
      rcases hm with he | ⟨i, he⟩
      · rw [he]; linarith
      rw [← he]
      unfold limit
      split
      · rename_i hi
        exact (lt_div_iff₀ hi.2).mpr ((h.2 i).2.1 hi.1 |>.lt_of_ne
          fun eq ↦ hn ⟨i, hi.1, hi.2, eq⟩)
      · linarith
    apply gt.ne'
    apply hu
    refine ⟨h.1.trans gt.le, fun i ↦ ⟨h.1.trans gt.le, fun hi ↦ ?_, fun hi ↦
      ((h.2 i).2.2 hi).trans (mul_le_mul_of_nonneg_right gt.le (q i).nonneg)⟩⟩
    rcases (q i).nonneg.eq_or_lt with hz | hp
    · simpa [← hz] using (h.2 i).2.1 hi
    have hm : S.min' hs ≤ limit i :=
      S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    simpa [limit, hi, hp, le_div_iff₀ hp] using hm
  · rintro ⟨i, ht, hp, he⟩ w hw
    exact le_antisymm (le_of_mul_le_mul_right (((hw.2 i).2.1 ht).trans_eq he.symm) hp)
      (candidate_le q hw)

/-- Encode one comparison of observed and alternative cost and penalty levels. -/
def deviation (c p a b : ℝ) : Test :=
  if h : p ≤ b then ⟨0, 0, b - p, sub_nonneg.mpr h, c - a, 0⟩
  else ⟨0, 1, p - b, sub_nonneg.mpr (le_of_not_ge h), 0, a - c⟩

theorem deviation_iff (c p a b : ℝ) :
    ((deviation c p a b).relax e).fits w ↔ 0 ≤ w ∧ c + w * p ≤ a + w * b + e := by
  unfold deviation
  split
  · simp only [Test.fits, Test.relax, lt_self_iff_false, IsEmpty.forall_iff, zero_lt_one,
      forall_const, true_and, and_congr_right_iff]
    intro
    constructor <;> intro <;> linarith
  · simp only [Test.fits, Test.relax, zero_lt_one, forall_const, lt_self_iff_false,
      IsEmpty.forall_iff, and_true, and_congr_right_iff]
    intro
    constructor <;> intro <;> linarith

/-- For finite menus index each row by an observation and one available alternative.
The worst two rows determine the minimum uniform objective regret. -/
theorem menu_iff [Finite T] (c p a b : T → ℝ) :
    (0 ≤ e ∧ ∃ w : ℝ, 0 ≤ w ∧ ∀ i, c i + w * p i ≤ a i + w * b i + e) ↔
      0 ≤ e ∧ ∀ i j, gap (deviation (c i) (p i) (a i) (b i))
        (deviation (c j) (p j) (a j) (b j)) ≤ e := by
  rw [← accepts_iff (fun i ↦ deviation (c i) (p i) (a i) (b i))]
  constructor
  · rintro ⟨he, w, hw, h⟩
    exact ⟨he, w, hw, fun i ↦ (deviation_iff ..).mpr ⟨hw, h i⟩⟩
  · rintro ⟨he, w, hw, h⟩
    exact ⟨he, w, hw, fun i ↦ ((deviation_iff ..).mp (h i)).2⟩

/-- Zero tolerance recovers the original common-weight problem. -/
theorem exact_iff : accepts q 0 ↔ ∃ w, consistent q w := by
  simp [accepts, consistent, Test.relax]

example : gap ⟨1 / 4, 1 / 4, 1, zero_le_one, 4, 4⟩
    ⟨1 / 4, 1, 1, zero_le_one, 2, 2⟩ = 1 := by
  norm_num [gap, Test.single]

end MathEconLibExamples.RevealedFairness
