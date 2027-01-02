/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantile transport on a finite chain

Each cell is the overlap of two cumulative probability bins. The same coupling minimizes
crossing mass at every threshold, so any nonnegative edge lengths can be used together.
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability.FinDist

open Finset

variable {α : Type*} [Fintype α] [LinearOrder α] (p q : FinDist α)

/-- Mass strictly before a label. -/
def belowMass (i : α) : ℝ := ∑ x with x < i, p x

private theorem below_nonneg (i : α) : 0 ≤ p.belowMass i :=
  sum_nonneg fun x _ ↦ p.nonneg x

private theorem bin_le {i j : α} (h : i < j) :
    p.belowMass i + p i ≤ p.belowMass j := by
  unfold belowMass
  rw [add_comm, ← sum_insert (by simp : i ∉ univ.filter (· < i))]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ ↦ p.nonneg x)
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · simpa using h
  · exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hx).2 h⟩

private theorem telescope (f : ℝ → ℝ) :
    ∑ i, (f (p.belowMass i + p i) - f (p.belowMass i)) = f 1 - f 0 := by
  have aux (s : Finset α) (hs : ∀ i ∈ s, ∀ j < i, j ∈ s) :
      ∑ i ∈ s, (f (p.belowMass i + p i) - f (p.belowMass i)) =
        f (∑ i ∈ s, p i) - f 0 := by
    induction s using induction_on_max with
    | empty => simp
    | insert a s ha ih =>
      have hn : a ∉ s := fun h ↦ (ha a h).false
      have he : ∀ j, j ∈ s ↔ j < a := fun j ↦
        ⟨ha j, fun h ↦ (mem_insert.mp (hs a (mem_insert_self _ _) j h)).resolve_left h.ne⟩
      have hb : p.belowMass a = ∑ i ∈ s, p i := by
        unfold belowMass
        rw [show univ.filter (· < a) = s by ext j; simp [he]]
      rw [sum_insert hn, sum_insert hn, ih (fun i hi j hj ↦
        (he j).mpr (hj.trans (ha i hi))), hb, add_comm (p a)]
      ring
  simpa only [show ∑ i, p i = 1 from p.sum_one] using aux univ (by simp)

private def overlap (a b c d : ℝ) := max 0 (min b d - max a c)

private theorem overlap_eq {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    overlap a b c d = (min b d - min a d) - (min b c - min a c) := by
  unfold overlap
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Length of the intersection of two quantile bins, including empty bins. -/
def quantileCell (i j : α) : ℝ :=
  max 0 (min (p.belowMass i + p i) (q.belowMass j + q j) -
    max (p.belowMass i) (q.belowMass j))

theorem sum_quantileCell (i : α) : ∑ j, p.quantileCell q i j = p i := by
  have h : p.belowMass i + p i ≤ 1 := by
    rw [← show ∑ j, p j = 1 from p.sum_one]
    unfold belowMass
    rw [add_comm, ← sum_insert (by simp : i ∉ univ.filter (· < i))]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ ↦ p.nonneg x)
  have hn : 0 ≤ p i := p.nonneg i
  have ha := p.below_nonneg i
  calc
    _ = ∑ j, ((min (p.belowMass i + p i) (q.belowMass j + q j) -
          min (p.belowMass i) (q.belowMass j + q j)) -
          (min (p.belowMass i + p i) (q.belowMass j) - min (p.belowMass i) (q.belowMass j))) :=
      sum_congr rfl fun j _ ↦ overlap_eq (le_add_of_nonneg_right hn)
        (le_add_of_nonneg_right (show 0 ≤ q j from q.nonneg j))
    _ = _ := by
      rw [q.telescope (fun x ↦ min (p.belowMass i + p i) x - min (p.belowMass i) x)]
      simp only [min_eq_left h, min_eq_left (show p.belowMass i ≤ 1 by linarith),
        min_eq_right ha, min_eq_right (add_nonneg ha hn)]
      ring

theorem sum_quantileCell_left (j : α) : ∑ i, p.quantileCell q i j = q j := by
  rw [← q.sum_quantileCell p j]
  exact sum_congr rfl fun i _ ↦ by unfold quantileCell; rw [min_comm, max_comm (p.belowMass i)]

/-- The common-uniform coupling. -/
def quantileCoupling : FinDist (α × α) :=
  ⟨fun z ↦ p.quantileCell q z.1 z.2, fun _ ↦ le_max_left _ _, by
    rw [Fintype.sum_prod_type]
    simp only [sum_quantileCell]
    exact p.sum_one⟩

theorem quantileCoupling_ordered (h : ∀ a, q.belowMass a ≤ p.belowMass a)
    (i j : α) (hp : 0 < p.quantileCoupling q (i, j)) : i ≤ j := by
  by_contra! hj
  change 0 < max 0 (min _ _ - max _ _) at hp
  exact (not_lt_of_ge (max_le le_rfl (sub_nonpos.mpr
    ((min_le_right _ _).trans (((q.bin_le hj).trans (h i)).trans (le_max_left _ _)))))) hp

/-- Net unit flow from below a threshold to its upper side. -/
def cutSign (a i j : α) : ℝ := (if i < a then 1 else 0) - (if j < a then 1 else 0)

/-- Expected number of crossings of one cut, counting both directions. -/
def crossing (c : FinDist (α × α)) (a : α) : ℝ :=
  ∑ i, ∑ j, c (i, j) * |cutSign a i j|

private theorem net (c : FinDist (α × α))
    (hr : ∀ i, ∑ j, c (i, j) = p i) (hc : ∀ j, ∑ i, c (i, j) = q j) (a : α) :
    ∑ i, ∑ j, c (i, j) * cutSign a i j = p.belowMass a - q.belowMass a := by
  simp only [cutSign, mul_sub, sum_sub_distrib]
  congr 1
  · simp only [← sum_mul, hr]
    simp only [belowMass, sum_filter, mul_ite, mul_one, mul_zero]
  · rw [sum_comm]
    simp only [← sum_mul, hc]
    simp only [belowMass, sum_filter, mul_ite, mul_one, mul_zero]

theorem abs_sub_belowMass_le_crossing (c : FinDist (α × α))
    (hr : ∀ i, ∑ j, c (i, j) = p i) (hc : ∀ j, ∑ i, c (i, j) = q j) (a : α) :
    |p.belowMass a - q.belowMass a| ≤ crossing c a := by
  rw [← net p q c hr hc a]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ c (i, j) from c.nonneg _)]

private theorem no_backflow (a i j : α) (h : q.belowMass a ≤ p.belowMass a)
    (hi : a ≤ i) (hj : j < a) : p.quantileCell q i j = 0 := by
  have hi' : p.belowMass a ≤ p.belowMass i := by
    rcases hi.eq_or_lt with rfl | h'
    · exact le_rfl
    exact (le_add_of_nonneg_right (show 0 ≤ p a from p.nonneg a)).trans (p.bin_le h')
  exact max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans
    (((q.bin_le hj).trans (h.trans hi')).trans (le_max_left _ _))))

/-- A common rank realizes the marginal lower bound at all cuts simultaneously. -/
theorem crossing_quantileCoupling (a : α) :
    crossing (p.quantileCoupling q) a = |p.belowMass a - q.belowMass a| := by
  have hn := net p q (p.quantileCoupling q) (p.sum_quantileCell q) (p.sum_quantileCell_left q) a
  unfold crossing
  rcases le_total (q.belowMass a) (p.belowMass a) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), ← hn]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    change p.quantileCell q i j * _ = p.quantileCell q i j * _
    by_cases hi : i < a
    · by_cases hj : j < a <;> simp [cutSign, hi, hj]
    by_cases hj : j < a
    · rw [no_backflow p q a i j h (le_of_not_gt hi) hj, zero_mul, zero_mul]
    simp [cutSign, hi, hj]
  · rw [abs_of_nonpos (sub_nonpos.mpr h), ← hn, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    change p.quantileCell q i j * _ = -(p.quantileCell q i j * _)
    by_cases hj : j < a
    · by_cases hi : i < a <;> simp [cutSign, hi, hj]
    by_cases hi : i < a
    · have hz := no_backflow q p a j i h (le_of_not_gt hj) hi
      unfold quantileCell at hz ⊢
      rw [min_comm, max_comm (p.belowMass i), hz, zero_mul, zero_mul, neg_zero]
    simp [cutSign, hi, hj]

/-- Expected path cost with edge length indexed by the upper endpoint of each gap. -/
def lineCost (c : FinDist (α × α)) (w : α → ℝ) : ℝ :=
  ∑ i, ∑ j, c (i, j) * ∑ a, w a * |cutSign a i j|

private theorem lineCost_eq (c : FinDist (α × α)) (w : α → ℝ) :
    lineCost c w = ∑ a, w a * crossing c a := by
  simp only [lineCost, crossing, mul_sum]
  rw [sum_comm (f := fun a i ↦ ∑ j, w a * (c (i, j) * |cutSign a i j|))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

theorem quantile_lineCost (w : α → ℝ) :
    lineCost (p.quantileCoupling q) w = ∑ a, w a * |p.belowMass a - q.belowMass a| := by
  simp only [lineCost_eq, crossing_quantileCoupling]

theorem quantile_optimal (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (c : FinDist (α × α))
    (hr : ∀ i, ∑ j, c (i, j) = p i) (hc : ∀ j, ∑ i, c (i, j) = q j) :
    lineCost (p.quantileCoupling q) w ≤ lineCost c w := by
  rw [quantile_lineCost, lineCost_eq]
  exact sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
    (abs_sub_belowMass_le_crossing p q c hr hc a) (hw a)

@[simp] theorem quantileCoupling_fst : (p.quantileCoupling q).map Prod.fst = p := by
  apply Subtype.ext
  funext i
  change (p.quantileCoupling q).map Prod.fst i = p i
  rw [map_apply, sum_filter, Fintype.sum_prod_type, sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  exact p.sum_quantileCell q i

@[simp] theorem quantileCoupling_snd : (p.quantileCoupling q).map Prod.snd = q := by
  apply Subtype.ext
  funext j
  change (p.quantileCoupling q).map Prod.snd j = q j
  rw [map_apply, sum_filter, Fintype.sum_prod_type]
  simp only [sum_ite_eq', mem_univ, ite_true]
  exact p.sum_quantileCell_left q j

/-- Increasing-payoff dominance is equivalent to order on the explicit coupling. -/
theorem expect_le_iff_quantileCoupling_ordered :
    (∀ u : α → ℝ, Monotone u → p.expect u ≤ q.expect u) ↔
      ∀ i j, 0 < p.quantileCoupling q (i, j) → i ≤ j := by
  constructor
  · intro h
    apply quantileCoupling_ordered
    intro a
    have hm : Monotone (fun i : α ↦ if i < a then (-1 : ℝ) else 0) := by
      intro i j hij
      dsimp
      split_ifs <;> norm_num; order
    have hh := h _ hm
    simp only [expect, smul_eq_mul, mul_ite, mul_neg, mul_one, mul_zero,
      ← sum_filter, sum_neg_distrib, neg_le_neg_iff] at hh
    exact hh
  · intro h u hu
    have hh : ((p.quantileCoupling q).map Prod.fst).expect u ≤
        ((p.quantileCoupling q).map Prod.snd).expect u := by
      rw [expect_map, expect_map]
      refine sum_le_sum fun ⟨i, j⟩ _ ↦ ?_
      rcases (p.quantileCoupling q).nonneg (i, j) |>.eq_or_lt with hz | hp
      · simp only [← hz, zero_smul, le_refl]
      exact mul_le_mul_of_nonneg_left (hu (h i j hp)) hp.le
    simpa only [quantileCoupling_fst, quantileCoupling_snd] using hh

end MathEconLib.Probability.FinDist
