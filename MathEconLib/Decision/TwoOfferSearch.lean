/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A sample threshold for two expiring job offers

For each employer draw two independent wages and toss a fair coin to choose which one
is live. The other is the historical sample. The coin also breaks within-employer ties.
The employer index breaks cross-employer ties. With no search costs or discounting,
taking the first offer above both samples earns at least half the expected better live
wage, even if arrival order depends on all observations and coins.

This is the two-employer case of the threshold argument in Rubinstein, Wang and Weinberg,
*Optimal Single-Choice Prophet Inequalities from Samples*, §3 (arXiv:1911.07945).
The explicit order adversary follows the formulation of OpenAI's matroid prophet
inequality (openai/math, family 111). No general matroid result is used.
-/

@[expose] public section

namespace MathEconLib.Decision.TwoOfferSearch

open MathEconLib.Probability

/-- The wage has priority, then employer identity, then the draw index. -/
abbrev Card := ℝ ×ₗ Bool ×ₗ Bool

/-- A wage observation with public tie breakers. -/
def card (w : ℝ) (employer draw : Bool) : Card := toLex (w, toLex (employer, draw))

/-- Cash earnings ignore the tie breakers. -/
def wage (x : Card) : ℝ := (ofLex x).1

/-- The live offer must beat both historical observations. -/
def qualifies (x s t : Card) : Prop := s < x ∧ t < x

/-- The first qualifying offer is accepted irrevocably. Both rejections yield zero. -/
noncomputable def earnings (first second s t : Card) : ℝ := by
  classical
  exact if qualifies first s t then wage first
    else if qualifies second s t then wage second else 0

private noncomputable def margin (x s y t : Card) : ℝ :=
  2 * min (earnings x y s t) (earnings y x s t) - max (wage x) (wage y)

private noncomputable def total (x s y t : Card) : ℝ :=
  margin x s y t + margin x s t y + (margin s x y t + margin s x t y)

private theorem exchange (x s y t : Card) : total x s y t = total y t x s := by
  have h (a b c d : Card) : margin a b c d = margin c d a b := by
    have swap (i j : Card) : earnings i j b d = earnings i j d b := by
      classical
      unfold earnings
      apply if_congr (show qualifies i b d ↔ qualifies i d b from and_comm) rfl
      exact if_congr (show qualifies j b d ↔ qualifies j d b from and_comm) rfl rfl
    rw [margin, margin, swap, swap c a, min_comm, max_comm]
  unfold total
  rw [h x s y t, h x s t y, h s x y t, h s x t y]
  ac_rfl

private theorem top {x s y t : Card} (hx : s < x) (hy : t < y) (h : y < x)
    (hne : s ≠ y) : 0 ≤ total x s y t := by
  have ht := hy.trans h
  have wx : wage y ≤ wage x := Prod.Lex.monotone_fst _ _ h.le
  have wy : wage t ≤ wage y := Prod.Lex.monotone_fst _ _ hy.le
  have ws : wage s ≤ wage x := Prod.Lex.monotone_fst _ _ hx.le
  rcases lt_or_gt_of_ne hne with hs | hs
  · have w : wage s ≤ wage y := Prod.Lex.monotone_fst _ _ hs.le
    have m := max_le w wy
    simp only [total, margin, earnings, qualifies, h, hx, hy, ht, hs, not_lt.mpr h.le,
      not_lt.mpr hx.le, not_lt.mpr hy.le, not_lt.mpr ht.le, and_true, false_and,
      and_false, ↓reduceIte, min_self, min_eq_right wx, max_eq_left wx,
      max_eq_left (wy.trans wx), max_eq_right w]
    linarith
  · have w : wage y ≤ wage s := Prod.Lex.monotone_fst _ _ hs.le
    simp only [total, margin, earnings, qualifies, h, hx, hy, ht, not_lt.mpr hs.le,
      not_lt.mpr h.le, not_lt.mpr hx.le, not_lt.mpr hy.le, not_lt.mpr ht.le, and_true,
      false_and, and_false, ↓reduceIte, min_self, max_eq_left wx,
      max_eq_left (wy.trans wx), max_eq_left w, max_eq_left (wy.trans w)]
    linarith

private theorem ordered {x s y t : Card} (hx : s < x) (hy : t < y)
    (h : x ≠ y) (hs : s ≠ y) (ht : x ≠ t) : 0 ≤ total x s y t := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [exchange]
    exact top hy hx h ht.symm
  · exact top hx hy h hs

private theorem orientations {x s y t : Card} (hx : x ≠ s) (hy : y ≠ t)
    (h : x ≠ y) (hs : s ≠ y) (ht : x ≠ t) (hst : s ≠ t) : 0 ≤ total x s y t := by
  have left (a b c d : Card) : total a b c d = total b a c d := add_comm _ _
  have right (a b c d : Card) : total a b c d = total a b d c := by
    rw [exchange, left c d, exchange d c]
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · rw [left, right]
    exact ordered hx hy hst ht hs
  · rw [left]
    exact ordered hx hy hs h hst
  · rw [right]
    exact ordered hx hy ht hst h
  · exact ordered hx hy h hs ht

/-- The order selector sees both employers' draws and the two live indices.
True sends the first employer first. -/
abbrev OrderRule := (Bool → ℝ) → (Bool → ℝ) → Bool → Bool → Bool

/-- Realized wage when the live indices are i and j. The other two draws are samples. -/
noncomputable def realized (order : OrderRule) (a b : Bool → ℝ) (i j : Bool) : ℝ :=
  let x := card (a i) false i
  let s := card (a (!i)) false (!i)
  let y := card (b j) true j
  let t := card (b (!j)) true (!j)
  if order a b i j then earnings x y s t else earnings y x s t

/-- Mean over the four equally likely assignments of live indices. -/
noncomputable def coinMean (f : Bool → Bool → ℝ) : ℝ :=
  (f true true + f true false + (f false true + f false false)) / 4

/-- Conditional on the two draw pairs, the earnings guarantee holds against every order. -/
theorem coinMean_half_le (order : OrderRule) (a b : Bool → ℝ) :
    coinMean (fun i j ↦ max (a i) (b j)) ≤ 2 * coinMean (realized order a b) := by
  let x := fun i ↦ card (a i) false i
  let y := fun i ↦ card (b i) true i
  have H : 0 ≤ total (x true) (x false) (y true) (y false) := by
    apply orientations <;> simp [x, y, card]
  have bound (i j : Bool) : margin (x i) (x (!i)) (y j) (y (!j)) ≤
      2 * realized order a b i j - max (a i) (b j) := by
    unfold margin realized
    refine sub_le_sub ?_ (le_refl _)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    dsimp only
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  unfold coinMean
  unfold total at H
  have h1 := bound true true
  have h2 := bound true false
  have h3 := bound false true
  have h4 := bound false false
  simp only [Bool.not_true, Bool.not_false] at h1 h2 h3 h4
  linarith only [H, h1, h2, h3, h4]

variable {A B : Type*} [Fintype A] [Fintype B]

private theorem expect_mean (p : FinDist A) (f : A → Bool → Bool → ℝ) :
    p.expect (fun a ↦ coinMean (f a)) = coinMean (fun i j ↦ p.expect fun a ↦ f a i j) := by
  simp only [coinMean, FinDist.expect_eq_sum, smul_eq_mul, ← mul_div_assoc, mul_add]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]

private theorem expect_twice (p : FinDist A) (f : A → ℝ) :
    p.expect (fun a ↦ 2 * f a) = 2 * p.expect f :=
  p.expect_smul 2 f

/-- The first draw is indexed by true and the second by false. -/
def pair (x y : ℝ) (i : Bool) : ℝ := if i then x else y

/-- Draw twice from each employer independently, then average over the live indices. -/
noncomputable def expectedWage (p : FinDist A) (q : FinDist B) (u : A → ℝ) (v : B → ℝ)
    (order : OrderRule) : ℝ :=
  p.expect fun a ↦ p.expect fun a' ↦ q.expect fun b ↦ q.expect fun b' ↦
    coinMean (realized order (pair (u a) (u a')) (pair (v b) (v b')))

/-- The worker earns at least half the expected maximum of two independent live wages.
The additive inequality even permits signed offers when rejection pays zero. -/
theorem oneSample_half_le (p : FinDist A) (q : FinDist B) (u : A → ℝ) (v : B → ℝ)
    (order : OrderRule) :
    (p.expect fun a ↦ q.expect fun b ↦ max (u a) (v b)) ≤ 2 * expectedWage p q u v order := by
  have h : (p.expect fun a ↦ p.expect fun a' ↦ q.expect fun b ↦ q.expect fun b' ↦
      coinMean (fun i j ↦ max (pair (u a) (u a') i) (pair (v b) (v b') j))) =
      (p.expect fun a ↦ q.expect fun b ↦ max (u a) (v b)) := by
    simp_rw [expect_mean]
    simp only [coinMean, pair, ↓reduceIte, Bool.false_eq_true, FinDist.expect_const]
    ring
  rw [← h, expectedWage]
  simp_rw [← expect_twice]
  exact p.expect_mono _ _ fun a ↦ p.expect_mono _ _ fun a' ↦
    q.expect_mono _ _ fun b ↦ q.expect_mono _ _ fun b' ↦ coinMean_half_le order _ _

end MathEconLib.Decision.TwoOfferSearch
