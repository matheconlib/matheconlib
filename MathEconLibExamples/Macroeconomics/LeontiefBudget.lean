/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefRetrofits
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Indivisible process improvements with unequal capital costs

Recompute marginal savings per dollar at each installation. At the first
overflow, compare the prefix with the blocked project alone. This version
of modified density greedy attains at least 5/14 of every feasible portfolio.
See Wolsey (1982) on greedy heuristics for submodular maximization.

The decision procedure can use rational scores. The economic guarantee uses
real savings. Project identifiers break density ties deterministically.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

variable {J : Type*} [LinearOrder J] {F : Finset J → ℝ} {c : J → ℝ} {b : ℝ}

/-- Diminishing marginal gains, in the form supplied by retrofit_diminishing. -/
def Diminishing (F : Finset J → ℝ) : Prop :=
  ∀ {s t : Finset J}, s ⊆ t → ∀ {a}, a ∉ t →
    F (insert a t) - F t ≤ F (insert a s) - F s

/-- A modular upper bound on the improvement over any reference portfolio. -/
theorem marginal_sum_bound (hm : Monotone F) (hr : Diminishing F) (s o : Finset J) :
    F o - F s ≤ ∑ i ∈ o, (F (insert i s) - F s) := by
  refine (sub_le_sub_right (hm (Finset.subset_union_left : o ⊆ o ∪ s)) _).trans ?_
  induction o using Finset.induction_on with
  | empty => simp
  | @insert a o ha ih =>
    rw [Finset.insert_union, Finset.sum_insert ha]
    by_cases he : a ∈ o ∪ s
    · rw [Finset.insert_eq_of_mem he]
      linarith [show F s ≤ F (insert a s) from hm (Finset.subset_insert _ _)]
    · linarith [hr (Finset.subset_union_right : s ⊆ o ∪ s) he]

/-- Price the whole budget and add the positive excess of each marginal
over its charge. This bounds every feasible replacement, even one that
discards previously selected projects. -/
theorem portfolio_ceiling (hm : Monotone F) (hr : Diminishing F)
    {u o : Finset J} (ho : o ⊆ u) (hcost : ∑ i ∈ o, c i ≤ b) (s : Finset J)
    {q : ℝ} (hq : 0 ≤ q) :
    F o ≤ F s + q * b + ∑ i ∈ u, max 0 (F (insert i s) - F s - q * c i) := by
  have h := Finset.sum_le_sum (s := o) fun i _ ↦
    le_max_right (0 : ℝ) (F (insert i s) - F s - q * c i)
  have hu := h.trans (Finset.sum_le_sum_of_subset_of_nonneg ho fun _ _ _ ↦ le_max_left _ _)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hu
  linarith [marginal_sum_bound hm hr s o, mul_le_mul_of_nonneg_left hcost hq]

variable {K : Type*} [LinearOrder K]

/-- Among the score maximizers choose the largest identifier. -/
def topProject (u : Finset J) (h : u.Nonempty) (score : J → K) : J :=
  (u.filter fun i ↦ score i = u.sup' h score).max' (by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' h score
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, he.symm⟩⟩)

theorem topProject_spec (u : Finset J) (h : u.Nonempty) (score : J → K) :
    topProject u h score ∈ u ∧ ∀ i ∈ u, score i ≤ score (topProject u h score) := by
  have he : topProject u h score ∈ u.filter (fun i ↦ score i = u.sup' h score) :=
    Finset.max'_mem _ _
  obtain ⟨ha, hb⟩ := Finset.mem_filter.mp he
  exact ⟨ha, fun i hi ↦ (Finset.le_sup' score hi).trans hb.ge⟩

/-- Run for at most the menu size. The two Boolean tests are affordability
and preference for the blocked singleton over the current prefix. -/
def densityLoop (score : Finset J → J → K) (fits : Finset J → Bool)
    (prefer : Finset J → J → Bool) : ℕ → Finset J → Finset J → Finset J
  | 0, _, s => s
  | n + 1, u, s =>
    if h : u.Nonempty then
      let a := topProject u h (score s)
      if fits (insert a s) then densityLoop score fits prefer n (u.erase a) (insert a s)
      else if prefer s a then {a} else s
    else s

/-- Remove individually unaffordable options and run exact density comparisons.
An ordered field such as ℚ makes this a computable rule. -/
def budgetSelect [Field K] (v : Finset J → K) (cost : J → K) (budget : K)
    (menu : Finset J) : Finset J :=
  densityLoop (fun s i ↦ (v (insert i s) - v s) / cost i)
    (fun s ↦ decide ((∑ i ∈ s, cost i) ≤ budget)) (fun s i ↦ decide (v s < v {i}))
    menu.card (menu.filter fun i ↦ cost i ≤ budget) ∅


private theorem progress {v w z q a t : ℝ} (hb : 0 < b) (ha₀ : 0 ≤ a) (ha : a ≤ b) (hv : 0 ≤ v)
    (hinv : v - w ≤ Real.exp (-(t / b)) * v) (hg : v - w ≤ q * b)
    (he : z - w = q * a) :
    v - z ≤ Real.exp (-((a + t) / b)) * v := by
  have hq : 0 ≤ 1 - a / b := sub_nonneg.mpr ((div_le_one hb).mpr ha)
  have h₁ : (v - w) * (a / b) ≤ q * a := by
    rw [← mul_div_assoc, div_le_iff₀ hb]
    linarith [mul_le_mul_of_nonneg_right hg ha₀]
  have h₂ : 1 - a / b ≤ Real.exp (-(a / b)) := by
    linarith [Real.add_one_le_exp (-(a / b))]
  rw [add_div, neg_add, Real.exp_add, mul_assoc]
  calc
    _ ≤ (1 - a / b) * (v - w) := by linarith
    _ ≤ _ := (mul_le_mul_of_nonneg_left hinv hq).trans
      (mul_le_mul_of_nonneg_right h₂ (mul_nonneg (Real.exp_pos _).le hv))

private theorem exp_cutoff : Real.exp (-(4 / 9)) ≤ 9 / 14 := by
  have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 / 27 by norm_num)
  have hc := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 + 4 / 27 + (4 / 27) ^ 2 / 2) h 3
  have he : (14 : ℝ) / 9 ≤ Real.exp (4 / 9) := by
    rw [show (4 : ℝ) / 9 = 4 / 27 + 4 / 27 + 4 / 27 by norm_num, Real.exp_add,
      Real.exp_add]
    linarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith

private theorem overflow {v w z q a t : ℝ} (hb : 0 < b) (hv : 0 ≤ v) (hq : 0 ≤ q)
    (hinv : v - w ≤ Real.exp (-(t / b)) * v) (hg : v - w ≤ q * b)
    (hz : q * a ≤ z) (hover : b < a + t) :
    5 / 14 * v ≤ max w z := by
  have hw : w ≤ max w z := le_max_left _ _
  have hm : z ≤ max w z := le_max_right _ _
  by_cases ht : 4 / 9 ≤ t / b
  · have hx := (Real.exp_le_exp.mpr (neg_le_neg ht)).trans exp_cutoff
    linarith [mul_le_mul_of_nonneg_right hx hv]
  · have he := (div_lt_iff₀ hb).mp (lt_of_not_ge ht)
    linarith [mul_le_mul_of_nonneg_left (show 5 * b ≤ 9 * a by linarith) hq]

private theorem density_gap (hm : Monotone F) (hr : Diminishing F)
    (hc : ∀ i, 0 < c i) {u o s : Finset J} (ho : o ⊆ u) (hcost : ∑ i ∈ o, c i ≤ b)
    {q : ℝ} (hq : 0 ≤ q) (hd : ∀ i ∈ u \ s, (F (insert i s) - F s) / c i ≤ q) :
    F o - F s ≤ q * b := by
  have h := portfolio_ceiling hm hr ho hcost s hq
  have hz (i : J) (hi : i ∈ u) : max 0 (F (insert i s) - F s - q * c i) = 0 := by
    apply max_eq_left
    by_cases he : i ∈ s
    · rw [Finset.insert_eq_of_mem he, sub_self]
      exact sub_nonpos.mpr (mul_nonneg hq (hc i).le)
    · exact sub_nonpos.mpr ((div_le_iff₀ (hc i)).mp (hd i (Finset.mem_sdiff.mpr ⟨hi, he⟩)))
  rw [Finset.sum_eq_zero hz] at h
  linarith

private theorem loop_spec (hm : Monotone F) (hr : Diminishing F) (h0 : F ∅ = 0)
    (hc : ∀ i, 0 < c i) (hb : 0 < b)
    (score : Finset J → J → K) (fits : Finset J → Bool) (prefer : Finset J → J → Bool)
    (hscore : ∀ s i j, score s i ≤ score s j →
      (F (insert i s) - F s) / c i ≤ (F (insert j s) - F s) / c j)
    (hfits : ∀ s, fits s = true ↔ ∑ i ∈ s, c i ≤ b)
    (hpref : ∀ s i, prefer s i = true ↔ F s < F {i})
    {u o : Finset J} (hu : ∀ i ∈ u, c i ≤ b) (ho : o ⊆ u)
    (hcost : ∑ i ∈ o, c i ≤ b) (n : ℕ) (s : Finset J)
    (hs : s ⊆ u) (hn : (u \ s).card ≤ n) (ht : ∑ i ∈ s, c i ≤ b)
    (hinv : F o - F s ≤ Real.exp (-((∑ i ∈ s, c i) / b)) * F o) :
    let t := densityLoop score fits prefer n (u \ s) s
    t ⊆ u ∧ (∑ i ∈ t, c i) ≤ b ∧ 5 / 14 * F o ≤ F t := by
  have hv : 0 ≤ F o := h0 ▸ hm (Finset.empty_subset o)
  have done (s : Finset J) (he : ¬(u \ s).Nonempty) : 5 / 14 * F o ≤ F s := by
    have hle : o ⊆ s := by
      intro i hi
      exact by_contra fun hh ↦ he ⟨i, Finset.mem_sdiff.mpr ⟨ho hi, hh⟩⟩
    linarith [show F o ≤ F s from hm hle]
  induction n generalizing s with
  | zero =>
    exact ⟨hs, ht, done s fun h ↦ (Nat.not_lt.mpr hn) (Finset.card_pos.mpr h)⟩
  | succ n ih =>
    simp only [densityLoop]
    split
    next h =>
      let a := topProject (u \ s) h (score s)
      have ha := topProject_spec (u \ s) h (score s)
      have ham : a ∈ u \ s := ha.1
      obtain ⟨hau, has⟩ := Finset.mem_sdiff.mp ham
      let q := (F (insert a s) - F s) / c a
      have hq : 0 ≤ q :=
        div_nonneg (sub_nonneg.mpr (hm (Finset.subset_insert _ _))) (hc a).le
      have hg := density_gap hm hr hc ho hcost hq fun i hi ↦ hscore s i a (ha.2 i hi)
      have he : F (insert a s) - F s = q * c a := (div_mul_cancel₀ _ (hc a).ne').symm
      split
      next hfit =>
        have hadd : ∑ i ∈ insert a s, c i ≤ b := (hfits _).mp hfit
        have hsize : (u \ insert a s).card ≤ n := by
          rw [Finset.sdiff_insert]
          exact Nat.le_of_lt_succ ((Finset.card_lt_card (Finset.erase_ssubset ham)).trans_le hn)
        have hnew := progress hb (hc a).le (hu a hau) hv hinv hg he
        rw [← Finset.sum_insert has] at hnew
        have hres := ih (insert a s) (Finset.insert_subset hau hs) hsize hadd hnew
        rw [Finset.sdiff_insert] at hres
        exact hres
      next hfit =>
        have hover : b < ∑ i ∈ insert a s, c i := lt_of_not_ge fun h ↦ hfit ((hfits _).mpr h)
        rw [Finset.sum_insert has] at hover
        have hz : q * c a ≤ F {a} := by
          have hd := hr (Finset.empty_subset s) has
          simpa [h0, he] using hd
        have hm' := overflow hb hv hq hinv hg hz hover
        split
        next hpr =>
          rw [max_eq_right ((hpref s a).mp hpr).le] at hm'
          exact ⟨Finset.singleton_subset_iff.mpr hau, by simpa using hu a hau, hm'⟩
        next hpr =>
          rw [max_eq_left (le_of_not_gt fun h ↦ hpr ((hpref s a).mpr h))] at hm'
          exact ⟨hs, ht, hm'⟩
    next h => exact ⟨hs, ht, done s h⟩


/-- The same guarantee applies to exact scores in any ordered subfield of
the reals. The comparison is with every feasible rival, including those
disjoint from the selected portfolio. -/
theorem budgetSelect_spec [Field K] (φ : K →+* ℝ) (hφ : StrictMono φ)
    (v : Finset J → K) (cost : J → K) (budget : K) (menu : Finset J)
    (hm : Monotone (fun s ↦ φ (v s))) (hr : Diminishing (fun s ↦ φ (v s)))
    (h0 : φ (v ∅) = 0) (hc : ∀ i, 0 < φ (cost i)) (hb : 0 < φ budget)
    {o : Finset J} (ho : o ⊆ menu) (hcost : ∑ i ∈ o, φ (cost i) ≤ φ budget) :
    let t := budgetSelect v cost budget menu
    t ⊆ menu ∧ (∑ i ∈ t, φ (cost i)) ≤ φ budget ∧ 5 / 14 * φ (v o) ≤ φ (v t) := by
  let u := menu.filter fun i ↦ cost i ≤ budget
  have hu (i : J) (hi : i ∈ u) : φ (cost i) ≤ φ budget :=
    hφ.monotone (Finset.mem_filter.mp hi).2
  have he : o ⊆ u := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨ho hi, hφ.le_iff_le.mp ?_⟩
    exact (Finset.single_le_sum (f := fun j ↦ φ (cost j)) (fun j _ ↦ (hc j).le) hi).trans hcost
  have hs := loop_spec hm hr h0 hc hb
    (fun s i ↦ (v (insert i s) - v s) / cost i)
    (fun s ↦ decide ((∑ i ∈ s, cost i) ≤ budget)) (fun s i ↦ decide (v s < v {i}))
    (by
      intro s i j hij
      simpa only [map_div₀, map_sub] using hφ.monotone hij)
    (by
      intro s
      rw [decide_eq_true_eq, ← hφ.le_iff_le, map_sum])
    (by intro s i; rw [decide_eq_true_eq, hφ.lt_iff_lt])
    hu he hcost menu.card ∅ (Finset.empty_subset _)
    (by simpa using Finset.card_filter_le menu (fun i ↦ cost i ≤ budget))
    (by simpa using hb.le) (by simp [h0])
  rw [Finset.sdiff_empty] at hs
  exact ⟨hs.1.trans (Finset.filter_subset _ _), hs.2⟩

/-- A capital-feasible selection of indivisible network upgrades, with a
uniform guarantee against any competing affordable package. -/
theorem retrofit_budget {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R]
    [Fintype J] {A : Matrix I I ℝ} {C : J → Matrix I I ℝ}
    {B : Matrix R I ℝ} {p : R → ℝ} {d : I → ℝ}
    (ha : Productive A) (hc : ∀ a i j, 0 ≤ C a i j)
    (hall : ∀ i j, ∑ a, C a i j ≤ A i j) (hb : ∀ r i, 0 ≤ B r i)
    (hp : 0 ≤ p) (hd : 0 ≤ d) (hpos : ∀ i, 0 < c i) (hbudget : 0 < b)
    {o : Finset J} (hcost : ∑ i ∈ o, c i ≤ b) :
    let t := budgetSelect (retrofitValue A C B p d) c b Finset.univ
    (∑ i ∈ t, c i) ≤ b ∧
      5 / 14 * retrofitValue A C B p d o ≤ retrofitValue A C B p d t := by
  exact (budgetSelect_spec (RingHom.id ℝ) (fun _ _ h ↦ h) (retrofitValue A C B p d)
    c b Finset.univ (retrofit_mono ha hc hall hb hp hd)
    (fun {_s _t} h {_a} he ↦ retrofit_diminishing ha hc hall hb hp hd h he)
    (retrofit_empty _ _ _ _ _) hpos hbudget (Finset.subset_univ o) hcost).2

/-- Compute a portfolio ceiling from a reference set and a vector of resource
prices. Input use is recorded per whole project, with no divisibility assumed. -/
def priceCeiling [Field K] {R : Type*} [Fintype R] (v : Finset J → K)
    (use : R → J → K) (cap price : R → K) (menu s : Finset J) : K :=
  v s + (∑ r, price r * cap r) +
    ∑ i ∈ menu, max 0 (v (insert i s) - v s - ∑ r, price r * use r i)

/-- Any nonnegative price vector certifies an upper bound even when
multiple resource constraints interact. No LP solution is required. -/
theorem priceCeiling_valid [Field K] {R : Type*} [Fintype R]
    (φ : K →+* ℝ) (hφ : StrictMono φ) (v : Finset J → K)
    (hm : Monotone (fun s ↦ φ (v s))) (hr : Diminishing (fun s ↦ φ (v s)))
    (use : R → J → K) (cap price : R → K) (hp : ∀ r, 0 ≤ φ (price r))
    {menu o : Finset J} (ho : o ⊆ menu) (s : Finset J)
    (huse : ∀ r, ∑ i ∈ o, φ (use r i) ≤ φ (cap r)) :
    v o ≤ priceCeiling v use cap price menu s := by
  have hc : ∑ i ∈ o, ∑ r, φ (price r) * φ (use r i) ≤ ∑ r, φ (price r) * φ (cap r) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro r _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (huse r) (hp r)
  have h := portfolio_ceiling hm hr ho hc s (q := 1) zero_le_one
  apply hφ.le_iff_le.mp
  simpa only [priceCeiling, map_add, map_sum, map_mul, hφ.monotone.map_max,
    map_zero, map_sub, one_mul] using h

private theorem first_small (f : Bool → ℚ) (h : ({false, true} : Finset Bool).Nonempty)
    (hf : f true < f false) : topProject {false, true} h f = false := by
  have hh := (topProject_spec _ h f).2 false (by simp)
  cases he : topProject {false, true} h f
  · rfl
  · rw [he] at hh
    exact (not_le.mpr hf hh).elim

private theorem only_large (f : Bool → ℚ) (h : ({true} : Finset Bool).Nonempty) :
    topProject {true} h f = true :=
  Finset.mem_singleton.mp (topProject_spec _ h f).1

/-- With costs 1 and N and savings 2 and N, the higher density option
blocks the large item. The rule returns the latter for every N > 2. -/
theorem density_trap {N : ℚ} (hN : 2 < N) :
    2 / (1 : ℚ) > N / N ∧ N < 1 + N ∧
    budgetSelect (fun s : Finset Bool ↦ ∑ i ∈ s, if i then N else 2)
      (fun i ↦ if i then N else 1) N {false, true} = {true} := by
  have h1 : 1 ≤ N := by linarith
  have hn : N ≠ 0 := by linarith
  have hx : ¬1 + N ≤ N := by linarith
  refine ⟨by rw [div_self hn]; norm_num, by linarith, ?_⟩
  have he : ({false, true} : Finset Bool).filter
      (fun i ↦ (if i then N else 1) ≤ N) = {false, true} := by
    ext i
    cases i <;> simp [h1]
  unfold budgetSelect
  rw [he, show ({false, true} : Finset Bool).card = 2 by decide,
    densityLoop, dite_eq_left (by simp), first_small]
  · simp [densityLoop, only_large, h1, hN, hx, add_comm N 1]
  · norm_num [div_self hn]

end MathEconLibExamples.Leontief
