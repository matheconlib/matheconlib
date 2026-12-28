/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.NormNum

/-!
# Costly inspection with recall

Martin L. Weitzman, [Optimal Search for the Best Alternative](https://scholar.harvard.edu/files/weitzman/files/optimalsearchbestalternative.pdf),
Econometrica 47 (1979), 641–654.

Robert Kleinberg, Bo Waggoner and E. Glen Weyl, [Descending Price Optimally Coordinates Search](https://arxiv.org/abs/1603.07682), Section 2.2 (covered-prize accounting).

This finite, undiscounted specialization with recall prices inspection by the expected
excess above a reservation value.
The pathwise bound and the rule attaining it do not use probabilities. Independence
enters only when exchanging inspection fees for realized excesses.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Pandora

open Probability Finset

variable {I Ω : Type*} [DecidableEq I] [Fintype Ω]

/-- The best covered prize, including the outside option even for an empty menu. -/
def covered (s : Finset I) (a : ℝ) (x z : I → ℝ) : ℝ :=
  (insert a (s.image fun i ↦ min (x i) (z i))).max' (insert_nonempty _ _)

omit [DecidableEq I] in
lemma covered_le_iff (s : Finset I) (a : ℝ) (x z : I → ℝ) (b : ℝ) :
    covered s a x z ≤ b ↔ a ≤ b ∧ ∀ i ∈ s, min (x i) (z i) ≤ b := by
  unfold covered
  rw [Finset.max'_le_iff]
  simp

/-- Realized excess that substitutes for a fee in the pathwise accounting. -/
def excess (x z : I → ℝ) (i : I) : ℝ := max (x i - z i) 0

/-- A policy sees remaining boxes, current best and the entire newest-first observation log.
Returning none stops. The subtype rules out repeated inspections. -/
abbrev Policy (I : Type*) :=
  (s : Finset I) → ℝ → List (I × ℝ) → Option {i // i ∈ s}

/-- Terminal best and inspected boxes. The initial menu size suffices as fuel. -/
def run (p : Policy I) (x : I → ℝ) :
    ℕ → Finset I → ℝ → List (I × ℝ) → ℝ × Finset I
  | 0, _, a, _ => (a, ∅)
  | n + 1, s, a, h =>
    match p s a h with
    | none => (a, ∅)
    | some i =>
      let r := run p x n (s.erase i.val) (max a (x i)) ((i.val, x i) :: h)
      (r.1, insert i.val r.2)

lemma inspected_subset (p : Policy I) (x : I → ℝ) (n : ℕ) (s : Finset I)
    (a : ℝ) (h : List (I × ℝ)) : (run p x n s a h).2 ⊆ s := by
  induction n generalizing s a h with
  | zero => exact empty_subset _
  | succ n ih =>
    rw [run]
    split
    · exact empty_subset _
    · rename_i i _
      exact insert_subset i.property ((ih _ _ _).trans (erase_subset _ _))

/-- Changing only the hidden prize cannot change whether that box is inspected. -/
lemma inspection_iff (p : Policy I) (x y : I → ℝ) (i : I)
    (e : ∀ j, j ≠ i → x j = y j) (n : ℕ) (s : Finset I) (a : ℝ) (h : List (I × ℝ)) :
    i ∈ (run p x n s a h).2 ↔ i ∈ (run p y n s a h).2 := by
  induction n generalizing s a h with
  | zero => rfl
  | succ n ih =>
    rw [run, run]
    split
    · rfl
    · rename_i j _
      by_cases hij : j.val = i
      · simp [hij]
      · simp only [mem_insert, e _ hij, ih]

/-- Net terminal payoff under arbitrary inspection charges. -/
def net (r : ℝ × Finset I) (c : I → ℝ) : ℝ := r.1 - ∑ i ∈ r.2, c i

lemma step_net (p : Policy I) (x c : I → ℝ) (n : ℕ) (s : Finset I) (a : ℝ)
    (h : List (I × ℝ)) (i : {j // j ∈ s}) (hp : p s a h = some i) :
    net (run p x (n + 1) s a h) c =
      net (run p x n (s.erase i.val) (max a (x i)) ((i.val, x i) :: h)) c - c i := by
  have hn : i.val ∉ (run p x n (s.erase i.val) (max a (x i)) ((i.val, x i) :: h)).2 :=
    fun hi ↦ notMem_erase _ _ (inspected_subset _ _ _ _ _ _ hi)
  simp only [net, run, hp, sum_insert hn, add_comm (c i), sub_add_eq_sub_sub]

/-- Universal pathwise certificate, valid even for correlated prizes. -/
theorem pathwise_le (p : Policy I) (x z : I → ℝ) (n : ℕ) (s : Finset I)
    (a : ℝ) (h : List (I × ℝ)) :
    net (run p x n s a h) (excess x z) ≤ covered s a x z := by
  have hb := (covered_le_iff s a x z _).mp le_rfl
  induction n generalizing s a h with
  | zero => simpa [run, net] using hb.1
  | succ n ih =>
    cases hp : p s a h with
    | none => simpa [run, hp, net] using hb.1
    | some i =>
      rw [step_net _ _ _ _ _ _ _ i hp, sub_le_iff_le_add]
      refine le_trans (ih _ _ _ ((covered_le_iff _ _ _ _ _).mp le_rfl)) ?_
      rw [covered_le_iff]
      have hu := le_add_of_nonneg_right (a := covered s a x z) (le_max_right (x i - z i) 0)
      refine ⟨max_le (hb.1.trans hu) ?_, fun j hj ↦ (hb.2 j (mem_of_mem_erase hj)).trans hu⟩
      rcases le_total (x i) (z i) with hi | hi
      · exact (min_eq_left hi ▸ hb.2 i i.property : x i ≤ covered s a x z).trans hu
      · have hz := hb.2 i i.property
        rw [min_eq_right hi] at hz
        exact sub_le_iff_le_add'.mp ((sub_le_sub_left hz _).trans (le_max_left _ _))

/-- Mutual independence in test-function form. Each prize is independent of every
statistic of the other prizes jointly. Pairwise independence would not suffice. -/
def Independent (d : FinDist Ω) (X : Ω → I → ℝ) : Prop :=
  ∀ (i : I) (f : ℝ → ℝ) (g : Ω → ℝ),
    (∀ u v, (∀ j, j ≠ i → X u j = X v j) → g u = g v) →
    d.expect (fun u ↦ g u * f (X u i)) = d.expect g * d.expect (fun u ↦ f (X u i))

omit [DecidableEq I] in
/-- Any random inspection set measurable before each of its own draws admits
the same accounting identity. No policy representation is needed here. -/
theorem expected_charges (d : FinDist Ω) (X : Ω → I → ℝ) (c z : I → ℝ)
    (hi : Independent d X) (hz : ∀ i, d.expect (fun u ↦ excess (X u) z i) = c i)
    (s : Finset I) (A : Ω → Finset I) (hs : ∀ u, A u ⊆ s)
    (ha : ∀ i u v, (∀ j, j ≠ i → X u j = X v j) → (i ∈ A u ↔ i ∈ A v)) :
    d.expect (fun u ↦ ∑ i ∈ A u, c i) =
      d.expect (fun u ↦ ∑ i ∈ A u, excess (X u) z i) := by
  classical
  let g (i : I) (u : Ω) : ℝ := if i ∈ A u then 1 else 0
  have swap (f : Ω → I → ℝ) :
      d.expect (fun u ↦ ∑ i ∈ A u, f u i) =
        ∑ i ∈ s, d.expect (fun u ↦ g i u * f u i) := by
    simp only [FinDist.expect_eq_sum, smul_eq_mul]
    rw [sum_comm (s := s)]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← mul_sum, ← sum_subset (hs u) (f := fun i ↦ g i u * f u i)
      (fun i _ h ↦ by simp [g, h])]
    exact congrArg (_ * ·) (sum_congr rfl fun i h ↦ by simp [g, h])
  rw [swap (fun _ ↦ c), swap (fun u ↦ excess (X u) z)]
  refine sum_congr rfl fun i _ ↦ ?_
  have e := hi i (fun t ↦ max (t - z i) 0) (g i) fun u v huv ↦ by
    simp only [g, ha i u v huv]
  change d.expect (fun u ↦ g i u * excess (X u) z i) =
    d.expect (g i) * d.expect (fun u ↦ excess (X u) z i) at e
  rw [e, hz]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, sum_mul, mul_assoc]

/-- Net value for an arbitrary adaptive inspection strategy. -/
def payoff (p : Policy I) (s : Finset I) (a : ℝ) (c x : I → ℝ) : ℝ :=
  net (run p x s.card s a []) c

/-- Replace fees by realized excesses without changing the expected payoff. -/
theorem reprice (p : Policy I) (s : Finset I) (a : ℝ) (d : FinDist Ω)
    (X : Ω → I → ℝ) (c z : I → ℝ) (hi : Independent d X)
    (hz : ∀ i, d.expect (fun u ↦ excess (X u) z i) = c i) :
    d.expect (fun u ↦ payoff p s a c (X u)) =
      d.expect (fun u ↦ payoff p s a (excess (X u) z) (X u)) := by
  unfold payoff net
  have sub (f g : Ω → ℝ) : d.expect (fun u ↦ f u - g u) = d.expect f - d.expect g := by
    simp only [FinDist.expect_eq_sum, smul_sub, sum_sub_distrib]
  rw [sub, sub,
    expected_charges d X c z hi hz s (fun u ↦ (run p (X u) s.card s a []).2)
      (fun _ ↦ inspected_subset ..) (fun i _ _ e ↦ inspection_iff _ _ _ i e _ _ _ _)]

/-- The covered maximum bounds the expected net return of any inspection plan. -/
theorem expected_le (p : Policy I) (s : Finset I) (a : ℝ) (d : FinDist Ω)
    (X : Ω → I → ℝ) (c z : I → ℝ) (hi : Independent d X)
    (hz : ∀ i, d.expect (fun u ↦ excess (X u) z i) = c i) :
    d.expect (fun u ↦ payoff p s a c (X u)) ≤ d.expect (fun u ↦ covered s a (X u) z) := by
  rw [reprice p s a d X c z hi hz]
  exact d.expect_mono _ _ fun _ ↦ pathwise_le ..

/-- Choose a maximizer, with arbitrary tie breaking. Stop at equality. -/
def rule (z : I → ℝ) : Policy I := by
  classical
  exact fun s a _ ↦
    if h : s.Nonempty then
      let i := (s.exists_max_image z h).choose
      if a < z i then some ⟨i, (s.exists_max_image z h).choose_spec.1⟩ else none
    else none

omit [DecidableEq I] in
lemma rule_none (z : I → ℝ) (s : Finset I) (a : ℝ) (h : List (I × ℝ)) :
    rule z s a h = none ↔ ∀ i ∈ s, z i ≤ a := by
  unfold rule
  split
  · rename_i hs
    have hm := (s.exists_max_image z hs).choose_spec
    dsimp only
    split
    · rename_i ht
      exact iff_of_false (by simp) (fun e ↦ ht.not_ge (e _ hm.1))
    · rename_i ht
      exact iff_of_true rfl fun j hj ↦ (hm.2 j hj).trans (le_of_not_gt ht)
  · rename_i hs
    exact iff_of_true rfl fun j hj ↦ False.elim (hs ⟨j, hj⟩)

omit [DecidableEq I] in
lemma rule_some (z : I → ℝ) (s : Finset I) (a : ℝ) (h : List (I × ℝ))
    (i : {j // j ∈ s}) (e : rule z s a h = some i) :
    a < z i ∧ ∀ j ∈ s, z j ≤ z i := by
  unfold rule at e
  split at e
  · rename_i hs
    dsimp only at e
    split at e
    · rename_i ht
      cases e
      exact ⟨ht, (s.exists_max_image z hs).choose_spec.2⟩
    · contradiction
  · contradiction

/-- No further fee after an overshoot. Even hitting the reservation exactly suffices. -/
theorem stop_after_hit (x z : I → ℝ) (s : Finset I) (a : ℝ) (h : List (I × ℝ))
    (i : {j // j ∈ s}) (e : rule z s a h = some i) (hit : z i ≤ x i) :
    rule z (s.erase i.val) (max a (x i)) ((i.val, x i) :: h) = none := by
  rw [rule_none]
  exact fun j hj ↦ ((rule_some _ _ _ _ _ e).2 j (mem_of_mem_erase hj)).trans
    (hit.trans (le_max_right _ _))

/-- Sharpness holds separately on every sample path. -/
theorem pathwise_eq (x z : I → ℝ) (n : ℕ) (s : Finset I) (a : ℝ)
    (h : List (I × ℝ)) (hn : s.card ≤ n) :
    net (run (rule z) x n s a h) (excess x z) = covered s a x z := by
  refine le_antisymm (pathwise_le ..) ?_
  induction n generalizing s a h with
  | zero =>
    have hs : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    simp [hs, covered_le_iff, run, net]
  | succ n ih =>
    cases hp : rule z s a h with
    | none =>
      simp only [run, hp, net, sum_empty, sub_zero]
      exact (covered_le_iff ..).mpr ⟨le_rfl, fun j hj ↦
        (min_le_right _ _).trans ((rule_none ..).mp hp j hj)⟩
    | some i =>
      rw [step_net _ _ _ _ _ _ _ i hp]
      have hm := rule_some _ _ _ _ _ hp
      rcases le_total (z i) (x i) with hit | low
      · have stop := stop_after_hit x z s a h i hp hit
        have he : run (rule z) x n (s.erase i.val) (max a (x i)) ((i.val, x i) :: h) =
            (max a (x i), ∅) := by cases n <;> simp [run, stop]
        rw [he]
        simp only [net, sum_empty, sub_zero, excess, max_eq_right (hm.1.le.trans hit),
          max_eq_left (sub_nonneg.mpr hit), sub_sub_cancel]
        exact (covered_le_iff ..).mpr ⟨hm.1.le, fun j hj ↦
          (min_le_right _ _).trans (hm.2 j hj)⟩
      · have hc : (s.erase i.val).card ≤ n := by
          rw [card_erase_of_mem i.property]
          omega
        simp only [excess, max_eq_right (sub_nonpos.mpr low), sub_zero]
        refine le_trans ?_ (ih _ _ _ hc)
        have hb := (covered_le_iff (s.erase i.val) (max a (x i)) x z _).mp le_rfl
        refine (covered_le_iff ..).mpr ⟨(le_max_left _ _).trans hb.1, fun j hj ↦ ?_⟩
        by_cases e : j = i.val
        · subst j
          exact (min_le_left _ _).trans ((le_max_right _ _).trans hb.1)
        · exact hb.2 j (mem_erase.mpr ⟨e, hj⟩)

/-- The decreasing-reservation rule attains the covered maximum in expectation. -/
theorem expected_eq (s : Finset I) (a : ℝ) (d : FinDist Ω)
    (X : Ω → I → ℝ) (c z : I → ℝ) (hi : Independent d X)
    (hz : ∀ i, d.expect (fun u ↦ excess (X u) z i) = c i) :
    d.expect (fun u ↦ payoff (rule z) s a c (X u)) =
      d.expect (fun u ↦ covered s a (X u) z) := by
  rw [reprice _ _ _ _ _ _ z hi hz]
  simp only [payoff, pathwise_eq _ _ _ _ _ _ le_rfl]


/-- Attainment and comparison for every adaptive policy, including arbitrary recall. -/
theorem optimal (p : Policy I) (s : Finset I) (a : ℝ) (d : FinDist Ω)
    (X : Ω → I → ℝ) (c z : I → ℝ) (hi : Independent d X)
    (hz : ∀ i, d.expect (fun u ↦ excess (X u) z i) = c i) :
    d.expect (fun u ↦ payoff p s a c (X u)) ≤
      d.expect (fun u ↦ payoff (rule z) s a c (X u)) :=
  (expected_le p s a d X c z hi hz).trans_eq (expected_eq s a d X c z hi hz).symm

@[simp] lemma payoff_empty (p : Policy I) (a : ℝ) (c x : I → ℝ) :
    payoff p ∅ a c x = a := by simp [payoff, run, net]

omit [DecidableEq I] in
/-- Zero fees admit every upper bound on prizes as a reservation, including negative ones. -/
lemma free_box (d : FinDist Ω) (X : Ω → I → ℝ) (z : I → ℝ) (i : I)
    (h : ∀ u, X u i ≤ z i) : d.expect (fun u ↦ excess (X u) z i) = 0 := by
  simp only [excess, max_eq_right (sub_nonpos.mpr (h _)), FinDist.expect_const]

/-- Independent private randomization, viewed as a draw of a complete contingent plan. -/
theorem mixed_le {R : Type*} [Fintype R] (coin : FinDist R) (p : R → Policy I)
    (s : Finset I) (a : ℝ) (d : FinDist Ω) (X : Ω → I → ℝ) (c z : I → ℝ)
    (hi : Independent d X) (hz : ∀ i, d.expect (fun u ↦ excess (X u) z i) = c i) :
    coin.expect (fun r ↦ d.expect (fun u ↦ payoff (p r) s a c (X u))) ≤
      d.expect (fun u ↦ covered s a (X u) z) :=
  (coin.expect_mono _ (fun _ ↦ d.expect (fun u ↦ covered s a (X u) z))
    (fun r ↦ expected_le (p r) s a d X c z hi hz)).trans_eq (coin.expect_const _)

omit [DecidableEq I] in
/-- With negative reservations a zero outside option stops search immediately.
A lower outside option can still justify inspection. -/
lemma stop_negative (s : Finset I) (z : I → ℝ) (h : ∀ i ∈ s, z i < 0) :
    rule z s 0 [] = none :=
  (rule_none ..).mpr fun i hi ↦ (h i hi).le

namespace Correlated

/-- Two boxes driven by the same fair coin. -/
def prizes (u : Bool) (_ : Bool) : ℝ := if u then 2 else 0

/-- Inspect one maximizer and ignore the other box. -/
def once : Policy Bool := fun s a h ↦
  if h.isEmpty then rule (fun _ ↦ 1) s a h else none

private lemma average (f : Bool → ℝ) :
    FinDist.uniform.expect f = (2 : ℝ)⁻¹ * f true + (2 : ℝ)⁻¹ * f false := by
  simp [FinDist.expect_eq_sum, smul_eq_mul]

lemma reservation (i : Bool) :
    FinDist.uniform.expect (fun u ↦ excess (prizes u) (fun _ ↦ 1) i) = 1 / 2 := by
  rw [average]
  norm_num [excess, prizes, max_def]

private lemma opens (s : Finset Bool) (hs : s.Nonempty) (h : List (Bool × ℝ)) :
    ∃ i, rule (fun _ ↦ 1) s 0 h = some i := by
  cases he : rule (fun _ ↦ 1) s 0 h with
  | some i => exact ⟨i, rfl⟩
  | none =>
    obtain ⟨j, hj⟩ := hs
    exact False.elim (one_pos.not_ge ((rule_none ..).mp he j hj))

/-- Equal indices. On tails the rule pays twice, and on heads it pays only once. -/
theorem index_value :
    FinDist.uniform.expect (fun u ↦ payoff (rule (fun _ ↦ 1)) univ 0
      (fun _ ↦ 1 / 2) (prizes u)) = 1 / 4 := by
  obtain ⟨i, hi⟩ := opens univ univ_nonempty []
  have hs : (univ.erase i.val).Nonempty := by
    rw [← card_pos, card_erase_of_mem i.property]
    decide
  obtain ⟨j, hj⟩ := opens _ hs [(i.val, 0)]
  have stop := stop_after_hit (prizes true) _ _ _ _ i hi (by norm_num [prizes])
  have hc : (univ : Finset Bool).card = 2 := by decide
  rw [average]
  simp only [payoff, hc, step_net _ _ _ _ _ _ _ i hi]
  norm_num only [prizes, max_def, ite_true, Bool.false_eq_true, ite_false] at stop ⊢
  rw [step_net _ _ _ _ _ _ _ j hj]
  simp only [net, run, stop]
  norm_num [prizes, max_def]

theorem once_value :
    FinDist.uniform.expect (fun u ↦ payoff once univ 0 (fun _ ↦ 1 / 2) (prizes u)) = 1 / 2 := by
  obtain ⟨i, hi⟩ := opens univ univ_nonempty []
  have ho : once univ 0 [] = some i := hi
  have hc : (univ : Finset Bool).card = 2 := by decide
  rw [average]
  simp only [payoff, hc, step_net _ _ _ _ _ _ _ i ho]
  norm_num [net, run, once, prizes, max_def]

theorem dependent : ¬ Independent FinDist.uniform prizes := by
  intro hi
  have h := optimal once univ 0 _ _ _ _ hi reservation
  rw [once_value, index_value] at h
  norm_num at h

end Correlated

end MathEconLib.Pandora
