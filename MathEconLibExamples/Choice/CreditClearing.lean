/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-!
# Clearing a finite credit market

Each borrower can draw a divisible amount up to a private limit at a common spread.
Returns per unit are constant and net of principal and the funding benchmark. Supply
is fixed at positive spreads. At zero spread unused capacity may remain idle.
There is no default, asymmetric information or strategic bidding.

Strict demand counts only borrowers who strictly prefer drawing their entire lines.
Weak demand includes indifferent borrowers. A ceiling forces rationing precisely when
strict demand at the ceiling exceeds capacity.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.Choice.CreditClearing

open MathEconLib.Preferences MathEconLib.Choice

variable {I : Type*} (limit value : I → ℝ)

/-- Borrower demand at the quoted spread. -/
def demand (p : ℝ) (i : I) :=
  maximizers (Preference.ofUtility fun q : ℝ => (value i - p) * q) (Set.Icc 0 (limit i))

/-- Minimum desired loan. -/
def low (p : ℝ) (i : I) := if p < value i then limit i else 0

/-- Maximum desired loan. -/
def high (p : ℝ) (i : I) := if p ≤ value i then limit i else 0

theorem demand_iff {i : I} (hi : 0 ≤ limit i) (p q : ℝ) :
    q ∈ demand limit value p i ↔ low limit value p i ≤ q ∧ q ≤ high limit value p i := by
  rw [demand, mem_maximizers_ofUtility]
  rcases lt_trichotomy p (value i) with h | h | h
  · rw [low, high, ite_eq_left h, ite_eq_left h.le]
    constructor
    · rintro ⟨hq, best⟩
      have k : (value i - p) * limit i ≤ (value i - p) * q :=
        best (Set.right_mem_Icc.mpr hi)
      exact ⟨(mul_le_mul_iff_right₀ (sub_pos.mpr h)).mp k, hq.2⟩
    · rintro ⟨hl, hu⟩
      exact ⟨⟨hi.trans hl, hu⟩, fun x hx =>
        mul_le_mul_of_nonneg_left (hx.2.trans hl) (sub_nonneg.mpr h.le)⟩
  · subst p
    simp [low, high, IsMaxOn, IsMaxFilter, Set.mem_Icc]
  · rw [low, high, ite_eq_right (not_lt.mpr h.le), ite_eq_right (not_le.mpr h)]
    constructor
    · rintro ⟨hq, best⟩
      have k : (value i - p) * 0 ≤ (value i - p) * q :=
        best (Set.left_mem_Icc.mpr hi)
      refine ⟨hq.1, ?_⟩
      by_contra! pos
      exact (mul_lt_mul_of_neg_left pos (sub_neg.mpr h)).not_ge k
    · rintro ⟨hl, hu⟩
      exact ⟨⟨hl, hu.trans hi⟩, fun x hx =>
        mul_le_mul_of_nonpos_left (hu.trans hx.1) (sub_nonpos.mpr h.le)⟩

variable [Fintype I]

/-- Market feasibility, individual optimization and clearing with free disposal. -/
def equilibrium (B p : ℝ) (x : I → ℝ) : Prop :=
  0 ≤ p ∧ (∀ i, x i ∈ demand limit value p i) ∧
  (∑ i, x i) ≤ B ∧ (p = 0 ∨ ∑ i, x i = B)

/-- Interpolate between two allocation vectors to realize any intermediate total. -/
theorem fill {l u : I → ℝ} (ord : ∀ i, l i ≤ u i) {B : ℝ}
    (lo : ∑ i, l i ≤ B) (hi : B ≤ ∑ i, u i) :
    ∃ x : I → ℝ, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ ∑ i, x i = B := by
  rcases lo.eq_or_lt with eq | lt
  · exact ⟨l, fun i => ⟨le_rfl, ord i⟩, eq⟩
  let t := (B - ∑ i, l i) / ((∑ i, u i) - ∑ i, l i)
  have pos := sub_pos.mpr (lt.trans_le hi)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) pos.le
  have ht' : t ≤ 1 := (div_le_one pos).mpr (by linarith)
  refine ⟨fun i => l i + t * (u i - l i), fun i => ?_, ?_⟩
  · have h := sub_nonneg.mpr (ord i)
    exact ⟨le_add_of_nonneg_right (mul_nonneg ht h), by
      linarith [mul_le_mul_of_nonneg_right ht' h]⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    unfold t
    rw [div_mul_cancel₀ _ pos.ne']
    linarith

/-- Characterize the entire equilibrium rate set, including unused supply and ties. -/
theorem rate_iff (hl : ∀ i, 0 ≤ limit i) (B p : ℝ) :
    (∃ x, equilibrium limit value B p x) ↔
      0 ≤ p ∧ (∑ i, low limit value p i) ≤ B ∧
        (p = 0 ∨ B ≤ ∑ i, high limit value p i) := by
  have ord (i : I) : low limit value p i ≤ high limit value p i := by
    unfold low high
    split_ifs <;> first | exact le_rfl | exact hl i | linarith
  constructor
  · rintro ⟨x, hp, opt, hb, clear⟩
    have h i := (demand_iff limit value (hl i) p _).mp (opt i)
    refine ⟨hp, (Finset.sum_le_sum fun i _ => (h i).1).trans hb, clear.imp_right ?_⟩
    intro eq
    exact eq.ge.trans (Finset.sum_le_sum fun i _ => (h i).2)
  · rintro ⟨hp, lo, eq | hi⟩
    · exact ⟨low limit value p, hp, fun i =>
        (demand_iff limit value (hl i) p _).mpr ⟨le_rfl, ord i⟩, lo, Or.inl eq⟩
    · obtain ⟨x, hx, he⟩ := fill ord lo hi
      exact ⟨x, hp, fun i => (demand_iff limit value (hl i) p _).mpr (hx i),
        he.le, Or.inr he⟩

/-- A nonnegative ceiling permits clearing iff it covers strict demand.
The proof takes the first affordable breakpoint and compares its predecessor. -/
theorem ceiling_iff (hl : ∀ i, 0 ≤ limit i) (B c : ℝ) (hc : 0 ≤ c) :
    (∃ p ≤ c, ∃ x, equilibrium limit value B p x) ↔ ∑ i, low limit value c i ≤ B := by
  classical
  constructor
  · rintro ⟨p, hp, ex⟩
    refine le_trans (Finset.sum_le_sum ?_) ((rate_iff limit value hl B p).mp ex).2.1
    intro i _
    unfold low
    split_ifs <;> first | exact le_rfl | exact hl i | linarith
  · intro ok
    let points := insert 0 (insert c (Finset.univ.image value))
    let good := points.filter (fun p => 0 ≤ p ∧ ∑ i, low limit value p i ≤ B)
    have hcg : c ∈ good := Finset.mem_filter.mpr ⟨by simp [points], hc, ok⟩
    obtain ⟨p, hp, best⟩ := good.exists_min_image id ⟨c, hcg⟩
    obtain ⟨_, h0, hB⟩ := Finset.mem_filter.mp hp
    refine ⟨p, best c hcg, (rate_iff limit value hl B p).mpr ⟨h0, hB, ?_⟩⟩
    rcases h0.eq_or_lt with eq | pos
    · exact Or.inl eq.symm
    right
    let before := points.filter (· < p)
    have hz : 0 ∈ before := Finset.mem_filter.mpr ⟨by simp [points], pos⟩
    obtain ⟨q, hq, last⟩ := before.exists_max_image id ⟨0, hz⟩
    obtain ⟨hq', hqp⟩ := Finset.mem_filter.mp hq
    have over : B < ∑ i, low limit value q i := by
      by_contra! fit
      exact hqp.not_ge (best q (Finset.mem_filter.mpr ⟨hq', last 0 hz, fit⟩))
    refine over.le.trans (Finset.sum_le_sum fun i _ => ?_)
    have prev (h : value i < p) : value i ≤ q :=
      last _ (Finset.mem_filter.mpr ⟨by simp [points], h⟩)
    unfold low high
    split_ifs with h k
    · exact le_rfl
    · exact (h.not_ge (prev (lt_of_not_ge k))).elim
    · exact hl i
    · exact le_rfl

/-- A clearing spread and allocation exist even for an empty market. -/
theorem exists_equilibrium (hl : ∀ i, 0 ≤ limit i) {B : ℝ} (hb : 0 ≤ B) :
    ∃ p x, equilibrium limit value B p x := by
  classical
  let points := insert 0 (Finset.univ.image value)
  have hz : 0 ∈ points := Finset.mem_insert_self ..
  obtain ⟨c, _, h⟩ := points.exists_max_image id ⟨0, hz⟩
  have zero (i : I) : low limit value c i = 0 := by
    have le : value i ≤ c := h _ (by simp [points])
    exact ite_eq_right le.not_gt
  obtain ⟨p, _, ex⟩ := (ceiling_iff limit value hl B c (h 0 hz)).mpr (by simpa [zero] using hb)
  exact ⟨p, ex⟩

/-- Loans made only against strict requests at the posted spread. -/
def ration (B c : ℝ) (x : I → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ low limit value c i) ∧ (∑ i, x i) ≤ B

/-- Exact minimum denied volume. Indifferent borrowers are excluded from requests. -/
theorem denied (hl : ∀ i, 0 ≤ limit i) {B : ℝ} (hb : 0 ≤ B) (c : ℝ) :
    IsLeast {u : ℝ | ∃ x, ration limit value B c x ∧
      (∑ i, (low limit value c i - x i)) = u} (max 0 ((∑ i, low limit value c i) - B)) := by
  have req (i : I) : 0 ≤ low limit value c i := by
    unfold low
    split
    · exact hl i
    · exact le_rfl
  constructor
  · obtain ⟨x, hx, eq⟩ := fill (l := fun _ => 0) req
      (B := min B (∑ i, low limit value c i))
      (by rw [Finset.sum_const_zero]; exact le_min hb (Finset.sum_nonneg fun i _ => req i))
      (min_le_right _ _)
    refine ⟨x, ⟨hx, eq.le.trans (min_le_left _ _)⟩, ?_⟩
    rw [Finset.sum_sub_distrib, eq]
    rcases le_total B (∑ i, low limit value c i) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    · rw [min_eq_right h, sub_self, max_eq_left (sub_nonpos.mpr h)]
  · rintro _ ⟨x, ⟨hx, le⟩, rfl⟩
    rw [Finset.sum_sub_distrib]
    exact max_le (sub_nonneg.mpr (Finset.sum_le_sum fun i _ => (hx i).2))
      (sub_le_sub_left le _)

end MathEconLib.Examples.Choice.CreditClearing
