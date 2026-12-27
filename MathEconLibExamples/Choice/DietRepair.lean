/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.DietPrices
import Mathlib.Tactic.NormNum

/-!
# Repairing food access when existing stocks are insufficient

A delivery activity may add several foods at once. The authority pays only
for the change in usable stock. A feasible basket need not be affordable
to an individual household. Quantities and activities are divisible.

Apply finite LP duality to the price problem, which admits zero prices even
when the delivery system cannot possibly supply an adequate basket.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.DietRepair

open DietPrices MathEconLib.Optimization FiniteLP

variable {F N K : Type*} [Fintype F] [Fintype N] [Fintype K]

/-- A budget suffices if deliveries make at least one adequate basket available. -/
def CanFund (A : Matrix N F ℝ) (r : N → ℝ) (u : F → ℝ)
    (B : Matrix F K ℝ) (k : K → ℝ) (budget : ℝ) : Prop :=
  ∃ (x : F → ℝ) (z : K → ℝ), (∀ j, 0 ≤ z j) ∧
    Adequate A r (u + B.mulVec z) x ∧ dotProduct k z ≤ budget

/-- Nutrient values are covered by stock rents. The total rents on each
delivery bundle must be covered by its cost. -/
def Test (A : Matrix N F ℝ) (B : Matrix F K ℝ) (k : K → ℝ)
    (p : N → ℝ) (q : F → ℝ) : Prop :=
  Prices A 0 p q ∧ ∀ j, B.transpose.mulVec q j ≤ k j

variable {A : Matrix N F ℝ} {B : Matrix F K ℝ} {r p : N → ℝ} {u q x : F → ℝ}
  {k z : K → ℝ} {budget : ℝ}

section
variable [DecidableEq F]

private def system (A : Matrix N F ℝ) (B : Matrix F K ℝ) : Matrix (F ⊕ K) (N ⊕ F) ℝ :=
  Matrix.of (Sum.elim
    (fun i => Sum.elim (fun n => A n i) (fun l => if i = l then -1 else 0))
    (fun j => Sum.elim (fun _ => 0) (fun l => B l j)))

omit [Fintype K] in
private theorem test_iff (w : N ⊕ F → ℝ) :
    Feasible (system A B) (Sum.elim 0 k) w ↔
      Test A B k (fun n => w (.inl n)) (fun i => w (.inr i)) := by
  simp [Feasible, Test, Prices, system, Matrix.mulVec, dotProduct,
    Sum.forall, Fintype.sum_sum_type, ite_mul, and_assoc]

omit [Fintype N] in
private theorem plan_iff (y : F ⊕ K → ℝ) :
    Covers (system A B) (Sum.elim r (-u)) y ↔
      (∀ j, 0 ≤ y (.inr j)) ∧
      Adequate A r (u + B.mulVec (fun j => y (.inr j))) (fun i => y (.inl i)) := by
  simp only [Covers, Sum.forall, Matrix.mulVec, dotProduct, system, Matrix.transpose_apply,
    Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, add_zero, Pi.neg_apply, ite_mul, neg_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_neg_add_iff_add_le,
    add_neg_le_iff_le_add, Adequate, Pi.add_apply]
  constructor
  · rintro ⟨⟨hx, hz⟩, hr, hu⟩
    exact ⟨hz, hx, hr, fun i => by linarith [hu i]⟩
  · rintro ⟨hz, hx, hr, hu⟩
    exact ⟨⟨hx, hz⟩, hr, fun i => by linarith [hu i]⟩

end

private theorem bill (k : K → ℝ) (y : F ⊕ K → ℝ) :
    dotProduct (Sum.elim 0 k) y = dotProduct k (fun j => y (.inr j)) := by
  simp [dotProduct, Fintype.sum_sum_type]

private theorem claim (r : N → ℝ) (u : F → ℝ) (w : N ⊕ F → ℝ) :
    dotProduct (Sum.elim r (-u)) w =
      dotProduct r (fun n => w (.inl n)) - dotProduct u (fun i => w (.inr i)) := by
  simp [dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

/-- Any such price test certifies a lower bound for every delivery plan. -/
theorem lower_bound (h : CanFund A r u B k budget) (ht : Test A B k p q) :
    dotProduct r p - dotProduct u q ≤ budget := by
  classical
  obtain ⟨x, z, hz, hx, hb⟩ := h
  have he := weak ((test_iff (Sum.elim p q)).mpr ht)
    ((plan_iff (Sum.elim x z)).mpr ⟨hz, hx⟩)
  rw [claim, bill] at he
  exact he.trans hb

omit [Fintype K] in
private theorem start (A : Matrix N F ℝ) (B : Matrix F K ℝ) (hk : ∀ j, 0 ≤ k j) :
    Test A B k 0 0 := by
  simp [Test, Prices, hk]

/-- Exact budget test without assuming that repair is possible. -/
theorem budget_iff (hk : ∀ j, 0 ≤ k j) :
    CanFund A r u B k budget ↔
      ∀ p q, Test A B k p q → dotProduct r p - dotProduct u q ≤ budget := by
  classical
  refine ⟨fun h _ _ ht => lower_bound h ht, fun h => ?_⟩
  obtain ⟨y, hy, hb⟩ := prices (c := Sum.elim r (-u)) (M := budget)
    ((test_iff 0).mpr (start A B hk)) (fun w hw => by
      rw [claim]
      exact h _ _ ((test_iff w).mp hw))
  obtain ⟨hz, hx⟩ := (plan_iff y).mp hy
  rw [bill] at hb
  exact ⟨_, _, hz, hx, hb⟩

/-- A feasible repair admits one cheapest intervention and one price vector
that rules out all smaller budgets, including when some activities are free. -/
theorem minimum_repair (hk : ∀ j, 0 ≤ k j) (h : CanFund A r u B k budget) :
    ∃ x z p q, (∀ j, 0 ≤ z j) ∧ Adequate A r (u + B.mulVec z) x ∧
      Test A B k p q ∧ dotProduct k z = dotProduct r p - dotProduct u q ∧
      ∀ t, CanFund A r u B k t ↔ dotProduct k z ≤ t := by
  classical
  obtain ⟨w, y, hw, hy, he⟩ := strong (c := Sum.elim r (-u))
    ((test_iff 0).mpr (start A B hk)) ⟨budget, fun w hw => by
      rw [claim]
      exact lower_bound h ((test_iff w).mp hw)⟩
  rw [claim, bill] at he
  obtain ⟨hz, hx⟩ := (plan_iff y).mp hy
  have ht := (test_iff w).mp hw
  refine ⟨_, _, _, _, hz, hx, ht, he.symm, fun t => ?_⟩
  exact ⟨fun hf => he.ge.trans (lower_bound hf ht), fun hb => ⟨_, _, hz, hx, hb⟩⟩

/-- Even free access to every activity fails exactly when there is a
positive unmet claim to which no activity contributes positive rent. -/
theorem impossible_iff :
    (¬ ∃ (x : F → ℝ) (z : K → ℝ), (∀ j, 0 ≤ z j) ∧
      Adequate A r (u + B.mulVec z) x) ↔
    ∃ p q, Test A B 0 p q ∧ dotProduct u q < dotProduct r p := by
  have h : CanFund A r u B 0 0 ↔ ∃ (x : F → ℝ) (z : K → ℝ), (∀ j, 0 ≤ z j) ∧
      Adequate A r (u + B.mulVec z) x := by simp [CanFund]
  rw [← h, budget_iff (k := 0) (fun _ => le_rfl)]
  push Not
  simp only [sub_pos]

/-- Test existing stocks before choosing delivery options. -/
theorem shortage_iff :
    (¬ ∃ x, Adequate A r u x) ↔
      ∃ p q, Prices A 0 p q ∧ dotProduct u q < dotProduct r p := by
  simpa [Test] using
    (impossible_iff (A := A) (r := r) (u := u) (B := (0 : Matrix F Empty ℝ)))

/-- Add one divisible delivery option at index none. -/
def extend (B : Matrix F K ℝ) (b : F → ℝ) : Matrix F (Option K) ℝ :=
  Matrix.of fun i j => j.elim (b i) (B i)

omit [Fintype K] in
private theorem extend_test (b : F → ℝ) (fee : ℝ) :
    Test A (extend B b) (fun j => j.elim fee k) p q ↔
      Test A B k p q ∧ dotProduct b q ≤ fee := by
  constructor
  · rintro ⟨hp, ht⟩
    exact ⟨⟨hp, fun j => ht (some j)⟩, ht none⟩
  · rintro ⟨⟨hp, ht⟩, hb⟩
    refine ⟨hp, fun j => ?_⟩
    cases j with
    | none => exact hb
    | some j => exact ht j

/-- A new option strictly lowers the minimum bill iff every old optimal price
values the bundle above its unit fee. One high quote alone can be misleading. -/
theorem cheaper_iff (hk : ∀ j, 0 ≤ k j)
    (h : IsLeast {t | CanFund A r u B k t} budget) (b : F → ℝ) (fee : ℝ) (hf : 0 ≤ fee) :
    (∃ t, t < budget ∧ CanFund A r u (extend B b) (fun j => j.elim fee k) t) ↔
      ∀ p q, Test A B k p q → dotProduct r p - dotProduct u q = budget →
        fee < dotProduct b q := by
  have hn : ∀ j : Option K, 0 ≤ j.elim fee k := by
    rintro (_ | j)
    · exact hf
    · exact hk j
  constructor
  · rintro ⟨t, ht, hc⟩ p q hp he
    by_contra! hl
    exact ht.not_ge (he.ge.trans (lower_bound hc ((extend_test b fee).mpr ⟨hp, hl⟩)))
  · intro hall
    have hc : CanFund A r u (extend B b) (fun j => j.elim fee k) budget :=
      (budget_iff hn).mpr fun _ _ hp =>
        lower_bound h.1 ((extend_test b fee).mp hp).1
    obtain ⟨x, z, p, q, _, _, hp, he, hmin⟩ := minimum_repair hn hc
    have hl := (hmin budget).mp hc
    refine ⟨_, hl.lt_of_ne ?_, (hmin _).mpr le_rfl⟩
    intro eq
    obtain ⟨ht, hb⟩ := (extend_test b fee).mp hp
    exact hb.not_gt (hall p q ht (he.symm.trans eq))

namespace Bundles

/-- A unit of either food meets the corresponding requirement. -/
def identityYield : Matrix Bool Bool ℝ := Matrix.of fun i j => if i = j then 1 else 0

/-- Existing options deliver a single food each. The additional option
delivers one unit of both. A split price certificate shows that the exact
minimum is the cheaper of a bundle and two individual deliveries. -/
theorem joint (fee : ℝ) (hf : 0 ≤ fee) (budget : ℝ) :
    CanFund identityYield (fun _ => 1) 0 (extend identityYield (fun _ => 1))
      (fun j => j.elim fee (fun _ => 1)) budget ↔ min fee 2 ≤ budget := by
  let p := fun _ : Bool => min fee 2 / 2
  have hp : Test identityYield (extend identityYield (fun _ => 1))
      (fun j => j.elim fee (fun _ => 1)) p p := by
    apply (extend_test _ _).mpr
    have h₁ := min_le_left fee 2
    have h₂ := min_le_right fee 2
    have h₃ : 0 ≤ min fee 2 := le_min hf (by norm_num)
    norm_num [Test, Prices, identityYield, Matrix.mulVec, dotProduct, Bool.forall_bool, p]
    repeat' first | constructor | linarith
  constructor
  · intro h
    have hh := lower_bound h hp
    norm_num [dotProduct, p] at hh
    linarith
  · intro hb
    rcases le_total fee 2 with h | h
    · rw [min_eq_left h] at hb
      refine ⟨fun _ => 1, fun j => j.elim 1 (fun _ => 0), ?_, ?_, ?_⟩
      · rintro (_ | i) <;> norm_num
      · norm_num [Adequate, identityYield, extend, Matrix.mulVec, dotProduct, Bool.forall_bool,
          Fintype.sum_option]
      · simpa [dotProduct, Fintype.sum_option] using hb
    · rw [min_eq_right h] at hb
      refine ⟨fun _ => 1, fun j => j.elim 0 (fun _ => 1), ?_, ?_, ?_⟩
      · rintro (_ | i) <;> norm_num
      · norm_num [Adequate, identityYield, extend, Matrix.mulVec, dotProduct, Bool.forall_bool,
          Fintype.sum_option]
      · norm_num [dotProduct, Fintype.sum_option]
        linarith

/-- A common delivery costs one and supplies both foods. One optimal price
values a free first-food delivery at one, yet the second food still forces
the original bill. This rules out testing a single arbitrarily chosen optimum. -/
theorem misleading_quote :
    let B : Matrix Bool Unit ℝ := Matrix.of fun _ _ => 1
    let b := fun i : Bool => if i then (1 : ℝ) else 0
    let k := fun _ : Unit => (1 : ℝ)
    let r := fun _ : Bool => (1 : ℝ)
    Test identityYield B k b b ∧ dotProduct r b - dotProduct (0 : Bool → ℝ) b = 1 ∧
      0 < dotProduct b b ∧
      IsLeast {t | CanFund identityYield r 0 B k t} 1 ∧
      ¬ ∃ t, t < 1 ∧ CanFund identityYield r 0 (extend B b) (fun j => j.elim 0 k) t := by
  intro B b k r
  let d := fun i : Bool => if i then (0 : ℝ) else 1
  have hp : Test identityYield B k b b := by
    norm_num [Test, Prices, B, b, k, identityYield, Matrix.mulVec, dotProduct, Bool.forall_bool]
  have he : dotProduct r b - dotProduct (0 : Bool → ℝ) b = 1 := by
    norm_num [r, b, dotProduct]
  have hm : IsLeast {t | CanFund identityYield r 0 B k t} 1 := by
    refine ⟨⟨r, k, fun _ => zero_le_one, ?_, ?_⟩, fun t ht => he.ge.trans (lower_bound ht hp)⟩
    · norm_num [Adequate, B, r, k, identityYield, Matrix.mulVec, dotProduct, Bool.forall_bool]
    · norm_num [dotProduct, k]
  refine ⟨hp, he, by norm_num [b, dotProduct], hm, ?_⟩
  rw [cheaper_iff (fun _ => zero_le_one) hm b 0 le_rfl]
  intro h
  have hd : Test identityYield B k d d := by
    norm_num [Test, Prices, B, d, k, identityYield, Matrix.mulVec, dotProduct, Bool.forall_bool]
  have hh := h d d hd (by norm_num [dotProduct, r, d])
  norm_num [dotProduct, b, d] at hh

end Bundles

end MathEconLib.Examples.DietRepair
