/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ForMathlib.WeightedSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial congestion prices for shared resources

Divisible tasks can use several resources, such as a model server and a review queue.
At load `x e`, resource `e` has latency `b e + a e * x e`. Its quote includes a fraction
`θ e` of the external delay. Payments are transfers and do not enter physical cost.

* `load_comparison` turns minimum-quote route choices into a comparison at fixed quotes.
  It is the common-route specialization of `classLoad_comparison`.
* `load_approx_comparison` allows each class a quote tolerance `η i`. The aggregate
  error is `∑ i, m i * η i`, where `m i` is that class's demand.
* `classLoad_comparison` and `classLoad_approx_comparison` are the same statements
  for a route type `A i` depending on the class.
* `gap_eq` separates the quoted cost difference from two quadratic terms.
* `cost_le_of_comparison` bounds the loss even when the comparison has additive error.
* `efficiency_bound` uses a uniform bound on pricing errors. At half pricing the cost
  factor is at most 16/15 under exact choice; with additive comparison error `ε`,
  `C(x) ≤ (16/15) * (C(y) + ε)`. At full pricing an exact comparison certifies optimality.
* `two_queue_sharp` attains the bound for every uniform fraction between zero and one.

The untolled benchmark is Tim Roughgarden and Éva Tardos (2002), “How Bad Is Selfish
Routing?”, Journal of the ACM 49(2), 236–259. The estimates below compare a supplied
allocation to any alternative. They do not require equilibrium existence.
-/

@[expose] public section

namespace MathEconLib.Competition.CongestionPricing

open Finset

variable {E : Type*} [Fintype E]

section Routes

variable {I A : Type*} [Fintype I] [Fintype A]
  (use : I → A → E → ℝ)

/-- Total resource requirements of a routing table by task class and route. -/
noncomputable def load (x : I → A → ℝ) (e : E) : ℝ :=
  ∑ i, ∑ r, x i r * use i r e

end Routes

section ClassRoutes

variable {I : Type*} [Fintype I] {A : I → Type*} [∀ i, Fintype (A i)]
  (use : (i : I) → A i → E → ℝ)

/-- Total load with a separate finite route type for each commodity. -/
noncomputable def classLoad (x : (i : I) → A i → ℝ) (e : E) : ℝ :=
  ∑ i, ∑ r, x i r * use i r e

private theorem classBill_eq (x : (i : I) → A i → ℝ) (q : E → ℝ) :
    ∑ e, classLoad use x e * q e = ∑ i, ∑ r, x i r * (∑ e, use i r e * q e) := by
  simp only [classLoad, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

/-- Exact minimum-quote choice for commodity-specific routes, including empty route
types and zero demand. `load_comparison` is the specialization to a common route type. -/
theorem classLoad_comparison (x y : (i : I) → A i → ℝ) (q : E → ℝ)
    (hy : ∀ i r, 0 ≤ y i r) (hm : ∀ i, ∑ r, y i r = ∑ r, x i r)
    (h : ∀ i r, 0 < x i r → ∀ s,
      ∑ e, use i r e * q e ≤ ∑ e, use i s e * q e) :
    ∑ e, classLoad use x e * q e ≤ ∑ e, classLoad use y e * q e := by
  rw [classBill_eq, classBill_eq]
  apply sum_le_sum
  intro i _
  have hi := Fintype.sum_mul_le_sum_mul_of_forall_pos_le
    (f := fun r ↦ -(∑ e, use i r e * q e)) (hy i) (hm i)
    (fun r hr s ↦ neg_le_neg (h i r hr s))
  simpa only [mul_neg, sum_neg_distrib, neg_le_neg_iff] using hi

/-- The class error is demand times the per-unit error, without normalization or
division by demand. This also covers a class with no available routes. -/
theorem classLoad_approx_comparison (x y : (i : I) → A i → ℝ) (q : E → ℝ)
    (η : I → ℝ)
    (hx : ∀ i r, 0 ≤ x i r) (hy : ∀ i r, 0 ≤ y i r)
    (hm : ∀ i, ∑ r, y i r = ∑ r, x i r)
    (h : ∀ i r, 0 < x i r → ∀ s,
      ∑ e, use i r e * q e ≤ (∑ e, use i s e * q e) + η i) :
    ∑ e, classLoad use x e * q e ≤ (∑ e, classLoad use y e * q e) +
      ∑ i, (∑ r, x i r) * η i := by
  rw [classBill_eq, classBill_eq, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let c : A i → ℝ := fun r ↦ ∑ e, use i r e * q e
  let m : ℝ := ∑ r, x i r
  change ∑ r, x i r * c r ≤ (∑ r, y i r * c r) + m * η i
  have hmy : ∑ r, y i r = m := hm i
  have hmn : 0 ≤ m := sum_nonneg fun r _ ↦ hx i r
  rcases hmn.eq_or_lt with hm0 | hmp
  · have hxx : ∀ r, x i r = 0 :=
      fun r ↦ (sum_eq_zero_iff_of_nonneg fun r _ ↦ hx i r).mp hm0.symm r (mem_univ r)
    have hyy : ∀ r, y i r = 0 :=
      fun r ↦ (sum_eq_zero_iff_of_nonneg fun r _ ↦ hy i r).mp
        (hmy.trans hm0.symm) r (mem_univ r)
    simp [hxx, hyy, ← hm0]
  · have hpoint (s : A i) : ∑ r, x i r * c r ≤ m * (c s + η i) := by
      rw [show m = ∑ r, x i r from rfl, sum_mul]
      apply sum_le_sum
      intro r _
      rcases (hx i r).eq_or_lt with hr | hr
      · simp [← hr]
      · exact mul_le_mul_of_nonneg_left (h i r hr s) hr.le
    have hh : ∑ s, y i s * (∑ r, x i r * c r) ≤
        ∑ s, y i s * (m * (c s + η i)) :=
      sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hpoint s) (hy i s)
    rw [← sum_mul, hmy] at hh
    have he : (∑ s, y i s * (m * (c s + η i))) =
        m * ((∑ s, y i s * c s) + m * η i) := by
      calc
        _ = ∑ s, m * (y i s * (c s + η i)) := by
          apply sum_congr rfl
          intro s _
          ring
        _ = _ := by rw [← mul_sum]; simp only [mul_add, sum_add_distrib, ← sum_mul, hmy]
    rw [he] at hh
    exact le_of_mul_le_mul_left hh hmp

end ClassRoutes

section CommonRoutes

variable {I A : Type*} [Fintype I] [Fintype A]
  (use : I → A → E → ℝ)

/-- If every used route has minimum quoted cost for its class, reassignment preserving
each class mass cannot reduce the bill at those fixed quotes. Zero masses are allowed.
This is the specialization of `classLoad_comparison` to one route type for every class. -/
theorem load_comparison (x y : I → A → ℝ) (q : E → ℝ)
    (hy : ∀ i r, 0 ≤ y i r) (hm : ∀ i, ∑ r, y i r = ∑ r, x i r)
    (h : ∀ i r, 0 < x i r → ∀ s,
      ∑ e, use i r e * q e ≤ ∑ e, use i s e * q e) :
    ∑ e, load use x e * q e ≤ ∑ e, load use y e * q e :=
  classLoad_comparison (A := fun _ ↦ A) use x y q hy hm h

/-- If every positively used route of class `i` is within `η i` of minimum quoted cost,
the aggregate error is `∑ i, m i * η i`, where `m i = ∑ r, x i r` is class demand.
This is the specialization of `classLoad_approx_comparison` to a common route type.
With `η = 0` and nonnegative chosen flow, the conclusion is that of `load_comparison`. -/
theorem load_approx_comparison (x y : I → A → ℝ) (q : E → ℝ) (η : I → ℝ)
    (hx : ∀ i r, 0 ≤ x i r) (hy : ∀ i r, 0 ≤ y i r)
    (hm : ∀ i, ∑ r, y i r = ∑ r, x i r)
    (h : ∀ i r, 0 < x i r → ∀ s,
      ∑ e, use i r e * q e ≤ (∑ e, use i s e * q e) + η i) :
    ∑ e, load use x e * q e ≤ (∑ e, load use y e * q e) +
      ∑ i, (∑ r, x i r) * η i :=
  classLoad_approx_comparison (A := fun _ ↦ A) use x y q η hx hy hm h

end CommonRoutes

variable (a b θ x y : E → ℝ)

/-- Aggregate delay, excluding transfers. -/
noncomputable def cost : ℝ := ∑ e, x e * (b e + a e * x e)

/-- Per-unit latency plus a fraction of marginal external delay. -/
noncomputable def quote (e : E) : ℝ := b e + (1 + θ e) * a e * x e

/-- Exact comparison at the current quote, with a resource-specific pricing correction.
This identity requires no sign or feasibility assumptions. -/
theorem gap_eq :
    cost a b y + ∑ e, a e * ((1 - θ e) * x e / 2) ^ 2 =
      cost a b x + ((∑ e, y e * quote a b θ x e) - ∑ e, x e * quote a b θ x e) +
        ∑ e, a e * (y e - (1 + θ e) * x e / 2) ^ 2 := by
  unfold cost quote
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  ring

/-- Each queue contributes a quadratic penalty for the unpriced part of its externality.
The scalar error can cover approximate route choice at the posted quotes. -/
theorem cost_le_of_comparison (ha : ∀ e, 0 ≤ a e) {ε : ℝ}
    (h : ∑ e, x e * quote a b θ x e ≤ (∑ e, y e * quote a b θ x e) + ε) :
    cost a b x ≤ cost a b y + ε + ∑ e, a e * ((1 - θ e) * x e / 2) ^ 2 := by
  have hn : 0 ≤ ∑ e, a e * (y e - (1 + θ e) * x e / 2) ^ 2 :=
    sum_nonneg fun e _ ↦ mul_nonneg (ha e) (sq_nonneg _)
  linarith only [gap_eq a b θ x y, h, hn]

/-- With full marginal prices the comparison error bounds physical cost regret directly. -/
theorem full_price_bound (ha : ∀ e, 0 ≤ a e) {ε : ℝ}
    (h : ∑ e, x e * quote a b (fun _ ↦ 1) x e ≤
      (∑ e, y e * quote a b (fun _ ↦ 1) x e) + ε) :
    cost a b x ≤ cost a b y + ε := by
  simpa using cost_le_of_comparison a b (fun _ ↦ 1) x y ha h

/-- A common bound on underpricing or overpricing gives a guarantee without dividing by
the benchmark cost. It is informative as a ratio for `δ < 2` and positive benchmark cost. -/
theorem efficiency_bound (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e) (hx : ∀ e, 0 ≤ x e)
    {δ ε : ℝ} (hδ : ∀ e, |1 - θ e| ≤ δ)
    (h : ∑ e, x e * quote a b θ x e ≤ (∑ e, y e * quote a b θ x e) + ε) :
    (1 - δ ^ 2 / 4) * cost a b x ≤ cost a b y + ε := by
  have hp : ∑ e, a e * ((1 - θ e) * x e / 2) ^ 2 ≤ δ ^ 2 / 4 * cost a b x := by
    rw [cost, mul_sum]
    apply sum_le_sum
    intro e _
    have hs : (1 - θ e) ^ 2 ≤ δ ^ 2 :=
      sq_le_sq.mpr ((hδ e).trans (le_abs_self δ))
    have h₁ := mul_le_mul_of_nonneg_left hs (mul_nonneg (ha e) (sq_nonneg (x e)))
    have h₂ := mul_nonneg (sq_nonneg δ) (mul_nonneg (hx e) (hb e))
    nlinarith only [h₁, h₂]
  nlinarith only [hp, cost_le_of_comparison a b θ x y ha h]

/-- One unit can use a queue with latency equal to load or a constant-time alternative
with latency `1 + t`. Routing all work to the first queue minimizes the quoted bill
at those loads. The split given below minimizes physical cost and realizes equality. -/
theorem two_queue_sharp (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    let a : Bool → ℝ := fun i ↦ if i then 1 else 0
    let b : Bool → ℝ := fun i ↦ if i then 0 else 1 + t
    let x : Bool → ℝ := fun i ↦ if i then 1 else 0
    let y : Bool → ℝ := fun i ↦ if i then (1 + t) / 2 else (1 - t) / 2
    let q := quote a b (fun _ ↦ t) x
    (∀ i, 0 ≤ y i) ∧ (∑ i, y i) = 1 ∧ cost a b x = 1 ∧
      cost a b y = (1 - (1 - t) ^ 2 / 4) * cost a b x ∧
      ∀ z : Bool → ℝ, (∑ i, z i) = 1 →
        (∑ i, x i * q i) = (∑ i, z i * q i) ∧ cost a b y ≤ cost a b z := by
  intro a b x y q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i <;> simp [y] <;> linarith
  · simp [y]
    ring
  · simp [cost, x, a, b]
  · simp [cost, x, y, a, b]
    ring
  · intro z hz
    simp at hz
    have he : z false = 1 - z true := by linarith
    constructor
    · simp [q, quote, a, b, x, he]
      ring
    · simp [cost, a, b, y, he]
      nlinarith only [sq_nonneg (z true - (1 + t) / 2)]

end MathEconLib.Competition.CongestionPricing
