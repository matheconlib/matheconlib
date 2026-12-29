/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Probability.FinDist.Simplex
public import MathEconLib.Probability.FinDist.Expect

/-!
# Expectations under independent finite draws

Independent draws permit summation in either order. Products of coordinate payoffs
factor when each coordinate occurs once. Repeated coordinates instead contribute
their own second moment.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

/-- Interchange two finite expectations under independent laws. -/
theorem expect_comm {A B : Type*} [Fintype A] [Fintype B]
    (d : FinDist A) (e : FinDist B) (f : A → B → ℝ) :
    d.expect (fun a ↦ e.expect (f a)) = e.expect (fun b ↦ d.expect fun a ↦ f a b) := by
  simp only [FinDist.expect, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Expectation commutes with summing a finite family of real payoffs. -/
theorem expect_sum {A R : Type*} [Fintype A] [Fintype R] (d : FinDist A) (f : A → R → ℝ) :
    d.expect (fun a ↦ ∑ i, f a i) = ∑ i, d.expect (fun a ↦ f a i) := by
  simp only [FinDist.expect, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

variable {C R : Type*} [Fintype C] [DecidableEq C] [Fintype R]

/-- Under a product law each coordinate may have its own type, law and payoff. -/
theorem expect_productD_prod {β : C → Type*} [∀ c, Fintype (β c)]
    (p : ∀ c, FinDist (β c)) (g : ∀ c, β c → ℝ) :
    (productD p).expect (fun v ↦ ∏ c, g c (v c)) = ∏ c, (p c).expect (g c) := by
  simp only [expect, smul_eq_mul, pmf_eq_coe]
  rw [Fintype.prod_sum (κ := β) (fun c r ↦ p c r * g c r)]
  simp only [Finset.prod_mul_distrib]
  rfl

/-- Second product moment of two observations from an i.i.d. profile. The diagonal
uses one observation twice, while off the diagonal the means multiply. -/
theorem expect_productD_mul_self (p : FinDist R) (a b : C) (f : R → ℝ) :
    (FinDist.productD (β := fun _ : C ↦ R) (fun _ ↦ p)).expect
      (fun v ↦ f (v a) * f (v b)) =
      if a = b then p.expect (fun r ↦ f r ^ 2) else p.expect f ^ 2 := by
  let g := fun (c : C) (r : R) ↦
    (if a = c then f r else 1) * (if b = c then f r else 1)
  have hv (v : C → R) : (∏ c, g c (v c)) = f (v a) * f (v b) := by
    simp only [g, Finset.prod_mul_distrib, Fintype.prod_ite_eq]
  simp_rw [← hv, expect_productD_prod]
  by_cases hab : a = b
  · subst b
    have h (c : C) : p.expect (g c) = if a = c then p.expect (fun r ↦ f r ^ 2) else 1 := by
      by_cases hc : a = c <;> simp [g, hc, sq, FinDist.expect_const]
    simp [h]
  · have h (c : C) : p.expect (g c) =
        (if a = c then p.expect f else 1) * (if b = c then p.expect f else 1) := by
      by_cases hc : a = c
      · subst c
        simp [g, Ne.symm hab]
      by_cases hd : b = c <;> simp [g, hc, hd, FinDist.expect_const]
    simp only [h, Finset.prod_mul_distrib, Fintype.prod_ite_eq, ite_eq_right hab, sq]

end MathEconLib.Probability.FinDist
