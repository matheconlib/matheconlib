/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Probability.FinDist.Herfindahl
public import MathEconLib.Probability.FinDist.Simplex
import Mathlib.Tactic.Ring

/-!
# The Ellison–Glaeser dartboard conditional on natural advantages

A random partition assigns each plant a cluster label. Draw one independent location
per label and send every plant in the cluster there. Equality of labels makes links
symmetric and transitive. The partition law can be arbitrary given the common pairwise
link probability. In particular, links need not be mutually independent.

The second moment has a sampling interpretation. Two independent jobs come from the
same plant with probability H. Otherwise they still share a location draw with probability
s. These two events give the coefficient H + (1 − H)s on the conditional variance.

Glenn Ellison and Edward L. Glaeser (1997), *Geographic Concentration in U.S. Manufacturing
Industries: A Dartboard Approach*, JPE 105(5), 889–927, Section II, Proposition 1.
[DOI: 10.1086/262098](https://doi.org/10.1086/262098).
-/

@[expose] public section
noncomputable section

open MathEconLib.Probability

namespace MathEconLibExamples.EllisonGlaeser

variable {P R C W : Type*} [Fintype P] [Fintype R] [Fintype C] [Fintype W]
  [DecidableEq R] [DecidableEq C]

/-- Employment share in region `i` from plant weights `z` and plant locations `v`. -/
def share (z : FinDist P) (v : P → R) (i : R) : ℝ :=
  z.expect fun k ↦ if v k = i then 1 else 0

/-- Raw geographic concentration relative to aggregate regional shares `x`. -/
def raw (x : FinDist R) (z : FinDist P) (v : P → R) : ℝ :=
  ∑ i, (share z v i - x i) ^ 2

/-- Equation (5). Statistical interpretation requires both dispersion factors to be positive. -/
def index (x : FinDist R) (z : FinDist P) (v : P → R) : ℝ :=
  (raw x z v - (1 - x.herfindahl) * z.herfindahl) /
    ((1 - x.herfindahl) * (1 - z.herfindahl))

/-- Expectation over the partition and the independent draws of its clusters.
Unused labels are harmless. Each label carries the same conditional location law `p`. -/
def draw (law : FinDist W) (cluster : W → P → C) (p : FinDist R)
    (stat : (P → R) → ℝ) : ℝ :=
  law.expect fun w ↦ (FinDist.productD (β := fun _ : C ↦ R) (fun _ ↦ p)).expect
    fun v ↦ stat (v ∘ cluster w)

/-- Each distinct pair is linked with probability `s`. -/
def LinkedWith (law : FinDist W) (cluster : W → P → C) (s : ℝ) : Prop :=
  ∀ j k, j ≠ k → law.expect (fun w ↦ if cluster w j = cluster w k then (1 : ℝ) else 0) = s

private lemma swap {A B : Type*} [Fintype A] [Fintype B]
    (d : FinDist A) (e : FinDist B) (f : A → B → ℝ) :
    d.expect (fun a ↦ e.expect (f a)) = e.expect (fun b ↦ d.expect fun a ↦ f a b) := by
  simp only [FinDist.expect, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

private lemma affine {A : Type*} [Fintype A] (d : FinDist A) (f : A → ℝ) (a b : ℝ) :
    d.expect (fun i ↦ a + b * f i) = a + b * d.expect f := by
  rw [d.expect_const_add a (fun i ↦ b * f i)]
  exact congrArg (a + ·) (d.expect_smul b f)

private lemma centered_sq (z : FinDist P) (f : P → ℝ) (x : ℝ) :
    (z.expect f - x) ^ 2 =
      z.expect fun j ↦ z.expect fun k ↦ (f j - x) * (f k - x) := by
  have h : z.expect (fun k ↦ f k - x) = z.expect f - x :=
    (z.expect_sub f (fun _ ↦ x)).trans (by rw [FinDist.expect_const])
  have hm (a : ℝ) : z.expect (fun k ↦ a * (f k - x)) = a * (z.expect f - x) :=
    (z.expect_smul a (fun k ↦ f k - x)).trans (by rw [h, smul_eq_mul])
  simp_rw [hm, mul_comm (f _ - x) (z.expect f - x)]
  rw [hm, sq]

omit [DecidableEq R] in
private lemma product_expect (p : FinDist R) (g : C → R → ℝ) :
    (FinDist.productD (β := fun _ : C ↦ R) (fun _ ↦ p)).expect
      (fun v ↦ ∏ c, g c (v c)) = ∏ c, p.expect (g c) := by
  simp only [FinDist.expect, smul_eq_mul, FinDist.pmf_eq_coe]
  rw [Fintype.prod_sum (κ := fun _ : C ↦ R) (fun c r ↦ p r * g c r)]
  simp only [Finset.prod_mul_distrib]
  rfl

omit [DecidableEq R] in
private lemma pair (p : FinDist R) (a b : C) (f : R → ℝ) :
    (FinDist.productD (β := fun _ : C ↦ R) (fun _ ↦ p)).expect
      (fun v ↦ f (v a) * f (v b)) =
      if a = b then p.expect (fun r ↦ f r ^ 2) else p.expect f ^ 2 := by
  let g := fun (c : C) (r : R) ↦
    (if a = c then f r else 1) * (if b = c then f r else 1)
  have hv (v : C → R) : (∏ c, g c (v c)) = f (v a) * f (v b) := by
    simp only [g, Finset.prod_mul_distrib, Fintype.prod_ite_eq]
  simp_rw [← hv, product_expect]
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

private def deviation (i : R) (x : ℝ) (r : R) : ℝ := (if r = i then 1 else 0) - x

private lemma pair_deviation (p : FinDist R) (i : R) (x : ℝ) (a b : C) :
    (FinDist.productD (β := fun _ : C ↦ R) (fun _ ↦ p)).expect
      (fun v ↦ deviation i x (v a) * deviation i x (v b)) =
      (p i - x) ^ 2 + (p i * (1 - p i)) * (if a = b then 1 else 0) := by
  have h : p.expect (fun r ↦ if r = i then (1 : ℝ) else 0) = p i := by
    simp [FinDist.expect]
  have h₁ : p.expect (deviation i x) = p i - x :=
    (p.expect_sub (fun r ↦ if r = i then (1 : ℝ) else 0) (fun _ ↦ x)).trans
      (by rw [h, FinDist.expect_const])
  have h₂ (r : R) : deviation i x r ^ 2 = x ^ 2 + (1 - 2 * x) * (if r = i then 1 else 0) := by
    unfold deviation
    split <;> ring
  rw [pair, h₁]
  simp_rw [h₂, affine, h]
  split <;> ring

/-- Conditional mean squared deviation in one region, derived from the cluster draws. -/
theorem draw_sq (law : FinDist W) (cluster : W → P → C) {s : ℝ}
    (links : LinkedWith law cluster s) (z : FinDist P) (p : FinDist R) (i : R) (x : ℝ) :
    draw law cluster p (fun v ↦ (share z v i - x) ^ 2) =
      (p i - x) ^ 2 + p i * (1 - p i) * (s + (1 - s) * z.herfindahl) := by
  classical
  have hl (j k : P) :
      law.expect (fun w ↦ if cluster w j = cluster w k then (1 : ℝ) else 0) =
        s + (1 - s) * (if j = k then 1 else 0) := by
    by_cases h : j = k
    · subst k
      simp [FinDist.expect_const]
    simp [links j k h, h]
  unfold draw share
  simp_rw [centered_sq, Function.comp_apply]
  have hs (d : FinDist (C → R)) (f : (C → R) → P → ℝ) :
      d.expect (fun v ↦ z.expect (f v)) = z.expect (fun j ↦ d.expect fun v ↦ f v j) :=
    swap d z f
  simp_rw [hs, show ∀ r : R, (if r = i then 1 else 0) - x = deviation i x r from fun _ ↦ rfl,
    pair_deviation, swap law z, affine, hl, affine, FinDist.expect_same]

omit [DecidableEq R] in
private lemma expect_sum {A : Type*} [Fintype A] (d : FinDist A) (f : A → R → ℝ) :
    d.expect (fun a ↦ ∑ i, f a i) = ∑ i, d.expect (fun a ↦ f a i) := by
  simp only [FinDist.expect, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Raw concentration averaged over locations and links at given regional probabilities. -/
theorem draw_raw (law : FinDist W) (cluster : W → P → C) {s : ℝ}
    (links : LinkedWith law cluster s) (x : FinDist R) (z : FinDist P) (p : FinDist R) :
    draw law cluster p (raw x z) = ∑ i, ((p i - x i) ^ 2 +
      p i * (1 - p i) * (s + (1 - s) * z.herfindahl)) := by
  unfold draw raw
  simp_rw [expect_sum]
  exact Finset.sum_congr rfl fun i _ ↦ draw_sq law cluster links z p i (x i)

private lemma expect_normalize {A : Type*} [Fintype A] (d : FinDist A) (f : A → ℝ) (a b : ℝ) :
      d.expect (fun i ↦ (f i - a) / b) = (d.expect f - a) / b := by
    simp_rw [div_eq_inv_mul]
    exact (d.expect_smul b⁻¹ (fun i ↦ f i - a)).trans
      (by rw [smul_eq_mul, show d.expect (fun i ↦ f i - a) = d.expect f - a from
        (d.expect_sub f (fun _ ↦ a)).trans (by rw [FinDist.expect_const])])

/-- Normalizing the statistic commutes with both stages of the random draw. -/
theorem draw_index (law : FinDist W) (cluster : W → P → C)
    (x : FinDist R) (z : FinDist P) (p : FinDist R) :
    draw law cluster p (index x z) =
      (draw law cluster p (raw x z) - (1 - x.herfindahl) * z.herfindahl) /
        ((1 - x.herfindahl) * (1 - z.herfindahl)) := by
  unfold draw index
  simp_rw [expect_normalize]

end MathEconLibExamples.EllisonGlaeser
