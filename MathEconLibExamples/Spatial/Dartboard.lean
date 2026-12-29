/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Spatial.EllisonGlaeser
public import MathEconLib.Probability.FinDist.ProductExpect
import Mathlib.Tactic.Ring

/-!
# The Ellison–Glaeser dartboard conditional on natural advantages

A random partition assigns each plant a cluster label. Draw one independent location
per label and send every plant in the cluster there. Equality of labels makes links
symmetric and transitive. First hold the partition fixed, then average over an
arbitrary partition law. The coefficient on the conditional variance is the
expected Herfindahl index of cluster employment shares.

Two independent jobs belong to the same plant with probability H. Conditional
on distinct plants, let s be the probability that they use the same location draw.
Thus the expected cluster index is H + (1 − H)s. The common probability for every
pair of distinct plants in the paper gives this s independently of plant sizes.
With heterogeneous links, employment weights matter for s too.

Glenn Ellison and Edward L. Glaeser (1997), *Geographic Concentration in U.S. Manufacturing
Industries: A Dartboard Approach*, JPE 105(5), 889–927, Section II, Proposition 1.
[DOI: 10.1086/262098](https://doi.org/10.1086/262098).
-/

@[expose] public section
noncomputable section

open MathEconLib.Probability MathEconLib.Spatial.EllisonGlaeser

namespace MathEconLibExamples.EllisonGlaeser

variable {P R C W : Type*} [Fintype P] [Fintype R] [Fintype C] [Fintype W]
  [DecidableEq R] [DecidableEq C]

/-- Expectation over the partition and the independent draws of its clusters.
Unused labels are harmless. Each label carries the same conditional location law `p`. -/
def draw (law : FinDist W) (cluster : W → P → C) (p : FinDist R)
    (stat : (P → R) → ℝ) : ℝ :=
  law.expect fun w ↦ (FinDist.productD (β := fun _ : C ↦ R) (fun _ ↦ p)).expect
    fun v ↦ stat (v ∘ cluster w)

/-- Each distinct pair is linked with probability `s`. -/
def LinkedWith (law : FinDist W) (cluster : W → P → C) (s : ℝ) : Prop :=
  ∀ j k, j ≠ k → law.expect (fun w ↦ if cluster w j = cluster w k then (1 : ℝ) else 0) = s

private lemma expect_comm {A B V : Type*} [Fintype A] [Fintype B] [AddCommMonoid V]
    [Module ℝ V] (d : FinDist A) (e : FinDist B) (f : A → B → V) :
    d.expect (fun a ↦ e.expect (f a)) = e.expect (fun b ↦ d.expect fun a ↦ f a b) := by
  simp only [FinDist.expect_eq_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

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
/-- Second product moment of two observations from an i.i.d. profile. The diagonal
uses one observation twice, while off the diagonal the means multiply. -/
private lemma pairMoment (p : FinDist R) (a b : C) (f : R → ℝ) :
    (FinDist.productD (β := fun _ : C ↦ R) (fun _ ↦ p)).expect
      (fun v ↦ f (v a) * f (v b)) =
      if a = b then p.expect (fun r ↦ f r ^ 2) else p.expect f ^ 2 := by
  let g := fun (c : C) (r : R) ↦
    (if a = c then f r else 1) * (if b = c then f r else 1)
  have hv (v : C → R) : (∏ c, g c (v c)) = f (v a) * f (v b) := by
    simp only [g, Finset.prod_mul_distrib, Fintype.prod_ite_eq]
  simp_rw [← hv, FinDist.expect_productD_prod]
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
  rw [pairMoment, h₁]
  simp_rw [h₂, affine, h]
  split <;> ring

/-- One independent location draw per cluster. Averaging the two indicator
deviations separately gives the square of the bias for distinct clusters.
A repeated cluster contributes the indicator variance as well. -/
private lemma independent_sq (z : FinDist C) (p : FinDist R) (i : R) (x : ℝ) :
    (FinDist.productD (β := fun _ : C ↦ R) (fun _ ↦ p)).expect
        (fun v ↦ (z.map v i - x) ^ 2) =
      (p i - x) ^ 2 + p i * (1 - p i) * z.herfindahl := by
  have hs (d : FinDist (C → R)) (f : (C → R) → C → ℝ) :
      d.expect (fun v ↦ z.expect (f v)) = z.expect (fun j ↦ d.expect fun v ↦ f v j) :=
    expect_comm d z f
  simp_rw [FinDist.map_apply_eq_expect, centered_sq, hs,
    show ∀ r : R, (if r = i then 1 else 0) - x = deviation i x r from fun _ ↦ rfl,
    pair_deviation, affine, FinDist.expect_same]

/-- Conditional on the partition, plants can be grouped before locations are drawn. -/
theorem fixed_partition (c : P → C) (x : FinDist R) (z : FinDist P) (p : FinDist R) :
    (FinDist.productD (β := fun _ : C ↦ R) (fun _ ↦ p)).expect
        (fun v ↦ raw x (z.map (v ∘ c))) =
      raw x p + (1 - p.herfindahl) * (z.map c).herfindahl := by
  unfold raw
  simp_rw [← FinDist.map_map z c, FinDist.expect_sum, independent_sq]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, FinDist.sum_mul_one_sub_eq_one_sub_herfindahl]

/-- Raw concentration for any random partition. Dependence among links is unrestricted. -/
theorem partition_mean (law : FinDist W) (c : W → P → C) (x : FinDist R)
    (z : FinDist P) (p : FinDist R) :
    draw law c p (fun v ↦ raw x (z.map v)) =
      raw x p + (1 - p.herfindahl) * law.expect (fun w ↦ (z.map (c w)).herfindahl) := by
  unfold draw
  simp_rw [fixed_partition, affine]

/-- The common-link hypothesis is used only to compute the expected cluster HHI. -/
theorem expected_cluster_herfindahl {law : FinDist W} {c : W → P → C} {s : ℝ}
    (links : LinkedWith law c s) (z : FinDist P) :
    law.expect (fun w ↦ (z.map (c w)).herfindahl) =
      z.herfindahl + (1 - z.herfindahl) * s := by
  classical
  have hl (j k : P) :
      law.expect (fun w ↦ if c w j = c w k then (1 : ℝ) else 0) =
        s + (1 - s) * (if j = k then 1 else 0) := by
    by_cases h : j = k
    · subst k
      simp [FinDist.expect_const]
    simp [links j k h, h]
  simp_rw [FinDist.herfindahl_map, expect_comm law z, hl, affine, FinDist.expect_same]
  ring

/-- For two independent jobs, the probability of sharing a cluster conditional
on belonging to different plants. Use this quantity only when the plant HHI is below one. -/
def effectiveLink (law : FinDist W) (c : W → P → C) (z : FinDist P) : ℝ :=
  (law.expect (fun w ↦ (z.map (c w)).herfindahl) - z.herfindahl) / (1 - z.herfindahl)

/-- The weighting by pairs of jobs produces a probability. -/
theorem effectiveLink_mem (law : FinDist W) (c : W → P → C) (z : FinDist P)
    (hz : z.herfindahl < 1) : effectiveLink law c z ∈ Set.Icc (0 : ℝ) 1 := by
  have lo := law.expect_mono (fun _ ↦ z.herfindahl) (fun w ↦ (z.map (c w)).herfindahl)
    (fun w ↦ z.herfindahl_le_map (c w))
  have hi := law.expect_mono (fun w ↦ (z.map (c w)).herfindahl) (fun _ ↦ 1)
    (fun w ↦ (z.map (c w)).herfindahl_le_one)
  rw [FinDist.expect_const] at lo hi
  exact ⟨div_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hz.le),
    (div_le_one (sub_pos.mpr hz)).mpr (sub_le_sub hi le_rfl)⟩

/-- Under the common-link assumption the weighting has no effect. -/
theorem effectiveLink_eq_of_linkedWith {law : FinDist W} {c : W → P → C} {s : ℝ}
    (links : LinkedWith law c s) (z : FinDist P) (hz : z.herfindahl < 1) :
    effectiveLink law c z = s := by
  rw [effectiveLink, expected_cluster_herfindahl links, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (sub_pos.mpr hz).ne']

/-- The regional second moment in the common-link model. -/
theorem draw_sq (law : FinDist W) (cluster : W → P → C) {s : ℝ}
    (links : LinkedWith law cluster s) (z : FinDist P) (p : FinDist R) (i : R) (x : ℝ) :
    draw law cluster p (fun v ↦ (z.map v i - x) ^ 2) =
      (p i - x) ^ 2 + p i * (1 - p i) * (s + (1 - s) * z.herfindahl) := by
  unfold draw
  simp_rw [← FinDist.map_map, independent_sq, affine,
    expected_cluster_herfindahl links]
  ring

/-- Regional contributions to raw concentration in the common-link model. -/
theorem draw_raw (law : FinDist W) (cluster : W → P → C) {s : ℝ}
    (links : LinkedWith law cluster s) (x : FinDist R) (z : FinDist P) (p : FinDist R) :
    draw law cluster p (fun v ↦ raw x (z.map v)) = ∑ i, ((p i - x i) ^ 2 +
      p i * (1 - p i) * (s + (1 - s) * z.herfindahl)) := by
  rw [partition_mean, expected_cluster_herfindahl links, Finset.sum_add_distrib,
    ← Finset.sum_mul, FinDist.sum_mul_one_sub_eq_one_sub_herfindahl]
  unfold raw
  ring

private lemma expect_normalize {A : Type*} [Fintype A] (d : FinDist A) (f : A → ℝ) (a b : ℝ) :
      d.expect (fun i ↦ (f i - a) / b) = (d.expect f - a) / b := by
    simp_rw [div_eq_inv_mul]
    exact (d.expect_smul b⁻¹ (fun i ↦ f i - a)).trans
      (by rw [smul_eq_mul, show d.expect (fun i ↦ f i - a) = d.expect f - a from
        (d.expect_sub f (fun _ ↦ a)).trans (by rw [FinDist.expect_const])])

/-- Normalizing the statistic commutes with both stages of the random draw. -/
theorem draw_index (law : FinDist W) (cluster : W → P → C)
    (x : FinDist R) (z : FinDist P) (p : FinDist R) :
    draw law cluster p (ofLocations x z) =
      (draw law cluster p (fun v ↦ raw x (z.map v)) - (1 - x.herfindahl) * z.herfindahl) /
        ((1 - x.herfindahl) * (1 - z.herfindahl)) := by
  unfold draw ofLocations index
  simp_rw [expect_normalize]

end MathEconLibExamples.EllisonGlaeser
