/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Authors: Daniel Lyng, Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic

/-!
# Expectations for finite distributions

Expectation under a finite distribution is the probability-weighted sum of a function taking values
in a real module. It is linear, and taking a binary mixture of distributions takes the same convex
combination of expectations. Expectation is monotone when the order respects addition and
nonnegative scalar multiplication.

Distributions supported on maximizers achieve maximal expectation. Conversely, if a distribution's
expectation bounds the function everywhere, every outcome with positive probability attains that
expectation.

## Main definitions

* `FinDist.expect`: Expectation as a finite sum.

## Main statements

* `FinDist.expect_add`: Additivity of expectation.
* `FinDist.expect_mixture`: Expectation of a binary mixture.
* `FinDist.mul_expect_le_expect_mul_of_pairwise`: Weighted Chebyshev association inequality.
* `FinDist.expect_le_expect_of_support_max`: Distributions supported on maximizers maximize
  expectation.
* `FinDist.eq_expect_of_pmf_pos_of_forall_le_expect`: Outcomes with positive probability attain a
  maximal expectation.

## Tags

probability, finite distributions, expectation
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability

namespace FinDist

variable {α : Type*} [Fintype α]

section Module

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- Expected value for a finite distribution. -/
noncomputable def expect (d : FinDist α) (f : α → V) : V :=
  ∑ a, d.pmf a • f a

/-- Expectation is its probability-weighted sum. -/
lemma expect_eq_sum (d : FinDist α) (f : α → V) :
    d.expect f = ∑ a, d.pmf a • f a := rfl

/-- Expectation is the probability-weighted sum over the support. -/
lemma expect_eq_sum_support (d : FinDist α) (f : α → V) :
    d.expect f = ∑ a ∈ d.support, d.pmf a • f a := by
  rw [expect_eq_sum]
  refine (Finset.sum_filter_of_ne fun a _ h ↦ ?_).symm
  exact lt_of_le_of_ne (d.nonneg a) fun hz ↦ h (by rw [← hz, zero_smul])

/-- The expectation of a constant is that constant. -/
lemma expect_const (d : FinDist α) (c : V) : d.expect (fun _ ↦ c) = c := by
  rw [expect, ← Finset.sum_smul, d.sum_one, one_smul]

/-- Expectation is additive. -/
lemma expect_add (d : FinDist α) (f g : α → V) :
    d.expect (f + g) = d.expect f + d.expect g := by
  simp only [expect, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Adding a constant to every outcome adds that constant to the expectation. -/
lemma expect_const_add (d : FinDist α) (c : V) (f : α → V) :
    d.expect (fun a ↦ c + f a) = c + d.expect f :=
  (d.expect_add (fun _ ↦ c) f).trans (by rw [expect_const])

/-- Expectation is homogeneous in scalar multiplication. -/
lemma expect_smul (d : FinDist α) (c : ℝ) (f : α → V) :
    d.expect (c • f) = c • d.expect f := by
  simp only [expect, Pi.smul_apply, smul_comm (d.pmf _) c, Finset.smul_sum]

section Pure

variable [DecidableEq α]

/-- Expectation under a point mass is evaluation at its outcome. -/
lemma expect_pure (a : α) (f : α → V) : (FinDist.pure a).expect f = f a := by
  simp only [expect, pure_pmf]
  simp

end Pure

/-- A distribution assigning probability one to `a` has expectation `f a`. -/
lemma expect_of_pmf_eq_one {d : FinDist α} {a : α} (h : d.pmf a = 1) (f : α → V) :
    d.expect f = f a := by
  classical
  rw [eq_pure_of_pmf_eq_one h, expect_pure]

/-- Expectation of a binary mixture is the convex combination of the two expectations. -/
lemma expect_mixture (t : unitInterval) (d₁ d₂ : FinDist α) (f : α → V) :
    (FinDist.mixture t d₁ d₂).expect f =
      (t : ℝ) • d₁.expect f + (1 - (t : ℝ)) • d₂.expect f := by
  simp only [expect, mixture_pmf, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

section Ordered

variable [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V]

/-- The expectation of a nonnegative function is nonnegative. -/
lemma expect_nonneg (d : FinDist α) (f : α → V) (h : ∀ a, 0 ≤ f a) :
    0 ≤ d.expect f :=
  Finset.sum_nonneg fun a _ ↦ smul_nonneg (d.nonneg a) (h a)

/-- Expectation is monotone in the integrand. -/
lemma expect_mono (d : FinDist α) (f g : α → V) (h : ∀ a, f a ≤ g a) :
    d.expect f ≤ d.expect g :=
  Finset.sum_le_sum fun a _ ↦ smul_le_smul_of_nonneg_left (h a) (d.nonneg a)

/-- A distribution supported on maximizers of `f` has at least as large an expectation as every
other distribution. -/
lemma expect_le_expect_of_support_max {d : FinDist α} {f : α → V}
    (h : ∀ a, 0 < d.pmf a → ∀ b, f b ≤ f a) (d' : FinDist α) :
    d'.expect f ≤ d.expect f := by
  obtain ⟨a₀, ha₀⟩ := d.exists_pmf_pos
  have hmax : ∀ b, f b ≤ f a₀ := h a₀ ha₀
  have hexpect_le : d'.expect f ≤ f a₀ :=
    le_of_le_of_eq (expect_mono d' f (fun _ ↦ f a₀) hmax) (expect_const d' (f a₀))
  have hexpect_eq : d.expect f = f a₀ := by
    calc
      d.expect f = d.expect (fun _ ↦ f a₀) := by
        apply Finset.sum_congr rfl
        intro a _
        rcases eq_or_lt_of_le (d.nonneg a) with hz | hp
        · simp only [← hz, zero_smul]
        · rw [le_antisymm (hmax a) (h a hp a₀)]
      _ = f a₀ := expect_const d _
  exact hexpect_eq ▸ hexpect_le

end Ordered

end Module

/-- If the expectation of `f` bounds `f` everywhere, every outcome with positive probability
attains that expectation. -/
lemma eq_expect_of_pmf_pos_of_forall_le_expect {V : Type*} [AddCommGroup V] [Module ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V]
    {d : FinDist α} {f : α → V} (h : ∀ b, f b ≤ d.expect f) {a : α} (ha : 0 < d.pmf a) :
    f a = d.expect f := by
  have hnonneg : ∀ b ∈ Finset.univ, 0 ≤ d.pmf b • (d.expect f - f b) :=
    fun b _ ↦ smul_nonneg (d.nonneg b) (sub_nonneg.mpr (h b))
  have hsum : ∑ b, d.pmf b • (d.expect f - f b) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, d.sum_one, one_smul]
    exact sub_self _
  have hterm : d.pmf a • (d.expect f - f a) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum a (Finset.mem_univ a)
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hterm).resolve_left ha.ne')).symm

/-- Weighted Chebyshev association inequality. No order on the outcome type is needed:
it suffices that the pairwise differences of the two functions have nonnegative product.
The distribution need not have full support, and the functions may take negative values. -/
theorem mul_expect_le_expect_mul_of_pairwise (d : FinDist α) (f g : α → ℝ)
    (h : ∀ a b, 0 ≤ (f a - f b) * (g a - g b)) :
    d.expect f * d.expect g ≤ d.expect (fun a ↦ f a * g a) := by
  have hadd (u v : α → ℝ) :
      d.expect (fun a ↦ u a + v a) = d.expect u + d.expect v :=
    d.expect_add u v
  have hscale (c : ℝ) (u : α → ℝ) :
      d.expect (fun a ↦ c * u a) = c * d.expect u := by
    change d.expect (c • u) = c • d.expect u
    exact d.expect_smul c u
  have hinner (a : α) :
      d.expect g * f a + d.expect f * g a ≤ f a * g a + d.expect (fun b ↦ f b * g b) := by
    calc
      _ = f a * d.expect g + g a * d.expect f := by ring
      _ = d.expect (fun b ↦ f a * g b + g a * f b) := by
        rw [hadd, hscale, hscale]
      _ ≤ d.expect (fun b ↦ f a * g a + f b * g b) :=
        d.expect_mono _ _ (fun b ↦ by nlinarith only [h a b])
      _ = _ := by rw [d.expect_const_add]
  have hout := d.expect_mono _ _ hinner
  have hleft :
      d.expect (fun a ↦ d.expect g * f a + d.expect f * g a) =
        d.expect g * d.expect f + d.expect f * d.expect g := by
    rw [hadd, hscale, hscale]
  have hright :
      d.expect (fun a ↦ f a * g a + d.expect (fun b ↦ f b * g b)) =
        d.expect (fun a ↦ f a * g a) + d.expect (fun b ↦ f b * g b) := by
    rw [hadd, expect_const]
  rw [hleft, hright] at hout
  nlinarith only [hout]

/-- In particular, two increasing real functions of the same linearly ordered finite outcome
have nonnegative covariance. -/
theorem mul_expect_le_expect_mul_of_monotone [LinearOrder α] (d : FinDist α)
    {f g : α → ℝ} (hf : Monotone f) (hg : Monotone g) :
    d.expect f * d.expect g ≤ d.expect (fun a ↦ f a * g a) := by
  apply d.mul_expect_le_expect_mul_of_pairwise f g
  intro a b
  rcases le_total a b with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hab)) (sub_nonpos.mpr (hg hab))
  · exact mul_nonneg (sub_nonneg.mpr (hf hba)) (sub_nonneg.mpr (hg hba))

end FinDist

end MathEconLib.Probability
