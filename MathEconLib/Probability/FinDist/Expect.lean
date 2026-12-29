/-
Copyright (c) 2026 Daniel Lyng, Bo Cowgill, Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng, Bo Cowgill, Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
public import MathEconLib.ForMathlib.WeightedSum
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.Monovary

/-!
# Expectations for finite distributions

Expectation under a finite distribution is the probability-weighted sum of a function taking values
in a real module. It is linear, and taking a binary mixture of distributions takes the same convex
combination of expectations. A finite mixture similarly averages the component expectations.
Expectation is monotone when the order respects addition and
nonnegative scalar multiplication.

Distributions supported on maximizers achieve maximal expectation. Conversely, if a distribution's
expectation bounds the function everywhere, every outcome with positive probability attains that
expectation. For real-valued functions, being supported on maximizers is equivalent to maximizing
expectation; this is the unit-mass case of `Fintype.forall_pos_le_iff_forall_sum_mul_le`.

## Main definitions

* `FinDist.expect`: Expectation as a finite sum.

## Main statements

* `FinDist.expect_add`: Additivity of expectation.
* `FinDist.expect_sub`: Expectation commutes with subtraction.
* `FinDist.expect_mixture`: Expectation of a binary mixture.
* `FinDist.expect_finMixture`: Expectation of a finite mixture.
* `FinDist.expect_uniform`: Uniform real-valued expectations are Mathlib finite averages.
* `FinDist.abs_expect_sub_le_of_forall`: Uniform error bounds pass to real expectations.
* `FinDist.mul_expect_le_expect_mul_of_monovaryOn`: Weighted Chebyshev association inequality.
* `FinDist.expect_le_expect_of_support_max`: Distributions supported on maximizers maximize
  expectation.
* `FinDist.eq_expect_of_pmf_pos_of_forall_le_expect`: Outcomes with positive probability attain a
  maximal expectation.
* `FinDist.forall_pmf_pos_le_iff_forall_expect_le`: A distribution maximizes the expectation of a
  real function exactly when it is supported on maximizers.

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

/-- The expectation under a finite mixture is the expectation of the component
expectations under the mixing distribution. Both the index type and the outcome type
are finite; a finite family of measures on a general measurable space is a different API. -/
lemma expect_finMixture {β : Type*} [Fintype β] (weights : FinDist β)
    (beliefs : β → FinDist α) (f : α → V) :
    (FinDist.finMixture weights beliefs).expect f =
      weights.expect (fun b ↦ (beliefs b).expect f) := by
  simp only [expect, finMixture_pmf, Finset.sum_smul, mul_smul, Finset.smul_sum]
  exact Finset.sum_comm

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

/-- Expectation is monotone in the integrand on the support. -/
lemma expect_mono_of_support (d : FinDist α) (f g : α → V)
    (h : ∀ a ∈ d.support, f a ≤ g a) :
    d.expect f ≤ d.expect g := by
  simp only [expect_eq_sum_support]
  exact Finset.sum_le_sum fun a ha ↦ smul_le_smul_of_nonneg_left (h a ha) (d.nonneg a)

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

section Group

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Expectation commutes with subtraction. -/
lemma expect_sub (d : FinDist α) (f g : α → V) :
    d.expect (fun a ↦ f a - g a) = d.expect f - d.expect g := by
  simp only [expect, smul_sub, Finset.sum_sub_distrib]

end Group

/-- A pointwise error bound for two real-valued payoff functions also bounds the
error in their expectations under the same finite law. In particular, a transition
row is nonexpansive in the finite-state sup norm. -/
lemma abs_expect_sub_le_of_forall (d : FinDist α) (f g : α → ℝ) {C : ℝ}
    (h : ∀ a, |f a - g a| ≤ C) :
    |d.expect f - d.expect g| ≤ C := by
  rw [← expect_sub, abs_le]
  constructor
  · simpa only [expect_const] using
      (d.expect_mono (fun _ ↦ -C) (fun a ↦ f a - g a) fun a ↦ (abs_le.mp (h a)).1)
  · simpa only [expect_const] using
      (d.expect_mono (fun a ↦ f a - g a) (fun _ ↦ C) fun a ↦ (abs_le.mp (h a)).2)

/-- A real-valued expectation under the uniform law is Mathlib's finite average. -/
lemma expect_uniform [Nonempty α] (f : α → ℝ) :
    (FinDist.uniform (α := α)).expect f = 𝔼 a, f a := by
  rw [expect, Fintype.expect_eq_sum_div_card]
  simp only [uniform_pmf, smul_eq_mul, div_eq_inv_mul, Finset.mul_sum]

/-- If the expectation of `f` bounds `f` everywhere, every outcome with positive probability
attains that expectation. -/
lemma eq_expect_of_pmf_pos_of_forall_le_expect {V : Type*} [AddCommGroup V] [Module ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V]
    {d : FinDist α} {f : α → V} (h : ∀ b, f b ≤ d.expect f) {a : α} (ha : 0 < d.pmf a) :
    f a = d.expect f := by
  have hnonneg : ∀ b ∈ Finset.univ, 0 ≤ d.pmf b • (d.expect f - f b) :=
    fun b _ ↦ smul_nonneg (d.nonneg b) (sub_nonneg.mpr (h b))
  have hsum : ∑ b, d.pmf b • (d.expect f - f b) = 0 := by
    change d.expect (fun b ↦ d.expect f - f b) = 0
    rw [expect_sub, expect_const, sub_self]
  have hterm : d.pmf a • (d.expect f - f a) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum a (Finset.mem_univ a)
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hterm).resolve_left ha.ne')).symm

/-- A distribution maximizes the expectation of a real function exactly when it is supported on
maximizers. This is the unit-mass case of `Fintype.forall_pos_le_iff_forall_sum_mul_le`. -/
lemma forall_pmf_pos_le_iff_forall_expect_le {d : FinDist α} {f : α → ℝ} :
    (∀ a, 0 < d.pmf a → ∀ b, f b ≤ f a) ↔ ∀ d' : FinDist α, d'.expect f ≤ d.expect f := by
  rw [Fintype.forall_pos_le_iff_forall_sum_mul_le d.nonneg]
  simp only [expect_eq_sum, smul_eq_mul]
  exact ⟨fun h d' ↦ h d'.pmf d'.nonneg (by rw [d'.sum_one, d.sum_one]),
    fun h v hv hsum ↦ h ⟨v, hv, by rw [hsum, d.sum_one]⟩⟩

/-- Weighted Chebyshev association inequality: if `f` monovaries with `g` on the support of `d`,
then `f` and `g` have nonnegative covariance under `d`. No order on the outcome type is needed, and
the functions may take negative values. -/
theorem mul_expect_le_expect_mul_of_monovaryOn (d : FinDist α) {f g : α → ℝ}
    (hfg : MonovaryOn f g d.support) :
    d.expect f * d.expect g ≤ d.expect (fun a ↦ f a * g a) := by
  have h : ∀ a ∈ d.support, ∀ b ∈ d.support, 0 ≤ (f a - f b) * (g a - g b) :=
    fun a ha b hb ↦ hfg.sub_mul_sub_nonneg (Finset.mem_coe.2 hb) (Finset.mem_coe.2 ha)
  have hadd (u v : α → ℝ) :
      d.expect (fun a ↦ u a + v a) = d.expect u + d.expect v :=
    d.expect_add u v
  have hscale (c : ℝ) (u : α → ℝ) :
      d.expect (fun a ↦ c * u a) = c * d.expect u := by
    change d.expect (c • u) = c • d.expect u
    exact d.expect_smul c u
  have hinner : ∀ a ∈ d.support,
      d.expect g * f a + d.expect f * g a ≤ f a * g a + d.expect (fun b ↦ f b * g b) := by
    intro a ha
    calc
      _ = f a * d.expect g + g a * d.expect f := by ring
      _ = d.expect (fun b ↦ f a * g b + g a * f b) := by
        rw [hadd, hscale, hscale]
      _ ≤ d.expect (fun b ↦ f a * g a + f b * g b) :=
        d.expect_mono_of_support _ _ (fun b hb ↦ by nlinarith only [h a ha b hb])
      _ = _ := by rw [d.expect_const_add]
  have hout := d.expect_mono_of_support _ _ hinner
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
    d.expect f * d.expect g ≤ d.expect (fun a ↦ f a * g a) :=
  d.mul_expect_le_expect_mul_of_monovaryOn ((hf.monovary hg).monovaryOn _)

/-- Strict expected loss for a random commitment is equivalent to a shortfall
at one supported plan-state pair. In particular, a lottery is lossless exactly
when every plan it actually uses attains the benchmark in every possible state. -/
theorem expect_plan_lt_iff_exists_shortfall {P : Type*} [Fintype P]
    (d : FinDist α) (plans : FinDist P) (pay : P → α → ℝ) (benchmark : α → ℝ)
    (cap : ∀ p ∈ plans.support, ∀ a ∈ d.support, pay p a ≤ benchmark a) :
    plans.expect (fun p => d.expect (pay p)) < d.expect benchmark ↔
      ∃ p ∈ plans.support, ∃ a ∈ d.support, pay p a < benchmark a := by
  constructor
  · intro h
    by_contra! hn
    refine h.not_ge ?_
    rw [← plans.expect_const (d.expect benchmark)]
    exact plans.expect_mono_of_support _ _ fun p hp =>
      d.expect_mono_of_support _ _ (hn p hp)
  · rintro ⟨p, hp, a, ha, hlt⟩
    have gap : d.expect (pay p) < d.expect benchmark := by
      rw [expect_eq_sum_support, expect_eq_sum_support]
      simp only [smul_eq_mul]
      exact Finset.sum_lt_sum
        (fun b hb => mul_le_mul_of_nonneg_left (cap p hp b hb) (d.nonneg b))
        ⟨a, ha, mul_lt_mul_of_pos_left hlt (Finset.mem_filter.mp ha).2⟩
    refine lt_of_lt_of_eq ?_ (plans.expect_const (d.expect benchmark))
    rw [expect_eq_sum_support, expect_eq_sum_support plans]
    simp only [smul_eq_mul]
    exact Finset.sum_lt_sum (fun q hq => mul_le_mul_of_nonneg_left
      (d.expect_mono_of_support _ _ (cap q hq)) (plans.nonneg q))
      ⟨p, hp, mul_lt_mul_of_pos_left gap (Finset.mem_filter.mp hp).2⟩

/-- A lottery over plans cannot attain the expected statewise benchmark if
each supported plan falls short at some state of positive probability. The
witness state may depend on the plan. Neither payoff dominance nor a strict
witness is required outside the respective supports. The state law is fixed
before the lottery is evaluated.

For example, the plans may commit to one inspection mode before seeing a
fallback, whereas the benchmark can adapt to it (PR #1881). -/
theorem expect_lt_of_support_shortfall {P : Type*} [Fintype P]
    (d : FinDist α) (plans : FinDist P) (pay : P → α → ℝ) (benchmark : α → ℝ)
    (cap : ∀ p ∈ plans.support, ∀ a ∈ d.support, pay p a ≤ benchmark a)
    (miss : ∀ p ∈ plans.support, ∃ a ∈ d.support, pay p a < benchmark a) :
    plans.expect (fun p => d.expect (pay p)) < d.expect benchmark := by
  obtain ⟨p, hp⟩ := plans.exists_pmf_pos
  have hmem : p ∈ plans.support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  exact (expect_plan_lt_iff_exists_shortfall d plans pay benchmark cap).mpr
    ⟨p, hmem, miss p hmem⟩

end FinDist

end MathEconLib.Probability
