/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalExpect

/-!
# Covariance induced by finite selection

Suppose two payoffs equal fixed baselines outside a selection event of mass (m).
Their selected covariance differs from their original covariance by the product
of their selected gains, weighted by the omitted mass. The division-free identity
also works at a null event using the existing totalized conditional:
that fallback is not interpreted as a conditional law.

Inspired by James Kurz's finite negative-association proof for independent
Bernoulli coins conditioned on not all failing, in
[RandomVizing/NegAssoc.lean](https://github.com/jameskurz-filecoin/math/blob/fc759ec0842a1a0f662bd129831cf490ebdaf121/lean/random-vizing/RandomVizing/NegAssoc.lean)
(MIT). The proof here is independent, uses the existing FinDist API, and
retains the exact covariance correction instead of just its sign. Classical
probability algebra, no mathematical priority claim.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability
namespace FinDist

variable {α : Type*} [Fintype α]

private theorem expect_mul_shift_left (d : FinDist α) (c : ℝ) (f : α → ℝ) :
    d.expect (fun x ↦ c * f x) = c * d.expect f := by
  change d.expect (c • f) = c • d.expect f
  exact d.expect_smul c f

private theorem covariance_shift (d : FinDist α) (f g : α → ℝ) (a b : ℝ) :
    d.expect (fun x ↦ (f x - a) * (g x - b)) -
        d.expect (fun x ↦ f x - a) * d.expect (fun x ↦ g x - b) =
      d.expect (fun x ↦ f x * g x) - d.expect f * d.expect g := by
  have hprod : (fun x ↦ (f x - a) * (g x - b)) =
      fun x ↦ f x * g x - a * g x - b * f x + a * b := by
    funext x
    ring
  have hsum : d.expect (fun x ↦ f x * g x - a * g x - b * f x + a * b) =
      d.expect (fun x ↦ f x * g x - a * g x - b * f x) + a * b := by
    change d.expect ((fun x ↦ f x * g x - a * g x - b * f x) + (fun _ ↦ a * b)) = _
    rw [expect_add, expect_const]
  rw [hprod, hsum]
  simp only [expect_sub, expect_const, expect_mul_shift_left]
  ring

/-- Selection does not alter an expectation weighted by its event probability
when the integrand is zero outside the event. This includes null events. -/
theorem probEvent_mul_expect_conditionalOnOrSelf_of_zero_off (d : FinDist α)
    (e : Set α) [DecidablePred (· ∈ e)] (f : α → ℝ) (hf : ∀ x ∉ e, f x = 0) :
    d.probEvent e * (d.conditionalOnOrSelf e).expect f = d.expect f := by
  have h := d.probEvent_smul_expect_conditionalOnOrSelf e f
  simp only [smul_eq_mul] at h
  rw [h]
  congr 1
  funext x
  by_cases hx : x ∈ e
  · simp [hx]
  · simp [hx, hf x hx]

private theorem covariance_defect_zero_off (d : FinDist α)
    (e : Set α) [DecidablePred (· ∈ e)] (f g : α → ℝ)
    (hf : ∀ x ∉ e, f x = 0) (hg : ∀ x ∉ e, g x = 0) :
    let m := d.probEvent e
    let c := d.conditionalOnOrSelf e
    m * (c.expect (fun x ↦ f x * g x) - c.expect f * c.expect g) =
      d.expect (fun x ↦ f x * g x) - d.expect f * d.expect g -
        m * (1 - m) * c.expect f * c.expect g := by
  dsimp only
  have hF := d.probEvent_mul_expect_conditionalOnOrSelf_of_zero_off e f hf
  have hG := d.probEvent_mul_expect_conditionalOnOrSelf_of_zero_off e g hg
  have hFG := d.probEvent_mul_expect_conditionalOnOrSelf_of_zero_off e
    (fun x ↦ f x * g x) (fun x hx ↦ by rw [hf x hx, zero_mul])
  rw [← hF, ← hG, ← hFG]
  ring

/-- **Exact selection covariance defect.** If both payoffs are constant outside
the selected event, the original covariance equals mass times selected covariance
plus the product of the selected gains weighted by the between-event mass.

This is division-free: it is valid at event masses zero and one. At zero mass
`conditionalOnOrSelf` is only the library fallback, multiplied by zero. -/
theorem probEvent_mul_covariance_conditionalOnOrSelf_of_baseline (d : FinDist α)
    (e : Set α) [DecidablePred (· ∈ e)] (f g : α → ℝ) (a b : ℝ)
    (hf : ∀ x ∉ e, f x = a) (hg : ∀ x ∉ e, g x = b) :
    let m := d.probEvent e
    let c := d.conditionalOnOrSelf e
    m * (c.expect (fun x ↦ f x * g x) - c.expect f * c.expect g) =
      d.expect (fun x ↦ f x * g x) - d.expect f * d.expect g -
        m * (1 - m) * c.expect (fun x ↦ f x - a) * c.expect (fun x ↦ g x - b) := by
  have h := covariance_defect_zero_off d e
    (fun x ↦ f x - a) (fun x ↦ g x - b)
    (fun x hx ↦ by rw [hf x hx, sub_self])
    (fun x hx ↦ by rw [hg x hx, sub_self])
  dsimp only at h ⊢
  rw [covariance_shift (d.conditionalOnOrSelf e) f g a b, covariance_shift d f g a b] at h
  exact h

/-- If the original payoffs are uncorrelated, a positive-mass selection event
induces exactly minus omitted mass times the two selected gains. Independence
is sufficient but not necessary for the original factorization hypothesis. -/
theorem covariance_conditionalOn_eq_of_baseline (d : FinDist α)
    (e : Set α) [DecidablePred (· ∈ e)] (hpos : 0 < d.probEvent e)
    (f g : α → ℝ) (a b : ℝ) (hf : ∀ x ∉ e, f x = a) (hg : ∀ x ∉ e, g x = b)
    (hzero : d.expect (fun x ↦ f x * g x) = d.expect f * d.expect g) :
    let c := d.conditionalOn e hpos
    c.expect (fun x ↦ f x * g x) - c.expect f * c.expect g =
      -((1 - d.probEvent e) * c.expect (fun x ↦ f x - a) * c.expect (fun x ↦ g x - b)) := by
  dsimp only
  rw [conditionalOn_eq_conditionalOnOrSelf]
  have h := d.probEvent_mul_covariance_conditionalOnOrSelf_of_baseline e f g a b hf hg
  dsimp only at h
  rw [hzero, sub_self, zero_sub] at h
  apply mul_left_cancel₀ hpos.ne'
  rw [h]
  ring

/-- Negative selection association when the two baseline-relative payoffs
are nonnegative. No order structure is needed on the outcome space. -/
theorem covariance_conditionalOn_nonpos_of_baseline (d : FinDist α)
    (e : Set α) [DecidablePred (· ∈ e)] (hpos : 0 < d.probEvent e)
    (f g : α → ℝ) (a b : ℝ) (hf : ∀ x ∉ e, f x = a) (hg : ∀ x ∉ e, g x = b)
    (hfa : ∀ x, a ≤ f x) (hgb : ∀ x, b ≤ g x)
    (hzero : d.expect (fun x ↦ f x * g x) = d.expect f * d.expect g) :
    let c := d.conditionalOn e hpos
    c.expect (fun x ↦ f x * g x) - c.expect f * c.expect g ≤ 0 := by
  dsimp only
  rw [covariance_conditionalOn_eq_of_baseline d e hpos f g a b hf hg hzero]
  exact neg_nonpos.mpr (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr (d.probEvent_le_one e))
      ((d.conditionalOn e hpos).expect_nonneg _ (fun x ↦ sub_nonneg.mpr (hfa x))))
    ((d.conditionalOn e hpos).expect_nonneg _ (fun x ↦ sub_nonneg.mpr (hgb x))))

/-- The exact zero condition includes no selection loss (mass one) or either
vanishing selected gain; no positivity of gains is required for this equivalence. -/
theorem covariance_conditionalOn_eq_zero_iff_of_baseline (d : FinDist α)
    (e : Set α) [DecidablePred (· ∈ e)] (hpos : 0 < d.probEvent e)
    (f g : α → ℝ) (a b : ℝ) (hf : ∀ x ∉ e, f x = a) (hg : ∀ x ∉ e, g x = b)
    (hzero : d.expect (fun x ↦ f x * g x) = d.expect f * d.expect g) :
    let c := d.conditionalOn e hpos
    (c.expect (fun x ↦ f x * g x) - c.expect f * c.expect g = 0) ↔
      d.probEvent e = 1 ∨ c.expect (fun x ↦ f x - a) = 0 ∨
        c.expect (fun x ↦ g x - b) = 0 := by
  dsimp only
  rw [covariance_conditionalOn_eq_of_baseline d e hpos f g a b hf hg hzero]
  simp only [neg_eq_zero, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]
  tauto

/-- Strictly positive selected gains and positive omitted mass give strictly
negative covariance in the uncorrelated baseline model. -/
theorem covariance_conditionalOn_lt_zero_of_baseline (d : FinDist α)
    (e : Set α) [DecidablePred (· ∈ e)] (hpos : 0 < d.probEvent e)
    (f g : α → ℝ) (a b : ℝ) (hf : ∀ x ∉ e, f x = a) (hg : ∀ x ∉ e, g x = b)
    (hzero : d.expect (fun x ↦ f x * g x) = d.expect f * d.expect g)
    (hm : d.probEvent e < 1)
    (hF : 0 < (d.conditionalOn e hpos).expect (fun x ↦ f x - a))
    (hG : 0 < (d.conditionalOn e hpos).expect (fun x ↦ g x - b)) :
    let c := d.conditionalOn e hpos
    c.expect (fun x ↦ f x * g x) - c.expect f * c.expect g < 0 := by
  dsimp only
  rw [covariance_conditionalOn_eq_of_baseline d e hpos f g a b hf hg hzero]
  exact neg_neg_of_pos (mul_pos (mul_pos (sub_pos.mpr hm) hF) hG)

/-- Full-mass selection leaves covariance unchanged under the baseline model,
without any uncorrelated-payoff premise. -/
theorem covariance_eq_of_full_baseline (d : FinDist α)
    (e : Set α) [DecidablePred (· ∈ e)] (hfull : d.probEvent e = 1)
    (f g : α → ℝ) (a b : ℝ) (hf : ∀ x ∉ e, f x = a) (hg : ∀ x ∉ e, g x = b) :
    let c := d.conditionalOnOrSelf e
    c.expect (fun x ↦ f x * g x) - c.expect f * c.expect g =
      d.expect (fun x ↦ f x * g x) - d.expect f * d.expect g := by
  have h := d.probEvent_mul_covariance_conditionalOnOrSelf_of_baseline e f g a b hf hg
  dsimp only at h ⊢
  simpa [hfull] using h

/-- A null selected event forces the payoffs to be constant almost surely,
and in particular the original covariance is zero. -/
theorem covariance_eq_zero_of_null_baseline (d : FinDist α)
    (e : Set α) [DecidablePred (· ∈ e)] (hnull : d.probEvent e = 0)
    (f g : α → ℝ) (a b : ℝ) (hf : ∀ x ∉ e, f x = a) (hg : ∀ x ∉ e, g x = b) :
    d.expect (fun x ↦ f x * g x) - d.expect f * d.expect g = 0 := by
  have h := d.probEvent_mul_covariance_conditionalOnOrSelf_of_baseline e f g a b hf hg
  dsimp only at h
  simpa [hnull] using h.symm

section Product

variable {β : Type*} [Fintype β]

/-- Actual factorized finite joint masses give factorized expectations of
products of the two coordinate payoffs. No separate independence API is needed. -/
theorem expect_pair_mul_of_factorized (d : FinDist (α × β))
    (p : FinDist α) (q : FinDist β)
    (h : ∀ x : α × β, d x = p x.1 * q x.2) (f : α → ℝ) (g : β → ℝ) :
    d.expect (fun x ↦ f x.1 * g x.2) = p.expect f * q.expect g := by
  simp only [expect_eq_sum, smul_eq_mul, pmf_eq_coe, Fintype.sum_prod_type, h]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Coordinate payoffs under a factorized joint law are uncorrelated. -/
theorem expect_pair_mul_eq_mul_expect_of_factorized (d : FinDist (α × β))
    (p : FinDist α) (q : FinDist β)
    (h : ∀ x : α × β, d x = p x.1 * q x.2) (f : α → ℝ) (g : β → ℝ) :
    d.expect (fun x ↦ f x.1 * g x.2) =
      d.expect (fun x ↦ f x.1) * d.expect (fun x ↦ g x.2) := by
  have hF := d.expect_pair_mul_of_factorized p q h f (fun _ ↦ 1)
  have hG := d.expect_pair_mul_of_factorized p q h (fun _ ↦ 1) g
  simp only [mul_one, one_mul, expect_const] at hF hG
  rw [d.expect_pair_mul_of_factorized p q h f g, hF, hG]

end Product

end FinDist
end MathEconLib.Probability
