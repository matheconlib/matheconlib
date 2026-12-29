/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.FacilitySplit
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The value of reducing joint outages

Two sites serve residual demand after other supplies. A true indicator means
the site fails. The marginal failure rates are held fixed across designs.
A reduction in joint failure shifts probability out of both extremes and
into the two single-outage outcomes. Only overlapping service makes this
change valuable. A finite outer state can encode weather or demand.

We use the net valuation of MathEconLib #1558 in each outcome and take its
expectation. See #1650 and the binary backup example in #970.
-/

@[expose] public noncomputable section

namespace MathEconLib.Optimization.SharedOutage

open Probability FacilitySplit

/-- Service lost to double counting if both stand-alone outputs are credited. -/
def overlap (d x y : ℝ) : ℝ := min d x + min d y - min d (x + y)

/-- Joint loss exposure has a nonnegative service price. -/
theorem overlap_nonneg {d x y : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ overlap d x y := by
  unfold overlap
  simp only [min_def]
  split_ifs <;> linarith

/-- Dependence matters precisely when both sites contribute and total
capacity exceeds positive residual demand. -/
theorem overlap_pos_iff {d x y : ℝ} :
    0 < overlap d x y ↔ 0 < d ∧ 0 < x ∧ 0 < y ∧ d < x + y := by
  unfold overlap
  simp only [min_def]
  split_ifs <;> constructor
  all_goals
    first
    | intro h; rcases h with ⟨_, _, _, _⟩; linarith
    | intro h; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

variable (μ ν : FinDist (Bool × Bool))

/-- Failure probability of the first site. -/
def firstRate : ℝ := μ.pmf (true, false) + μ.pmf (true, true)

/-- Failure probability of the second site. -/
def secondRate : ℝ := μ.pmf (false, true) + μ.pmf (true, true)

/-- Probability that neither site is available. -/
def joint : ℝ := μ.pmf (true, true)

/-- Covariance of the two outage indicators, without division by standard deviations. -/
def covariance : ℝ := joint μ - firstRate μ * secondRate μ

/-- Expected present value with demand saturation applied separately in each outcome. -/
def value (d x y price periods op build : ℝ) : ℝ :=
  μ.expect fun b ↦ net d price periods
    ((if b.1 then 0 else x) + (if b.2 then 0 else y)) op build

/-- Expand the four outcomes into marginal availability values and a correction
for double counting whenever both sites operate. -/
theorem value_eq {d : ℝ} (hd : 0 ≤ d) (x y price periods op build : ℝ) :
    value μ d x y price periods op build =
      periods * (price * ((1 - firstRate μ) * min d x + (1 - secondRate μ) * min d y -
        (1 - firstRate μ - secondRate μ + joint μ) * overlap d x y) - op) - build := by
  have hs := μ.sum_one
  rw [Fintype.sum_prod_type] at hs
  simp only [Fintype.sum_bool] at hs
  have hf : μ.pmf (false, false) =
      1 - μ.pmf (true, true) - μ.pmf (true, false) - μ.pmf (false, true) := by linarith
  unfold value
  rw [FinDist.expect_eq_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, smul_eq_mul, net, Bool.false_eq_true, ite_false,
    ite_true, add_zero, zero_add, min_eq_right hd, firstRate, secondRate, joint, overlap, hf]
  ring

/-- At fixed marginal rates the whole dependence penalty is covariance times
overlapping service, converted into discounted revenue. -/
theorem value_change (h₁ : firstRate μ = firstRate ν) (h₂ : secondRate μ = secondRate ν)
    {d : ℝ} (hd : 0 ≤ d) (x y price periods op₀ op₁ build₀ build₁ : ℝ) :
    value ν d x y price periods op₁ build₁ - value μ d x y price periods op₀ build₀ =
      periods * (price * ((covariance μ - covariance ν) * overlap d x y) - (op₁ - op₀)) -
        (build₁ - build₀) := by
  rw [value_eq ν hd, value_eq μ hd]
  unfold covariance
  rw [h₁, h₂]
  ring

/-- Pricing as if the outages were independent overstates value by this signed
amount. Negative covariance reverses the error. -/
theorem independence_error (h₁ : firstRate μ = firstRate ν) (h₂ : secondRate μ = secondRate ν)
    (hi : joint ν = firstRate ν * secondRate ν) {d : ℝ} (hd : 0 ≤ d)
    (x y price periods op build : ℝ) :
    value ν d x y price periods op build - value μ d x y price periods op build =
      periods * price * covariance μ * overlap d x y := by
  rw [value_change μ ν h₁ h₂ hd, show covariance ν = 0 by exact sub_eq_zero.mpr hi]
  ring

/-- Strictly lowering joint downtime has positive value at unchanged cost exactly
when the sites overlap in service, given positive price and period weight. -/
theorem improvement_iff (h₁ : firstRate μ = firstRate ν) (h₂ : secondRate μ = secondRate ν)
    (hj : joint ν < joint μ) {d x y price periods : ℝ} (hd : 0 ≤ d)
    (hp : 0 < price) (ht : 0 < periods) (op build : ℝ) :
    value μ d x y price periods op build < value ν d x y price periods op build ↔
      0 < d ∧ 0 < x ∧ 0 < y ∧ d < x + y := by
  have hc : 0 < covariance μ - covariance ν := by
    unfold covariance
    rw [h₁, h₂]
    linarith
  rw [← sub_pos, value_change μ ν h₁ h₂ hd, sub_self, sub_self, sub_zero, sub_zero,
    mul_pos_iff_of_pos_left ht, mul_pos_iff_of_pos_left hp, mul_pos_iff_of_pos_left hc,
    overlap_pos_iff]

variable {S : Type*} [Fintype S] (π : FinDist S) (old new : S → FinDist (Bool × Bool))
  (d : S → ℝ) (x y price periods : ℝ)

/-- Average additional units served by reducing joint downtime where service overlaps. -/
def serviceGain : ℝ :=
  π.expect fun s ↦ (joint (old s) - joint (new s)) * overlap (d s) x y

/-- Expected present value across both contextual states and conditional outage laws. -/
def portfolio (law : S → FinDist (Bool × Bool)) (op build : ℝ) : ℝ :=
  π.expect fun s ↦ value (law s) (d s) x y price periods op build

/-- The value of separating outages depends on their timing relative to demand.
The marginal failure rates must agree within each state. -/
theorem portfolio_change (h₁ : ∀ s, firstRate (old s) = firstRate (new s))
    (h₂ : ∀ s, secondRate (old s) = secondRate (new s)) (hd : ∀ s, 0 ≤ d s)
    (op₀ op₁ build₀ build₁ : ℝ) :
    portfolio π d x y price periods new op₁ build₁ -
      portfolio π d x y price periods old op₀ build₀ =
    periods * (price * serviceGain π old new d x y - (op₁ - op₀)) - (build₁ - build₀) := by
  unfold portfolio serviceGain
  rw [← FinDist.expect_sub]
  have he (s : S) :
      value (new s) (d s) x y price periods op₁ build₁ -
        value (old s) (d s) x y price periods op₀ build₀ =
      periods * (price * ((joint (old s) - joint (new s)) * overlap (d s) x y) -
        (op₁ - op₀)) - (build₁ - build₀) := by
    rw [value_change _ _ (h₁ s) (h₂ s) (hd s)]
    unfold covariance
    rw [h₁, h₂, sub_sub_sub_cancel_right]
  have scale (a : ℝ) (f : S → ℝ) : π.expect (fun s ↦ a * f s) = a * π.expect f :=
    π.expect_smul a f
  simp_rw [he]
  rw [FinDist.expect_sub, FinDist.expect_const, scale, FinDist.expect_sub,
    FinDist.expect_const, scale]

/-- Sharp additional construction budget for changing dependence. Equality is a tie. -/
theorem separation_pays_iff (h₁ : ∀ s, firstRate (old s) = firstRate (new s))
    (h₂ : ∀ s, secondRate (old s) = secondRate (new s)) (hd : ∀ s, 0 ≤ d s)
    (op₀ op₁ build₀ build₁ : ℝ) :
    portfolio π d x y price periods old op₀ build₀ ≤
      portfolio π d x y price periods new op₁ build₁ ↔
    build₁ - build₀ ≤ periods * (price * serviceGain π old new d x y - (op₁ - op₀)) := by
  rw [← sub_nonneg, portfolio_change π old new d x y price periods h₁ h₂ hd, sub_nonneg]

/-- If the largest reductions in joint outages occur where service overlaps most,
multiplying the two averages gives a conservative investment test. This allows
some states to experience more joint outages after the change. -/
theorem pays_of_targeting (h₁ : ∀ s, firstRate (old s) = firstRate (new s))
    (h₂ : ∀ s, secondRate (old s) = secondRate (new s)) (hd : ∀ s, 0 ≤ d s)
    (hprice : 0 ≤ price) (ht : 0 ≤ periods)
    (h : MonovaryOn (fun s ↦ joint (old s) - joint (new s))
      (fun s ↦ overlap (d s) x y) π.support)
    (op₀ op₁ build₀ build₁ : ℝ)
    (hc : build₁ - build₀ ≤ periods * (price *
      ((π.expect (fun s ↦ joint (old s)) - π.expect (fun s ↦ joint (new s))) *
        π.expect (fun s ↦ overlap (d s) x y)) - (op₁ - op₀))) :
    portfolio π d x y price periods old op₀ build₀ ≤
      portfolio π d x y price periods new op₁ build₁ := by
  rw [separation_pays_iff π old new d x y price periods h₁ h₂ hd]
  have hl := π.mul_expect_le_expect_mul_of_monovaryOn h
  rw [FinDist.expect_sub] at hl
  exact hc.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left hl hprice) le_rfl) ht)

end MathEconLib.Optimization.SharedOutage
