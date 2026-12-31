/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.Cournot.Linear
public import MathEconLib.Competition.Pigou
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correcting linear Cournot market power and pollution jointly

For untruncated inverse demand a-bQ, common marginal production cost k, and
constant marginal external damage d, total surplus (consumer plus producer
surplus, minus pollution damage) is (a-k-d)Q-bQ²/2 in the same monetary units.
Tax payments are transfers and do not subtract from this social surplus.

We use the native Pigou welfare carrier with linear gross benefit and an
aggregate deduction representing both demand curvature and external damage.
This aggregate deduction is not solely pollution. The actual policy charge
is a constant per-unit charge in the native strategic Cournot game.
It may be negative: a subsidy is required when the market-power wedge
exceeds marginal pollution damage. No nonnegative-tax existence claim is
made. The symmetric implementing formula assumes positive number of firms,
positive demand slope, and nonnegative net demand margin.
-/

@[expose] public noncomputable section

namespace MathEconLib.Competition.Cournot.PigouBridge

open Finset MathEconLib.GameTheory

/-- Monetary social surplus as a function of total production. -/
def surplus (a b k d Q : ℝ) : ℝ :=
  (a - k - d) * Q - b / 2 * Q ^ 2

/-- Use the native Pigou welfare carrier with net linear benefit and the
aggregate demand-curvature and external-damage deduction. -/
def welfareProblem (n : ℕ) (a b k d : ℝ) : MathEconLib.Competition.Pigou.Problem (Fin n) where
  benefit _ x := (a - k) * x
  damage Q := d * Q + b / 2 * Q ^ 2

/-- The native Pigou welfare equals the linear-demand surplus accounting. -/
theorem welfare_eq {n : ℕ} (a b k d : ℝ) (q : Fin n → ℝ) :
    (welfareProblem n a b k d).welfare q = surplus a b k d (∑ j, q j) := by
  change (∑ j, (a - k) * q j) -
    (d * (∑ j, q j) + b / 2 * (∑ j, q j) ^ 2) = _
  rw [← mul_sum]
  unfold surplus
  ring

/-- The total-quantity change from a single native unilateral deviation. -/
theorem total_update {n : ℕ} (q : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    (∑ j, Function.update q i x j) = (∑ j, q j) + x - q i := by
  have h₁ := Finset.sum_erase_add univ (Function.update q i x) (mem_univ i)
  have h₂ := Finset.sum_erase_add univ q (mem_univ i)
  have heq : (∑ j ∈ univ.erase i, Function.update q i x j) = ∑ j ∈ univ.erase i, q j := by
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [heq, Function.update_self] at h₁
  linarith

/-- Exact increment in the native taxed Cournot firm's profit from a change
in its own quantity; the extra own-output term is the strategic price effect. -/
theorem profit_change {n : ℕ} (a b k τ : ℝ) (q : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    profit a b (k + τ) i (Function.update q i x) - profit a b (k + τ) i q =
      (a - k - τ - b * (∑ j, q j) - b * q i) * (x - q i) -
        b * (x - q i) ^ 2 := by
  rw [profit, profit, Function.update_self, total_update]
  ring

/-- Exact difference between the social and firm-private changes in money
units. The first-order wedge is policy charge minus external damage plus
the market-power term b*q_i; the quadratic remainder is explicit. -/
theorem strategic_distortion {n : ℕ} (a b k d τ : ℝ) (q : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    ((welfareProblem n a b k d).welfare (Function.update q i x) -
      (welfareProblem n a b k d).welfare q) -
      (profit a b (k + τ) i (Function.update q i x) - profit a b (k + τ) i q) =
        (τ - d + b * q i) * (x - q i) + b / 2 * (x - q i) ^ 2 := by
  rw [welfare_eq, welfare_eq, profit_change, total_update]
  unfold surplus
  ring

/-- Unconstrained social optimum total. It is feasible when the net margin
a-k-d is nonnegative and b is positive. -/
def efficientTotal (a b k d : ℝ) : ℝ := (a - k - d) / b

/-- Its equal division across n independent firms (n>0 in economic uses). -/
def efficientQuantity (n : ℕ) (a b k d : ℝ) : ℝ := efficientTotal a b k d / (n : ℝ)

/-- Constant charge needed to implement the efficient symmetric quantity,
possibly a subsidy. -/
def correctiveCharge (n : ℕ) (a b k d : ℝ) : ℝ := d - b * efficientQuantity n a b k d

/-- The exact complete-square social loss at an arbitrary total quantity. -/
theorem surplus_gap (a b k d Q : ℝ) (hb : 0 < b) :
    surplus a b k d (efficientTotal a b k d) - surplus a b k d Q =
      b / 2 * (Q - efficientTotal a b k d) ^ 2 := by
  have h : efficientTotal a b k d * b = a - k - d := div_mul_cancel₀ _ hb.ne'
  unfold surplus
  linear_combination (Q - efficientTotal a b k d) * h

/-- Equal division of the optimum gives its exact aggregate. -/
theorem efficient_profile_total (n : ℕ) (a b k d : ℝ) (hn : 0 < n) :
    (∑ _j : Fin n, efficientQuantity n a b k d) = efficientTotal a b k d := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, efficientQuantity]
  field_simp

/-- Every equal-share efficient quantity is feasible under the nonnegative
margin assumptions. -/
theorem efficientQuantity_nonneg (n : ℕ) (a b k d : ℝ) (hb : 0 < b) (hm : k + d ≤ a) :
    0 ≤ efficientQuantity n a b k d := by
  unfold efficientQuantity efficientTotal
  exact div_nonneg (div_nonneg (by linarith) hb.le) (Nat.cast_nonneg n)

/-- The efficient equal-share profile maximizes native Pigou welfare. -/
theorem efficient_profile_optimal (n : ℕ) (a b k d : ℝ)
    (hn : 0 < n) (hb : 0 < b) (hm : k + d ≤ a) :
    (fun _ : Fin n => efficientQuantity n a b k d) ∈
      (welfareProblem n a b k d).welfareMaximizers := by
  rw [MathEconLib.Competition.Pigou.Problem.mem_welfareMaximizers_iff]
  refine ⟨fun _ => efficientQuantity_nonneg n a b k d hb hm, ?_⟩
  intro q hq
  change (welfareProblem n a b k d).welfare q ≤
    (welfareProblem n a b k d).welfare (fun _ => efficientQuantity n a b k d)
  rw [welfare_eq, welfare_eq, efficient_profile_total n a b k d hn]
  have h := surplus_gap a b k d (∑ j, q j) hb
  linarith [mul_nonneg (show 0 ≤ b / 2 by positivity)
    (sq_nonneg ((∑ j, q j) - efficientTotal a b k d))]

/-- The constant joint correction consumes the native Cournot quantity formula. -/
theorem corrected_quantity (n : ℕ) (a b k d : ℝ) (hn : 0 < n) (hb : 0 < b) :
    symmetricQuantity n a b (k + correctiveCharge n a b k d) = efficientQuantity n a b k d := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hnp : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold symmetricQuantity correctiveCharge efficientQuantity efficientTotal
  field_simp [hb.ne', hn', hnp]
  ring

/-- At the target symmetric quantity the charge equals marginal pollution
damage minus exactly the firm's own market-power wedge. -/
theorem correctiveCharge_sub_damage (n : ℕ) (a b k d : ℝ) :
    correctiveCharge n a b k d - d = -b * efficientQuantity n a b k d := by
  unfold correctiveCharge
  ring

/-- The required subsidy is strictly negative exactly when the own-quantity
market-power wedge exceeds marginal pollution damage. -/
theorem charge_negative_iff (n : ℕ) (a b k d : ℝ) :
    correctiveCharge n a b k d < 0 ↔ d < b * efficientQuantity n a b k d := by
  unfold correctiveCharge
  exact sub_neg

/-- Uniqueness of the constant charge that realizes the efficient symmetric
quantity in the native stationary quantity formula. This does not assert
uniqueness of arbitrary equilibria. -/
theorem charge_iff_corrected_quantity (n : ℕ) (a b k d τ : ℝ)
    (hn : 0 < n) (hb : 0 < b) :
    symmetricQuantity n a b (k + τ) = efficientQuantity n a b k d ↔
      τ = correctiveCharge n a b k d := by
  rw [← corrected_quantity n a b k d hn hb]
  constructor
  · intro h
    have hden : b * ((n : ℝ) + 1) ≠ 0 := by positivity
    have hh := congrArg (fun x : ℝ => x * (b * ((n : ℝ) + 1))) h
    simp only [symmetricQuantity, div_mul_cancel₀ _ hden] at hh
    linarith
  · rintro rfl
    rfl

/-- Native nonnegative Cournot Nash equilibrium under the corrected charge
attains the native Pigou welfare optimum at the same physical profile. -/
theorem corrected_nash_and_optimal (n : ℕ) (a b k d : ℝ)
    (hn : 0 < n) (hb : 0 < b) (hm : k + d ≤ a) :
    ∃ hc : k + correctiveCharge n a b k d ≤ a,
      (game n a b (k + correctiveCharge n a b k d)).IsNash
        (symmetricProfile n a b (k + correctiveCharge n a b k d) hb hc) ∧
      (fun i => (symmetricProfile n a b (k + correctiveCharge n a b k d) hb hc i).val) ∈
        (welfareProblem n a b k d).welfareMaximizers := by
  have hc : k + correctiveCharge n a b k d ≤ a := by
    unfold correctiveCharge
    linarith [mul_nonneg hb.le (efficientQuantity_nonneg n a b k d hb hm)]
  refine ⟨hc, symmetricProfile_isNash n a b _ hb hc, ?_⟩
  simpa only [symmetricProfile, corrected_quantity n a b k d hn hb] using
    efficient_profile_optimal n a b k d hn hb hm

/-- With pollution charge alone the native symmetric total is n/(n+1)
times the social optimum. -/
theorem pollution_only_total (n : ℕ) (a b k d : ℝ) (hb : 0 < b) :
    (∑ _j : Fin n, symmetricQuantity n a b (k + d)) =
      (n : ℝ) / ((n : ℝ) + 1) * efficientTotal a b k d := by
  have hnp : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    symmetricQuantity, efficientTotal]
  field_simp [hb.ne', hnp]
  ring

/-- The exact welfare loss from charging only marginal pollution damage,
evaluated at the native symmetric quantity (Nash when margin is nonnegative). -/
theorem pollution_only_loss (n : ℕ) (a b k d : ℝ) (hn : 0 < n) (hb : 0 < b) :
    (welfareProblem n a b k d).welfare (fun _ => efficientQuantity n a b k d) -
      (welfareProblem n a b k d).welfare (fun _ => symmetricQuantity n a b (k + d)) =
      (a - k - d) ^ 2 / (2 * b * ((n : ℝ) + 1) ^ 2) := by
  rw [welfare_eq, welfare_eq, efficient_profile_total n a b k d hn,
    pollution_only_total n a b k d hb, surplus_gap a b k d _ hb]
  have hnp : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold efficientTotal
  field_simp [hb.ne', hnp]
  ring

/-- With strictly positive demand margin, the welfare loss is strictly positive:
environmental correction alone leaves the market-power distortion. -/
theorem pollution_only_strict_loss (n : ℕ) (a b k d : ℝ)
    (hn : 0 < n) (hb : 0 < b) (hm : k + d < a) :
    (welfareProblem n a b k d).welfare (fun _ => symmetricQuantity n a b (k + d)) <
      (welfareProblem n a b k d).welfare (fun _ => efficientQuantity n a b k d) := by
  rw [← sub_pos, pollution_only_loss n a b k d hn hb]
  exact div_pos (pow_pos (by linarith) _) (by positivity)

/-- At zero margin the two policy charges coincide, and the native symmetric
quantity is zero. This is the exact boundary of the interior distortion. -/
theorem zero_margin (n : ℕ) (a b k d : ℝ) (h : a = k + d) :
    correctiveCharge n a b k d = d ∧ symmetricQuantity n a b (k + d) = 0 := by
  subst a
  simp [correctiveCharge, efficientQuantity, efficientTotal, symmetricQuantity]

end MathEconLib.Competition.Cournot.PigouBridge
