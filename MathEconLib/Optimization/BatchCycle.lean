/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Optimization.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Batch cycles with changeover downtime

A plant repeats one campaign every `t` units of time. Production takes a fraction `u`
of the cycle and cleaning takes `d` units. Idle time is allowed. For positive downtime
and load in [0, 1), the time balance imposes a positive floor on the cycle length.
Setup costs `K` per campaign and average inventory charges `h * t` per unit time.
All other cost rates are constant. Only steady states with continuous cycle lengths
are compared. Changing the floor leaves load, setup cost and inventory technology fixed.

The setup and inventory trade-off follows F. W. Harris (1913), "How Many Parts to
Make at Once", Factory, The Magazine of Management 10(2), 135–136, 152.
See [design #1428](https://github.com/matheconlib/matheconlib/issues/1428).
-/

@[expose] public noncomputable section

namespace MathEconLib.Optimization.BatchCycle

variable {K h a b t : ℝ}

/-- Translating the time balance into the lower bound used by the program. -/
theorem time_iff {u d : ℝ} (hu : u < 1) :
    u * t + d ≤ t ↔ d / (1 - u) ≤ t := by
  rw [div_le_iff₀ (sub_pos.mpr hu)]
  constructor <;> intro hyp <;> linarith

/-- Relevant cost per unit time at cycle length `t`. -/
def cost (K h t : ℝ) : ℝ := K / t + h * t

/-- Minimize cost by applying `mapObjective Neg.neg` to this program. -/
def program (K h a : ℝ) : ConstrainedProgram ℝ Unit Empty where
  objective := cost K h
  ineq _ x := x - a
  eq := Empty.elim

/-- The longer of the minimum feasible cycle and the unconstrained economic cycle. -/
def period (K h a : ℝ) : ℝ := max a (Real.sqrt (K / h))

/-- Exact cost difference between any two positive cycles, scaled to clear denominators. -/
theorem cost_gap (ha : 0 < a) (ht : 0 < t) :
    (cost K h t - cost K h a) * (t * a) = (t - a) * (h * (t * a) - K) := by
  unfold cost
  field_simp <;> ring

/-- Every feasible deviation from the proposed period is strictly costly. -/
theorem cost_lt (hK : 0 < K) (hh : 0 < h) (ha : 0 < a) (ht : a ≤ t)
    (hne : t ≠ period K h a) : cost K h (period K h a) < cost K h t := by
  let r := Real.sqrt (K / h)
  let p := period K h a
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hK hh)
  have he : h * (r * r) = K := by
    unfold r
    rw [← sq, Real.sq_sqrt (div_pos hK hh).le, mul_comm, div_mul_cancel₀ _ hh.ne']
  have hap : a ≤ p := le_max_left _ _
  have hrp : r ≤ p := le_max_right _ _
  have hp := ha.trans_le hap
  have ht' := ha.trans_le ht
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (mul_pos ht' hp).le
  rw [cost_gap hp ht']
  change 0 < (t - p) * (h * (t * p) - K)
  change t ≠ p at hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have htr : t < r := lt_of_not_ge fun hrt ↦ hlt.not_ge (max_le ht hrt)
    have e : p = r := max_eq_right (ht.trans htr.le)
    rw [e] at hlt ⊢
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr
      ((mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt hr) hh).trans_eq he))
  · have hprod : r * r < t * p :=
      (mul_self_le_mul_self hr.le hrp).trans_lt
        (mul_lt_mul_of_pos_right hgt hp)
    exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr
      (he.symm.trans_lt (mul_lt_mul_of_pos_left hprod hh)))

/-- The program has exactly one solution, including at the switch between regimes. -/
theorem mem_solutions_iff (hK : 0 < K) (hh : 0 < h) (ha : 0 < a) :
    t ∈ ((program K h a).mapObjective Neg.neg).solutions ↔ t = period K h a := by
  rw [ConstrainedProgram.mem_solutions_neg_iff, isMinOn_iff]
  have hf (x : ℝ) : x ∈ (program K h a).feasible ↔ a ≤ x := by
    simp [ConstrainedProgram.feasible, program, sub_nonneg]
  have hp := (hf (period K h a)).2 (le_max_left _ _)
  constructor
  · rintro ⟨ht, hm⟩
    by_contra hne
    exact (cost_lt hK hh ha ((hf t).1 ht) hne).not_ge (hm _ hp)
  · rintro rfl
    refine ⟨hp, fun x hx ↦ ?_⟩
    by_cases e : x = period K h a
    · exact le_of_eq (congrArg (program K h a).objective e.symm)
    exact (cost_lt hK hh ha ((hf x).1 hx) e).le

/-- A lower floor saves money exactly when the old floor exceeded the economic cycle. -/
theorem savings_iff (hK : 0 < K) (hh : 0 < h) (hb : 0 < b) (hba : b < a) :
    cost K h (period K h b) < cost K h (period K h a) ↔ Real.sqrt (K / h) < a := by
  constructor
  · intro hs
    by_contra hn
    have he := le_of_not_gt hn
    simp [period, max_eq_right he, max_eq_right (hba.le.trans he)] at hs
  · intro he
    have hp : period K h b < a := max_lt hba he
    have ha : a ≤ period K h a := le_max_left _ _
    exact cost_lt hK hh hb (hba.le.trans ha) (hp.trans_le ha).ne'

/-- Faster cleaning is valuable precisely when the unconstrained cycle cannot
accommodate the old downtime. Equality in the old time balance gives zero savings. -/
theorem changeover_iff {u d d' : ℝ} (hK : 0 < K) (hh : 0 < h) (hu : u < 1)
    (hd : 0 < d') (hcut : d' < d) :
    cost K h (period K h (d' / (1 - u))) < cost K h (period K h (d / (1 - u))) ↔
      Real.sqrt (K / h) < u * Real.sqrt (K / h) + d := by
  have hu' := sub_pos.mpr hu
  rw [savings_iff hK hh (div_pos hd hu') (div_lt_div_of_pos_right hcut hu')]
  rw [← not_le, ← time_iff hu, not_le]

/-- The maximum recurring fee equals the exact savings from reoptimizing. -/
theorem fee_iff (hK : 0 < K) (hh : 0 < h) (hb : 0 < b) (fee : ℝ) :
    (∃ x : ℝ, b ≤ x ∧ cost K h x + fee ≤ cost K h (period K h a)) ↔
      fee ≤ cost K h (period K h a) - cost K h (period K h b) := by
  constructor
  · rintro ⟨x, hx, hfee⟩
    by_cases e : x = period K h b
    · subst x
      linarith
    linarith [cost_lt hK hh hb hx e]
  · intro hfee
    exact ⟨period K h b, le_max_left _ _, by linarith⟩

end MathEconLib.Optimization.BatchCycle
