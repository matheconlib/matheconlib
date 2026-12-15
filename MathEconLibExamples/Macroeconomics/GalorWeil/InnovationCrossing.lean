/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.InnovationDynamics
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite time to autonomous innovation

This is the threshold-crossing conclusion of Proposition 1. Until the crossing,
initial knowledge and the task threshold bound relative research inputs from below.
The human contribution alone therefore adds a uniformly positive amount to AI
capability each period. This proof uses weakly increasing human productivity on
positive capability levels and needs no elasticity or saturation hypothesis.

The path starts from arbitrary positive stocks. Both growth comparisons hold
at the realized stocks. The analysis of balanced growth and the two limiting
regimes after activation requires additional arguments.

## References

Oded Galor (2026), *The Third Great Transition: From Human-Bound to Autonomous
AI-Driven Innovation*, CESifo Working Paper 13163, Sections 2.2–3,
equations (6), (8)–(13) and Proposition 1.
[Working paper](https://www.ifo.de/DocDL/cesifo1_wp13163.pdf).
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.ThirdTransition.Dynamics

/-- The two stocks follow the paper's innovation laws from date zero. -/
def stocks (d : Dynamics) (A₀ M₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (A₀, M₀)
  | t + 1 =>
    let x := d.stocks A₀ M₀ t
    (d.nextA x.1 x.2, d.nextM x.1 x.2)

/-- A lower bound on the absolute gain in capability while the autonomous
channel is inactive. -/
def minimumGain (d : Dynamics) (A₀ M₀ : ℝ) : ℝ :=
  (A₀ / d.T) ^ d.xi * d.humanM M₀ * M₀

variable {d : Dynamics} {A₀ M₀ : ℝ}

theorem minimumGain_pos (hd : d.Valid) (hA : 0 < A₀) (hM : 0 < M₀) :
    0 < d.minimumGain A₀ M₀ :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos (div_pos hA hd.T_pos) _)
    (humanM_pos hd hM)) hM

theorem stocks_nondecreasing (hd : d.Valid) (hA : 0 < A₀) (hM : 0 < M₀) :
    Monotone (d.stocks A₀ M₀) := by
  have init (t : ℕ) : (A₀, M₀) ≤ d.stocks A₀ M₀ t := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      have ha := hA.trans_le ih.1
      have hm := hM.trans_le ih.2
      exact ⟨ih.1.trans (le_nextA hd ha hm), ih.2.trans (le_nextM hd ha hm)⟩
  apply monotone_nat_of_le_succ
  intro t
  have ha := hA.trans_le (init t).1
  have hm := hM.trans_le (init t).2
  exact ⟨le_nextA hd ha hm, le_nextM hd ha hm⟩

/-- A positive amount of human research continues before the threshold,
even if the two stocks have very different growth rates. -/
theorem gain_before_crossing (hd : d.Valid) (hη : MonotoneOn d.eta (Set.Ioi 0))
    (hA : 0 < A₀) (hM : 0 < M₀) {A M : ℝ} (ha : A₀ ≤ A) (hm : M₀ ≤ M)
    (ht : M ≤ d.T) : M + d.minimumGain A₀ M₀ ≤ d.nextM A M := by
  have hmp := hM.trans_le hm
  have hx : A₀ / d.T ≤ A / M :=
    (div_le_div_of_nonneg_right ha hd.T_pos.le).trans
      (div_le_div_of_nonneg_left (hA.trans_le ha).le hmp ht)
  have hr := Real.rpow_le_rpow (div_pos hA hd.T_pos).le hx hd.xi_pos.le
  have hy : d.humanM M₀ ≤ d.humanM M :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hd.eta_pos _ hM).le (hη hM hmp hm)
        (sub_nonneg.mpr hd.beta_lt_one.le))
      (Real.rpow_nonneg hd.effortM_pos.le _)
  have hbase := mul_le_mul hr hy (humanM_pos hd hM).le
    (Real.rpow_nonneg (div_pos (hA.trans_le ha) hmp).le _)
  have hl := mul_le_mul hbase hm hM.le
    (mul_nonneg (Real.rpow_nonneg (div_pos (hA.trans_le ha) hmp).le _)
      (humanM_pos hd hmp).le)
  unfold minimumGain nextM capabilityGrowth capabilityHumanGrowth
  rw [effective_eq_zero_of_le ht, mul_zero, add_zero, add_mul, one_mul]
  exact add_le_add_right hl _

/-- A finite upper bound on waiting time. The premise compares a proposed
date with a bound calculated solely from initial stocks and primitives. -/
theorem crosses_by (hd : d.Valid) (hη : MonotoneOn d.eta (Set.Ioi 0))
    (hA : 0 < A₀) (hM : 0 < M₀) {N : ℕ}
    (hN : d.T < M₀ + N * d.minimumGain A₀ M₀) :
    d.T < (d.stocks A₀ M₀ N).2 := by
  have mono := stocks_nondecreasing hd hA hM
  by_contra! h
  have lower (t : ℕ) (ht : t ≤ N) :
      M₀ + t * d.minimumGain A₀ M₀ ≤ (d.stocks A₀ M₀ t).2 := by
    induction t with
    | zero => simp [stocks]
    | succ t ih =>
      have ht' := Nat.le_of_succ_le ht
      have lo := mono (Nat.zero_le t)
      have step := gain_before_crossing hd hη hA hM lo.1 lo.2 ((mono ht').2.trans h)
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (add_le_add_left (ih ht') _).trans step
  exact hN.not_ge ((lower N le_rfl).trans h)

/-- Eventually, autonomous innovation strictly increases growth in both sectors
relative to using only the human term at the same state. -/
theorem eventually_operational (hd : d.Valid) (hη : MonotoneOn d.eta (Set.Ioi 0))
    (hA : 0 < A₀) (hM : 0 < M₀) :
    ∃ N : ℕ, ∀ t ≥ N, let x := d.stocks A₀ M₀ t
      d.T < x.2 ∧ d.knowledgeHumanGrowth x.2 < d.knowledgeGrowth x.1 x.2 ∧
        d.capabilityHumanGrowth x.1 x.2 < d.capabilityGrowth x.1 x.2 := by
  have hg := minimumGain_pos hd hA hM
  obtain ⟨N, hN⟩ := exists_nat_gt ((d.T - M₀) / d.minimumGain A₀ M₀)
  have hc := crosses_by hd hη hA hM (N := N) (by linarith [(div_lt_iff₀ hg).mp hN])
  refine ⟨N, fun t ht => ?_⟩
  have mono := stocks_nondecreasing hd hA hM
  have lo := mono (Nat.zero_le t)
  have hx := hc.trans_le (mono ht).2
  have ha := hA.trans_le lo.1
  have hm := hM.trans_le lo.2
  exact ⟨hx, (knowledgeGrowth_gt_human_iff hd ha hm).mpr hx,
    (capabilityGrowth_gt_human_iff hd ha hm).mpr hx⟩

end MathEconLibExamples.Macroeconomics.GalorWeil.ThirdTransition.Dynamics
end
