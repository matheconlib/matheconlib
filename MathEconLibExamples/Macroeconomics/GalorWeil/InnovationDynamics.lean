/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.InnovationTasks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-stock innovation dynamics

Oded Galor (2026), *The Third Great Transition: From Human-Bound to Autonomous
AI-Driven Innovation*,
CESifo Working Paper 13163, §§2.2–2.3, equations (6), (9)–(13).
[Working paper](https://www.ifo.de/DocDL/cesifo1_wp13163.pdf).

Human effort is supplied as `effortA = λ_A H` and `effortM = λ_M H`.
The two growth laws retain real exponents and the CES knowledge aggregator.
Strict improvements compare full and human-only growth at the same stocks;
they do not compare entire counterfactual trajectories. Positivity and one-step
persistence need neither boundedness nor differentiability of human productivity.
We do not prove a phase portrait or balanced growth. Finite threshold crossing is
treated separately in `InnovationCrossing.lean`.
-/

@[expose] public section

namespace MathEconLibExamples.Macroeconomics.GalorWeil.ThirdTransition

/-- Equation (6), with the allocated research input `effort = λ_j H` given. -/
noncomputable def humanIntensity (effort beta productivity : ℝ) : ℝ :=
  effort ^ beta * productivity ^ (1 - beta)

/-- Parameters and human productivity for equations (6), (9)–(13). -/
structure Dynamics where
  p : ℝ
  q : ℝ
  T : ℝ
  chiA : ℝ
  chiM : ℝ
  theta : ℝ
  omega : ℝ
  rho : ℝ
  xi : ℝ
  alpha : ℝ
  beta : ℝ
  effortA : ℝ
  effortM : ℝ
  eta : ℝ → ℝ

/-- Paper parameter domains and positive inputs. Smoothness and saturation of `eta`
are not needed for the local results in this module. -/
structure Dynamics.Valid (d : Dynamics) : Prop where
  p_pos : 0 < d.p
  q_gt_one : 1 < d.q
  T_pos : 0 < d.T
  chiA_pos : 0 < d.chiA
  chiM_pos : 0 < d.chiM
  theta_pos : 0 < d.theta
  theta_le_one : d.theta ≤ 1
  omega_pos : 0 < d.omega
  omega_lt_one : d.omega < 1
  rho_pos : 0 < d.rho
  rho_lt_one : d.rho < 1
  xi_pos : 0 < d.xi
  xi_lt_one : d.xi < 1
  alpha_pos : 0 < d.alpha
  beta_pos : 0 < d.beta
  beta_lt_one : d.beta < 1
  effortA_pos : 0 < d.effortA
  effortM_pos : 0 < d.effortM
  eta_pos : ∀ M, 0 < M → 0 < d.eta M

/-- Knowledge-directed human intensity. -/
noncomputable def Dynamics.humanA (d : Dynamics) (M : ℝ) : ℝ :=
  humanIntensity d.effortA d.beta (d.eta M)

/-- AI-directed human intensity. -/
noncomputable def Dynamics.humanM (d : Dynamics) (M : ℝ) : ℝ :=
  humanIntensity d.effortM d.beta (d.eta M)

/-- CES aggregator from equation (10). -/
noncomputable def cesGrowth (omega rho human ai : ℝ) : ℝ :=
  (omega * human ^ rho + (1 - omega) * ai ^ rho) ^ (1 / rho)

/-- Equation (11). -/
noncomputable def Dynamics.knowledgeGrowth (d : Dynamics) (A M : ℝ) : ℝ :=
  cesGrowth d.omega d.rho (d.humanA M) (effective d.p d.q d.T d.chiA d.theta A M)

/-- Human-only knowledge growth at the same state. -/
noncomputable def Dynamics.knowledgeHumanGrowth (d : Dynamics) (M : ℝ) : ℝ :=
  cesGrowth d.omega d.rho (d.humanA M) 0

/-- Human component in equation (12). -/
noncomputable def Dynamics.capabilityHumanGrowth (d : Dynamics) (A M : ℝ) : ℝ :=
  (A / M) ^ d.xi * d.humanM M

/-- Equation (12), retaining the complementary knowledge input. -/
noncomputable def Dynamics.capabilityGrowth (d : Dynamics) (A M : ℝ) : ℝ :=
  d.capabilityHumanGrowth A M + d.alpha * effective d.p d.q d.T d.chiM d.theta A M

/-- Next knowledge stock. -/
noncomputable def Dynamics.nextA (d : Dynamics) (A M : ℝ) : ℝ :=
  (1 + d.knowledgeGrowth A M) * A

/-- Next AI capability stock. -/
noncomputable def Dynamics.nextM (d : Dynamics) (A M : ℝ) : ℝ :=
  (1 + d.capabilityGrowth A M) * M

theorem Dynamics.humanA_pos {d : Dynamics} (hd : d.Valid) {M : ℝ} (hM : 0 < M) :
    0 < d.humanA M :=
  mul_pos (Real.rpow_pos_of_pos hd.effortA_pos _)
    (Real.rpow_pos_of_pos (hd.eta_pos M hM) _)

theorem Dynamics.humanM_pos {d : Dynamics} (hd : d.Valid) {M : ℝ} (hM : 0 < M) :
    0 < d.humanM M :=
  mul_pos (Real.rpow_pos_of_pos hd.effortM_pos _)
    (Real.rpow_pos_of_pos (hd.eta_pos M hM) _)

/-- Both inputs of the CES aggregator are nonnegative on the economic domain. -/
theorem cesGrowth_nonneg {omega rho human ai : ℝ} (hw : 0 ≤ omega)
    (hw1 : omega ≤ 1) (hh : 0 ≤ human) (hi : 0 ≤ ai) :
    0 ≤ cesGrowth omega rho human ai := by
  exact Real.rpow_nonneg (add_nonneg (mul_nonneg hw (Real.rpow_nonneg hh _))
    (mul_nonneg (sub_nonneg.mpr hw1) (Real.rpow_nonneg hi _))) _

/-- A positive autonomous input strictly raises CES growth, and only such an input does. -/
theorem cesGrowth_gt_human_iff {omega rho human ai : ℝ}
    (hw : 0 < omega) (hw1 : omega < 1) (hr : 0 < rho)
    (hh : 0 ≤ human) (hi : 0 ≤ ai) :
    cesGrowth omega rho human 0 < cesGrowth omega rho human ai ↔ 0 < ai := by
  unfold cesGrowth
  rw [Real.zero_rpow (ne_of_gt hr), mul_zero, add_zero]
  rw [Real.rpow_lt_rpow_iff
    (mul_nonneg hw.le (Real.rpow_nonneg hh _))
    (add_nonneg (mul_nonneg hw.le (Real.rpow_nonneg hh _))
      (mul_nonneg (sub_nonneg.mpr hw1.le) (Real.rpow_nonneg hi _)))
    (one_div_pos.mpr hr)]
  constructor
  · intro h
    by_contra hn
    have hz : ai = 0 := le_antisymm (le_of_not_gt hn) hi
    simp [hz, Real.zero_rpow (ne_of_gt hr)] at h
  · intro h
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hw1) (Real.rpow_pos_of_pos h _))

theorem Dynamics.knowledgeGrowth_nonneg {d : Dynamics} (hd : d.Valid)
    {A M : ℝ} (hA : 0 < A) (hM : 0 < M) : 0 ≤ d.knowledgeGrowth A M :=
  cesGrowth_nonneg hd.omega_pos.le hd.omega_lt_one.le (Dynamics.humanA_pos hd hM).le
    (effective_nonneg hd.p_pos hd.q_gt_one hd.T_pos hd.chiA_pos hd.theta_pos hA hM)

theorem Dynamics.capabilityGrowth_nonneg {d : Dynamics} (hd : d.Valid)
    {A M : ℝ} (hA : 0 < A) (hM : 0 < M) : 0 ≤ d.capabilityGrowth A M :=
  add_nonneg (mul_nonneg (Real.rpow_nonneg (div_pos hA hM).le _) (Dynamics.humanM_pos hd hM).le)
    (mul_nonneg hd.alpha_pos.le
      (effective_nonneg hd.p_pos hd.q_gt_one hd.T_pos hd.chiM_pos hd.theta_pos hA hM))

/-- Same-state knowledge growth is strictly higher precisely above the threshold. -/
theorem Dynamics.knowledgeGrowth_gt_human_iff {d : Dynamics} (hd : d.Valid)
    {A M : ℝ} (hA : 0 < A) (hM : 0 < M) :
    d.knowledgeHumanGrowth M < d.knowledgeGrowth A M ↔ d.T < M := by
  exact (cesGrowth_gt_human_iff hd.omega_pos hd.omega_lt_one hd.rho_pos
    (Dynamics.humanA_pos hd hM).le
    (effective_nonneg hd.p_pos hd.q_gt_one hd.T_pos hd.chiA_pos hd.theta_pos hA hM)).trans
    (effective_pos_iff hd.p_pos hd.q_gt_one hd.T_pos hd.chiA_pos hd.theta_pos hA hM)

/-- Same-state capability growth is strictly higher precisely above the threshold. -/
theorem Dynamics.capabilityGrowth_gt_human_iff {d : Dynamics} (hd : d.Valid)
    {A M : ℝ} (hA : 0 < A) (hM : 0 < M) :
    d.capabilityHumanGrowth A M < d.capabilityGrowth A M ↔ d.T < M := by
  unfold capabilityGrowth
  rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_left hd.alpha_pos]
  exact effective_pos_iff hd.p_pos hd.q_gt_one hd.T_pos hd.chiM_pos hd.theta_pos hA hM

theorem Dynamics.le_nextA {d : Dynamics} (hd : d.Valid)
    {A M : ℝ} (hA : 0 < A) (hM : 0 < M) : A ≤ d.nextA A M := by
  have h := Dynamics.knowledgeGrowth_nonneg hd hA hM
  unfold nextA
  nlinarith

theorem Dynamics.le_nextM {d : Dynamics} (hd : d.Valid)
    {A M : ℝ} (hA : 0 < A) (hM : 0 < M) : M ≤ d.nextM A M := by
  have h := Dynamics.capabilityGrowth_nonneg hd hA hM
  unfold nextM
  nlinarith

/-- The exact relative-capability transition, without asserting its sign. -/
theorem Dynamics.relative_transition (d : Dynamics) (A M : ℝ) :
    d.nextM A M / d.nextA A M =
      (M / A) * ((1 + d.capabilityGrowth A M) / (1 + d.knowledgeGrowth A M)) := by
  simp only [nextA, nextM, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Once the strict activation threshold is crossed, the next state remains above it. -/
theorem Dynamics.activation_persists {d : Dynamics} (hd : d.Valid)
    {A M : ℝ} (hA : 0 < A) (hM : 0 < M) (h : d.T < M) : d.T < d.nextM A M :=
  h.trans_le (Dynamics.le_nextM hd hA hM)

end MathEconLibExamples.Macroeconomics.GalorWeil.ThirdTransition
