/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.QuadraticInformation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Common-curvature information-value controls -/

@[expose] public section

noncomputable section

open BigOperators MathEconLib.Probability MathEconLib.Decision.QuadraticInformation

namespace MathEconLibTest.Decision.QuadraticInformation

def returnPayoff (b : Bool) : ℝ := if b then 4 else 2

private theorem mean_fine (b : Bool) :
    reportMean FinDist.uniform id returnPayoff b = returnPayoff b := by
  let d : FinDist Bool := FinDist.uniform
  have hm : d.probEvent {ω | id ω = b} = 1 / 2 := by
    rw [show d = FinDist.uniform by rfl, FinDist.probEvent_uniform]
    have hc : (Finset.univ.filter (fun ω : Bool => ω ∈ {x | id x = b})).card = 1 := by
      cases b <;> decide
    rw [hc]
    norm_num
  have h := d.probEvent_smul_expect_conditionalOnOrSelf {ω | id ω = b} returnPayoff
  change d.probEvent {ω | id ω = b} * reportMean d id returnPayoff b =
    d.expect (fun ω => if ω = b then returnPayoff ω else 0) at h
  rw [hm] at h
  cases b <;>
    norm_num [d, FinDist.expect_eq_sum, smul_eq_mul, FinDist.uniform_apply,
      Fintype.sum_bool, returnPayoff] at h ⊢ <;> linarith

private theorem mean_coarse :
    reportMean FinDist.uniform (fun _ : Bool => ()) returnPayoff () = 3 := by
  let d : FinDist Bool := FinDist.uniform
  have hm : d.probEvent {ω | (fun _ : Bool => ()) ω = ()} = 1 := by
    rw [show d = FinDist.uniform by rfl, FinDist.probEvent_uniform]
    norm_num
  have h := d.probEvent_smul_expect_conditionalOnOrSelf
    {ω | (fun _ : Bool => ()) ω = ()} returnPayoff
  change d.probEvent {ω | (fun _ : Bool => ()) ω = ()} *
    reportMean d (fun _ : Bool => ()) returnPayoff () = d.expect returnPayoff at h
  rw [hm, one_mul] at h
  norm_num [d, FinDist.expect_eq_sum, smul_eq_mul, FinDist.uniform_apply,
    Fintype.sum_bool, returnPayoff] at h
  exact h

private theorem cap_optimal {R : Type*} (signal : Bool → R) (a : R → ℝ)
    (ha : ∀ r, 0 ≤ a r ∧ a r ≤ 1) :
    score FinDist.uniform signal returnPayoff 1 a ≤
      score FinDist.uniform signal returnPayoff 1 (fun _ => 1) := by
  unfold score
  apply FinDist.expect_mono
  intro ω
  have ha' := ha (signal ω)
  have hX : 2 ≤ returnPayoff ω := by cases ω <;> norm_num [returnPayoff]
  have hprod : 0 ≤ (1 - a (signal ω)) * (returnPayoff ω - (1 + a (signal ω)) / 2) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith only [hprod]

/-- With exposure capped at one, both report structures attain the same value,
although the unrestricted formula gives strictly positive value one half. -/
theorem bounded_action_falsifier :
    (∀ a : Bool → ℝ, (∀ r, 0 ≤ a r ∧ a r ≤ 1) →
      score FinDist.uniform id returnPayoff 1 a ≤
        score FinDist.uniform id returnPayoff 1 (fun _ => 1)) ∧
    (∀ a : Unit → ℝ, (∀ r, 0 ≤ a r ∧ a r ≤ 1) →
      score FinDist.uniform (fun _ : Bool => ()) returnPayoff 1 a ≤
        score FinDist.uniform (fun _ : Bool => ()) returnPayoff 1 (fun _ => 1)) ∧
    score FinDist.uniform id returnPayoff 1 (fun _ => 1) =
      score FinDist.uniform (fun _ : Bool => ()) returnPayoff 1 (fun _ => 1) ∧
    score FinDist.uniform id returnPayoff 1 (optimalExposure FinDist.uniform id returnPayoff 1) -
      score FinDist.uniform (fun _ : Bool => ()) returnPayoff 1
        (optimalExposure FinDist.uniform (fun _ : Bool => ()) returnPayoff 1) = 1 / 2 := by
  refine ⟨cap_optimal id, cap_optimal (fun _ => ()), rfl, ?_⟩
  rw [refinement_gain_eq (g := fun _ => ()) _ _ _ (fun _ => rfl) returnPayoff (by norm_num)]
  simp only [id_eq, mean_fine, mean_coarse]
  norm_num [FinDist.expect_eq_sum, smul_eq_mul, FinDist.uniform_apply,
    Fintype.sum_bool, returnPayoff]

end MathEconLibTest.Decision.QuadraticInformation
