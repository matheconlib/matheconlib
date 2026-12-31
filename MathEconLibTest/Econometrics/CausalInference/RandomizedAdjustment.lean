/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.CausalInference.RandomizedAdjustment
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-! # Strict precision gain with identical zero individual effects -/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.CausalInference.PotentialResponse BigOperators

namespace MathEconLibTest.CausalInference.RandomizedAdjustment

/-- Equal mass on the two sampled types. -/
def law : FinDist (Fin 2) := FinDist.uniform

/-- Baseline outcomes 0 and 2, with zero individual treatment effect. -/
def response : MathEconLib.CausalInference.PotentialResponse Bool (Fin 2) ℝ :=
  fun _ i ↦ 2 * i.val

/-- Fine reports reveal the oracle adjustment. -/
theorem fine_mean (i : Fin 2) :
    cellMean law id (fun i ↦ response true i + response false i) i = 4 * i.val := by
  have hp : 0 < law.probEvent {x | id x = i} := by
    rw [law, FinDist.probEvent_uniform]
    simp only [id_eq, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff, Fintype.card_fin,
      Nat.cast_ofNat, Nat.ofNat_pos, div_pos_iff_of_pos_right, Nat.cast_pos, Finset.card_pos]
    exact ⟨i, by simp⟩
  rw [cellMean, ← FinDist.conditionalOn_eq_conditionalOnOrSelf _ _ hp]
  apply FinDist.expect_conditionalOn_of_forall_mem
  intro x hx
  change x = i at hx
  subst x
  simp [response]
  ring

/-- The pooled report reveals only the common mean. -/
theorem coarse_mean :
    cellMean law (fun _ : Fin 2 ↦ ()) (fun i ↦ response true i + response false i) () = 2 := by
  let e : Set (Fin 2) := {i | (fun _ : Fin 2 ↦ ()) i = ()}
  have hp : law.probEvent e = 1 := by
    simp [e, law, FinDist.probEvent_uniform]
  have h := law.probEvent_smul_expect_conditionalOnOrSelf e
    (fun i ↦ response true i + response false i)
  rw [hp, one_smul] at h
  change cellMean law (fun _ : Fin 2 ↦ ()) _ () = _ at h
  rw [h]
  simp [e, law, FinDist.expect, Fin.sum_univ_two, response, smul_eq_mul]
  norm_num

/-- Exact zero oracle MSE with the fine report. -/
theorem fine_mse :
    (trialLaw law).expect (fun z ↦ (adjustedContrast response id
      (cellMean law id (fun i ↦ response true i + response false i)) z - 0)^2) = 0 := by
  rw [contrast_mse]
  simp only [fine_mean]
  simp [law, FinDist.expect, Fin.sum_univ_two, response, smul_eq_mul]
  norm_num

/-- Exact pooled oracle MSE of four, despite zero effect for each type. -/
theorem coarse_mse :
    (trialLaw law).expect (fun z ↦ (adjustedContrast response (fun _ : Fin 2 ↦ ())
      (cellMean law (fun _ : Fin 2 ↦ ())
        (fun i ↦ response true i + response false i)) z - 0)^2) = 4 := by
  rw [contrast_mse]
  simp only [coarse_mean]
  simp [law, FinDist.expect, Fin.sum_univ_two, response, smul_eq_mul]
  norm_num

end MathEconLibTest.CausalInference.RandomizedAdjustment

