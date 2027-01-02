/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanTransport
import Mathlib.Tactic.NormNum

/-! # Exact two-state sharpness of the row-transport Bellman certificate -/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

namespace MathEconLibTest.BellmanTransport

/-- Both models have the same feasible action and state rewards; only the
deterministic next-state row differs. -/
def model (b : Bool) : Model Bool Unit where
  menu _ := {()}
  available _ := by simp
  reward s _ := if s then 1 else 0
  row _ _ := FinDist.pure b

/-- Discount one half. -/
def half : ℝ≥0 := ⟨1 / 2, by norm_num⟩

@[local simp] private theorem half_coe : (half : ℝ) = 1/2 := rfl

theorem half_lt : half < 1 := by
  exact_mod_cast (show (half : ℝ) < 1 by norm_num)

/-- Unit cost for a change of state, zero cost otherwise. -/
def cost (x y : Bool) : ℝ := if x = y then 0 else 1

/-- Deterministic supplied joint row, in perturbed/reference order. -/
def joint : FinDist (Bool × Bool) := FinDist.pure (true, false)

/-- Reference value and perturbed value. -/
def reference (s : Bool) : ℝ := if s then 1 else 0

def perturbed (s : Bool) : ℝ := if s then 2 else 1

theorem joint_fst : joint.map Prod.fst = FinDist.pure true := by
  apply FinDist.ext
  intro s
  cases s <;> simp [joint, FinDist.map_apply]

theorem joint_snd : joint.map Prod.snd = FinDist.pure false := by
  apply FinDist.ext
  intro s
  cases s <;> simp [joint, FinDist.map_apply]

theorem joint_cost : rowTransportCost joint cost = 1 := by
  simp [rowTransportCost, joint, FinDist.expect_pure, cost]

theorem reference_fixed : valueFunction (model false) half half_lt = reference := by
  symm
  apply (contracts (model false) half half_lt).fixedPoint_unique
  funext s
  cases s <;> norm_num [bellman, score, model, FinDist.expect_pure, reference]

theorem perturbed_fixed : valueFunction (model true) half half_lt = perturbed := by
  symm
  apply (contracts (model true) half half_lt).fixedPoint_unique
  funext s
  cases s <;> norm_num [bellman, score, model, FinDist.expect_pure, perturbed]

theorem reference_lipschitz (x y : Bool) : |reference x - reference y| ≤ 1 * cost x y := by
  cases x <;> cases y <;> norm_num [reference, cost]

/-- The theorem's actual certificate is attainable. A unit row cost and
zero reward error give the fixed-point bound 1, not an asymptotic estimate. -/
theorem certified_bound :
    ‖valueFunction (model false) half half_lt -
      valueFunction (model true) half half_lt‖ ≤ 1 := by
  have h := fixed_transport (model true) (model false) half half_lt cost
    (L := 1) (ε := 1) (ρ := 0) (by norm_num) (by norm_num) (by norm_num)
    (by rw [reference_fixed]; exact reference_lipschitz)
    (fun _ ↦ rfl) (fun _ _ ↦ joint)
    (fun _ _ _ ↦ joint_fst) (fun _ _ _ ↦ joint_snd)
    (fun _ _ _ ↦ joint_cost.le) (fun s _ _ ↦ by simp [model])
  norm_num at h
  exact h

/-- The actual loss attains the general upper bound. -/
theorem sharp_fixed :
    ‖valueFunction (model false) half half_lt -
      valueFunction (model true) half half_lt‖ = 1 := by
  refine le_antisymm certified_bound ?_
  rw [reference_fixed, perturbed_fixed]
  have h := norm_le_pi_norm (reference - perturbed) false
  simpa [Pi.sub_apply, Real.norm_eq_abs, reference, perturbed] using h

/-- The one-step score bound is also exact in the same native model. -/
theorem sharp_step (s : Bool) :
    |bellman (model true) half reference s - bellman (model false) half reference s| = 1/2 := by
  cases s <;> norm_num [bellman, score, model, FinDist.expect_pure, reference]

end MathEconLibTest.BellmanTransport
