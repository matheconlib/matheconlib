/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Process.RecoveryRouting
import Mathlib.Tactic.Linarith

/-!
# Stationary control of endogenous recovery

The activity menu can be infinite. A maximizer exists by the recovery LP.
Its discounted Bellman operator is a contraction. Evaluate any stationary
dispatch with MEL's stochastic Bellman model on a singleton action set.
A greedy policy attains the fixed point and dominates every such dispatch.

A finer report can reproduce the old successor law even when different
dispatches move the plant to different operating states.
-/

@[expose] public section

namespace MathEconLibExamples.Recovery

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

noncomputable section

variable {I S J R K U V X Y : Type*} [Fintype I] [Fintype S] [Fintype U] [Fintype V]
  [Fintype X] [Fintype Y] (L : X → Menu I S J R K U V X Y) (β : ℝ≥0)

/-- The feasible actions at a state depend on its inventory and capacity. -/
abbrev Rule := (i : X) → (L i).data.Plan (L i).signal

/-- Freeze the dispatch, retaining its Markov transition law. -/
def operated (π : Rule L) : Model X Unit where
  menu := fun _ ↦ {()}
  available := fun _ ↦ ⟨(), by simp⟩
  reward := fun i _ ↦ -expectedBill (L i).data.plant.prior (L i).data.plant.cost
    (L i).signal (π i).val
  row := fun i _ ↦ (L i).row (π i)

/-- The singleton model evaluates precisely the chosen dispatch. -/
theorem operated_step (π : Rule L) (v : X → ℝ) (i : X) :
    bellman (operated L π) β v i = (L i).returnOf β v (π i) := by
  simp [bellman, operated, score, Menu.returnOf]

variable [Finite J] [Finite R] [Finite K]

/-- A simultaneous selection from the statewise recovery LPs. -/
def dispatch (v : X → ℝ) : Rule L := fun i ↦ ((L i).attains β v).choose

/-- The Bellman operator over continuous dispatch levels. -/
def update (v : X → ℝ) (i : X) : ℝ := (L i).returnOf β v (dispatch L β v i)

theorem return_le_update (v : X → ℝ) (i : X) (x : (L i).data.Plan (L i).signal) :
    (L i).returnOf β v x ≤ update L β v i :=
  ((L i).attains β v).choose_spec x

private theorem update_bound (v w : X → ℝ) (i : X) :
    update L β v i - update L β w i ≤ (β : ℝ) * ‖v - w‖ := by
  let x := dispatch L β v i
  have h := ((L i).row x).abs_expect_sub_le_of_forall v w (C := ‖v - w‖)
    (fun j ↦ by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - w) j)
  apply le_trans (sub_le_sub (le_refl ((L i).returnOf β v x)) (return_le_update L β w i x))
  unfold Menu.returnOf
  rw [add_sub_add_left_eq_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) β.coe_nonneg

/-- Arbitrarily many feasible continuous actions preserve the discount modulus. -/
theorem update_contracts (hβ : β < 1) : ContractingWith β (update L β) := by
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg
    (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have h := update_bound L β w v i
  rw [norm_sub_rev w v] at h
  exact ⟨by linarith, update_bound L β v w i⟩

/-- Discounted value with endogenous state transitions. -/
def worth (hβ : β < 1) : X → ℝ :=
  ContractingWith.fixedPoint (update L β) (update_contracts L β hβ)

theorem worth_fixed (hβ : β < 1) : update L β (worth L β hβ) = worth L β hβ :=
  (update_contracts L β hβ).fixedPoint_isFixedPt

/-- Any statewise lower certificate is dominated by the fixed point. -/
theorem le_worth (hβ : β < 1) (v : X → ℝ) (hv : ∀ i, v i ≤ update L β v i) :
    v ≤ worth L β hβ := by
  intro j
  let w := worth L β hβ
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun t ↦ v t - w t)
    ⟨j, Finset.mem_univ j⟩
  let x := dispatch L β v i
  have he := ((L i).row x).expect_mono (fun t ↦ v t - w t) (fun _ ↦ v i - w i)
    (fun t ↦ hi t (Finset.mem_univ t))
  rw [FinDist.expect_sub, FinDist.expect_const] at he
  have h₁ : v i ≤ (L i).returnOf β v x := hv i
  have h₂ : (L i).returnOf β w x ≤ w i :=
    (return_le_update L β w i x).trans (congrFun (worth_fixed L β hβ) i).le
  have h : (β : ℝ) < 1 := hβ
  have hm : v i - w i ≤ 0 := by
    by_contra! hp
    unfold Menu.returnOf at h₁ h₂
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_left he β.coe_nonneg,
      mul_lt_mul_of_pos_right h hp]
  exact sub_nonpos.mp ((hi j (Finset.mem_univ j)).trans hm)

/-- A stationary dispatch attains the optimum at every starting state. -/
theorem optimal_rule (hβ : β < 1) :
    let v := worth L β hβ
    valueFunction (operated L (dispatch L β v)) β hβ = v ∧
      ∀ π, valueFunction (operated L π) β hβ ≤ v := by
  intro v
  constructor
  · symm
    apply (contracts (operated L (dispatch L β v)) β hβ).fixedPoint_unique
    change bellman _ _ v = v
    funext i
    rw [operated_step]
    exact congrFun (worth_fixed L β hβ) i
  · intro π
    apply le_worth
    intro i
    let u := valueFunction (operated L π) β hβ
    have h : bellman (operated L π) β u i = u i := congrFun (fixed _ _ hβ) i
    rw [operated_step] at h
    exact h.ge.trans (return_le_update L β u i (π i))

variable (D : X → Routing I S J R K U V X)

/-- Reoptimization with a finer signal raises value even though the
optimizing rule may change the entire transition matrix. -/
theorem controlled_refinement (hβ : β < 1) :
    worth (fun i ↦ (D i).before) β hβ ≤ worth (fun i ↦ (D i).after) β hβ := by
  let B := fun i ↦ (D i).before
  let v := worth B β hβ
  apply le_worth
  intro i
  let x := dispatch B β v i
  have h : (D i).before.returnOf β v x = v i := congrFun (worth_fixed B β hβ) i
  exact h.ge.trans (((D i).simulate_return β v x).ge.trans
    (return_le_update (fun j ↦ (D j).after) β v i ((D i).simulate x)))

end

end MathEconLibExamples.Recovery
