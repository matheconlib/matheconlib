/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module


import MathEconLibExamples.Econometrics.AR1Repurchase
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repurchase demand checks

A signed two-state example and worked flow comparative statics with a capped
AR(1) fit. The value function is constructed using the contraction theorem.
Two scalar readouts share the same adjoint matrix with different right-hand sides.
-/

set_option linter.privateModule false

noncomputable section

open Filter Topology
open scoped NNReal
open MathEconLib.Examples.Econometrics
open AR1Fit AR1Transition AR1Repurchase BellmanAdjoint RepurchaseBellman RepurchaseFixedPoint

namespace AR1RepurchaseCompatibility

-- This extrapolation row has absolute mass 2. Discounting by 2/5 still contracts.
example (f : ℝ) (x : Bool → ℝ) :
    ∃! v, v = step (2 / 5) f x (fun _ j => if j then 3 / 2 else -1 / 2) v := by
  apply existsUnique_fixedPoint _ _ _ _ (4 / 5) (by norm_num)
  intro i
  norm_num [Fintype.sum_bool]

-- The four-period path (0, 1, 0, 2) has raw slope -3/2.
private def lags (i : Fin 3) : ℝ := if i = 1 then 1 else 0
private def leads (i : Fin 3) : ℝ := if i = 0 then 1 else if i = 1 then 0 else 2

private theorem raw : slope lags leads = -3 / 2 := by
  norm_num [AR1Fit.slope, centeredCrossProduct, centeredSumSquares, mean, Fin.sum_univ_succ,
    lags, leads]

-- A strictly active cap freezes the slope even in a direction that moves the raw fit.
example : slopeDerivative lags leads (fun _ => 0) leads = -3 / 2 ∧
    clippedSlopeDerivative (19 / 20) lags leads (fun _ => 0) leads = 0 := by
  constructor
  · norm_num [slopeDerivative, crossProductDerivative, sumSquaresDerivative, centeredCrossProduct,
      centeredSumSquares, mean, Fin.sum_univ_succ, lags, leads]
  · norm_num [clippedSlopeDerivative, raw]

private def endpoint (_ _ : Unit) := ()
private def grid (_ : Unit) : ℝ := 0
private def flow (s : ℝ) := s - Real.log 2 / 2
private def P := kernel endpoint endpoint (fun _ => 1) (fun _ => 0) (19 / 20) lags leads grid

private theorem prob (i j : Unit) : P i j = 1 := by
  simp [P, kernel, transition, branch, endpoint]

private theorem rows (i : Unit) : ∑ j, |1 / 2 * P i j| ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
  norm_num [prob]

private theorem uniqueValue (s : ℝ) :
    ∃! v, v = step (1 / 2) (flow s) grid P v :=
  existsUnique_fixedPoint _ _ _ _ (1 / 2) (by norm_num) rows

private def value (s : ℝ) := (uniqueValue s).exists.choose

private theorem fixed (s : ℝ) : value s = step (1 / 2) (flow s) grid P (value s) :=
  (uniqueValue s).exists.choose_spec

private theorem at_zero : value 0 = fun _ => Real.log 2 := by
  apply (uniqueValue 0).unique (fixed 0)
  funext i
  have hk : keep (1 / 2) (flow 0) P (fun _ => Real.log 2) i = 0 := by
    simp [keep, expect, flow, prob]
    ring
  norm_num [step, grid, hk]

private theorem flow_adjoint (g : ℝ) :
    ∃ lam : Unit → ℝ,
      IsAdjoint (jacobian (1 / 2) (flow 0) grid P (value 0)) (fun _ => g) lam ∧
      lam () = 4 * g / 3 ∧
      HasDerivAt (fun s => g * value s ()) (2 * g / 3) 0 := by
  have hss : centeredSumSquares lags ≠ 0 := by
    norm_num [centeredSumSquares, mean, Fin.sum_univ_succ, lags]
  have hvar : 0 < residualVariance lags leads (clippedSlope (19 / 20) lags leads) := by
    norm_num [residualVariance, AR1Fit.residual, intercept, clippedSlope, raw, mean,
      Fin.sum_univ_succ, lags, leads]
  have hf : HasDerivAt flow 1 0 := (hasDerivAt_id' (0 : ℝ)).sub_const _
  have result := adjoint_of_fitted_path endpoint endpoint (fun _ => 1) (fun _ => 0)
    (lag := fun _ => lags) (lead := fun _ => leads) (dl := fun _ => 0) (dr := fun _ => 0)
    (x := fun _ => grid) (dx := fun _ => 0) (c := 19 / 20) (t := 0) (v := value)
    (fun i => hasDerivAt_const _ _) (fun i => hasDerivAt_const _ _) hss
    (by norm_num) (by norm_num [raw]) (by norm_num [raw]) hvar
    (fun i => hasDerivAt_const _ _) (by simp [endpoint]) (hasDerivAt_const _ (1 / 2)) hf
    (q := 1 / 2) (by norm_num) (Eventually.of_forall fun _ => rows)
    (Eventually.of_forall fixed) (fun _ => g) (hasDerivAt_const _ 0)
  obtain ⟨lam, ⟨ha, hd⟩, _⟩ := result
  have hk : keep (1 / 2) (flow 0) P (value 0) () = 0 := by
    simp [keep, flow, expect, prob, at_zero]
    ring
  have hr : retention (1 / 2) (flow 0) grid P (value 0) () = 1 / 2 := by
    norm_num [retention, hk, grid]
  have hl : lam () = 4 * g / 3 := by
    have h := ha ()
    change lam () = g + ∑ i, jacobian (1 / 2) (flow 0) grid P (value 0) i () * lam i at h
    simp only [Fintype.sum_unique, jacobian, hr, prob, mul_one] at h
    linarith
  have hzero (i j : Unit) :
      kernelDeriv endpoint endpoint (fun _ => 1) (fun _ => 0) (19 / 20) lags leads grid
        (fun _ => 0) (fun _ => 0) (fun _ => 0) i j = 0 := by
    simp [kernelDeriv, transitionDeriv, branchDeriv, endpoint]
  refine ⟨lam, ha, hl, ?_⟩
  change HasDerivAt (fun s => 0 + ∑ i, g * value s i)
    (0 + ∑ i, lam i * source (1 / 2) (flow 0) grid P (value 0) 0 1 (fun _ => 0)
      (kernelDeriv endpoint endpoint (fun _ => 1) (fun _ => 0) (19 / 20) lags leads grid
        (fun _ => 0) (fun _ => 0) (fun _ => 0)) i) 0 at hd
  norm_num [hl, source, hr, expect, hzero] at hd
  convert hd using 1
  ring

-- At equal buy and keep indices, a unit increase in the incumbent flow has
-- impact 1/2. Continuation amplifies it by 4/3, so the total derivative is 2/3.
example : HasDerivAt (fun s => value s ()) (2 / 3) 0 := by
  obtain ⟨_, _, _, hd⟩ := flow_adjoint 1
  simpa using hd

-- Two stage objectives L₁(s) = v(s) and L₂(s) = 2v(s) use the same fitted path.
-- Their adjoints solve the same matrix equation with RHS 1 and 2, respectively.
-- This checks algebraic reuse; a numerical factorization is not implemented here.
example :
    let J := jacobian (1 / 2) (flow 0) grid P (value 0)
    let A : Matrix Unit Unit ℝ := 1 - (Matrix.of J).transpose
    ∃ lam₁ lam₂ : Unit → ℝ,
      A.mulVec lam₁ = (fun _ => 1) ∧ A.mulVec lam₂ = (fun _ => 2) ∧
      lam₁ ≠ lam₂ ∧
      HasDerivAt (fun s => value s ()) (2 / 3) 0 ∧
      HasDerivAt (fun s => 2 * value s ()) (4 / 3) 0 := by
  dsimp only
  obtain ⟨lam₁, ha₁, hl₁, hd₁⟩ := flow_adjoint 1
  obtain ⟨lam₂, ha₂, hl₂, hd₂⟩ := flow_adjoint 2
  have equation (g : ℝ) (lam : Unit → ℝ)
      (ha : IsAdjoint (jacobian (1 / 2) (flow 0) grid P (value 0)) (fun _ => g) lam) :
      (1 - (Matrix.of (jacobian (1 / 2) (flow 0) grid P (value 0))).transpose).mulVec lam =
        (fun _ => g) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add, funext_iff]
    exact ha
  refine ⟨lam₁, lam₂, equation 1 lam₁ ha₁, equation 2 lam₂ ha₂, ?_, ?_, ?_⟩
  · intro heq
    have h := congrFun heq ()
    linarith
  · simpa using hd₁
  · norm_num at hd₂ ⊢
    exact hd₂

end AR1RepurchaseCompatibility
