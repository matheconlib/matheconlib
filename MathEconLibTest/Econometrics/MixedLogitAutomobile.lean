/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Choice.Stochastic.MixedLogit
import MathEconLibExamples.Econometrics.MixedLogitAutomobile
import MathEconLibExamples.Econometrics.MixedLogitCostExclusion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Five small checks for the automobile BLP guide

These examples apply the results used in `docs/automobile-blp/README.md` to exact inputs.
They run without the automobile data or the native estimator.
-/

open MathEconLib.Examples.Econometrics.MixedLogitAutomobile
open MathEconLib.Examples.Econometrics.MixedLogitCostExclusion

/-! ## Reuse a market across share evaluations

Take the two equally likely types in the utility recovery example. The sole inside product
has choice probabilities 2/3 and 6/7. Any reference utility and any two row shifts must
preserve its observed share of 16/21, including when the outside factors differ.
-/

open MathEconLibExamples.Choice.Stochastic.MixedLogit in
example (center : Unit → ℝ) (shift : Bool → ℝ) :
    share (fun _ => commonUtility true) center (fun i _ => tastes i true) shift
      (fun _ => 1 / 2) () = observedShares.pmf true := by
  change _ = (16 : ℝ) / 21
  rw [share_eq_mixedLogit]
  norm_num [Fintype.sum_bool, commonUtility, tastes, Real.exp_add,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]

/-! ## Profile out a moving coefficient

Fitting one intercept to 0 and 2t gives b(t) = t. The two residuals have opposite signs.
Even though the intercept moves with t, the derivative of the profiled sum of squares
is 4t. Both differentiability hypotheses are checked below.
-/

example (x : ℝ) : HasDerivAt (fun t : ℝ => (0 - t) ^ 2 + (2 * t - t) ^ 2) (4 * x) x := by
  have h := profile_derivative (fun (_ : Bool) (_ : Unit) => 1)
    (fun i t => if i then 2 * t else 0) (fun _ t => t)
    (fun i => if i then 2 else 0) (fun _ => 1) x
    (by
      intro i
      cases i
      · exact hasDerivAt_const x 0
      · simpa using (hasDerivAt_id' x).const_mul (2 : ℝ))
    (fun _ => hasDerivAt_id' x)
    (by intro k; simp)
  convert! h using 1
  · funext t
    simp
    ring
  · simp
    ring

/-! ## Reuse probabilities for pricing

One draw has slope-weight four and the only product has conditional share one half.
The diagonal is two and the Gram entry is one, so the price derivative block is one.
-/

example : (∑ _i : Unit, (4 : ℝ) * (1 / 2)) * 1 -
    (∑ _i : Unit, (Real.sqrt 4 * (1 / 2)) * (Real.sqrt 4 * (1 / 2))) = 1 := by
  have h := curvature_eq_diagonal_sub_gram (fun (_ _ : Unit) => 1 / 2)
    (fun _ => 4) (by intro i; norm_num) () ()
  norm_num at h ⊢
  exact h.symm

/-! ## Reverse a coupled derivative

In one dimension take A = 2, M = 3 and B = 5. The share and cost directions are
−2 and −1, the direct inputs are 4 and 7, and the objective partials are 2 and 6.
The adjoints 2 and 6 give the same derivative as the forward computation.
-/

open Matrix in
example : (2 : ℝ) * (-2) + 6 * (-1) = 2 * 7 - 6 * 4 := by
  let mat (x : ℝ) : Matrix Unit Unit ℝ := Matrix.of fun _ _ => x
  let vec (x : ℝ) : Unit → ℝ := fun _ => x
  have h := coupled_adjoint (mat 2) (mat 3) (mat 5) (vec (-2)) (vec (-1))
    (vec 4) (vec 7) (vec 2) (vec 6) (vec 2) (vec 6)
    (by ext; norm_num [mat, vec, mulVec, dotProduct])
    (by ext; norm_num [mat, vec, mulVec, dotProduct])
    (by ext; norm_num [mat, vec, mulVec, dotProduct])
    (by ext; norm_num [mat, vec, mulVec, dotProduct, Function.swap])
  simpa only [dotProduct, Fintype.sum_unique, vec] using h

/-! ## Test two price changes without specifying marginal cost

At price 3 the firm sells two units. At prices 7/3 and 7 it would sell three units and
one unit respectively. Each alternative raises revenue by one. With unit weights the
quantity changes cancel, so no constant real marginal cost rationalizes the original price.
-/

example : ¬ ∃ c : Unit → ℝ, Rationalizes Finset.univ Finset.univ
    (fun _ : Bool => 1) (fun d _ => if d then 1 else -1) c := by
  apply no_constant_costs_of_two_sided_dominance _ _ Finset.univ_nonempty _ _
    (fun _ => 1) 1
  · intro j _
    refine ⟨false, Finset.mem_univ _, ?_⟩
    cases j
    norm_num
  · intro j _
    refine ⟨true, Finset.mem_univ _, ?_⟩
    cases j
    norm_num
  · exact fun _ _ => zero_le_one
  · norm_num [Fintype.sum_bool]
