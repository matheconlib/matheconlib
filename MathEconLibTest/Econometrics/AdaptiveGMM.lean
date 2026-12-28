/-
Copyright (c) 2026 Mirlind Mustafa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mirlind Mustafa
-/
module

import MathEconLibExamples.Econometrics.AdaptiveGMM

/-!
# Checks for stage changes in GMM

Two stages can share one derivative oracle. The scalar examples distinguish the
pointwise product rule from objective curvature and show how the residual term
can supply all the curvature when the Gauss–Newton term vanishes.
-/

set_option linter.privateModule false

open MathEconLib.Examples.Econometrics.AdaptiveGMM

example (m : Fin 3 → ℝ → ℝ) (d : Fin 3 → ℝ) (t : ℝ)
    (hm : ∀ i, HasDerivAt (m i) (d i) t) (R S : Fin 2 → Fin 3 → ℝ) :
    ∀ A ∈ ({R, S} : Set (Fin 2 → Fin 3 → ℝ)),
      HasDerivAt (fun x => ∑ k, (∑ i, A k i * m i x) ^ 2 / 2)
        (∑ k, (∑ i, A k i * m i t) * (∑ i, A k i * d i)) t :=
  fun A _ => score A m d t hm

-- For r = 1 and v(x) = x, v agrees with r' only at zero. The product has
-- derivative one there, while the constant objective has second derivative zero.
example :
    HasDerivAt (fun x : ℝ => 1 * x) 1 0 ∧
    HasDerivAt (deriv fun _ : ℝ => (1 : ℝ) ^ 2 / 2) 0 0 := by
  constructor
  · simpa using score_curvature (fun (_ : Unit) _ => 1) (fun _ x => x) (fun _ => 1) 0
      (fun _ => hasDerivAt_const 0 (1 : ℝ)) (fun _ => hasDerivAt_id' 0)
  · have h : (deriv fun _ : ℝ => (1 : ℝ) ^ 2 / 2) = fun _ => (0 : ℝ) :=
      funext fun x => deriv_const x _
    rw [h]
    exact hasDerivAt_const 0 0

-- For r(x) = 1 + x² / 2 the slope at zero vanishes, but r(0) r''(0) = 1.
example : HasDerivAt (deriv fun x : ℝ => (1 + x ^ 2 / 2) ^ 2 / 2) 1 0 := by
  have hr (x : ℝ) : HasDerivAt (fun y : ℝ => 1 + y ^ 2 / 2) x x := by
    convert (((hasDerivAt_id' x).fun_pow 2).div_const 2).const_add (1 : ℝ) using 1
    ring
  simpa using objective_curvature (fun (_ : Unit) x => 1 + x ^ 2 / 2)
    (fun _ x => x) (fun _ => 1) 0
    (fun _ => Filter.Eventually.of_forall hr) (fun _ => hasDerivAt_id' 0)

example (q : ℝ → ℝ) (hq : ∀ v, v ≠ 0 → 0 < q v) (P : ℝ → ℝ)
    (hi : Function.Injective P) (h0 : P 0 = 0) (u s : ℝ) (hu : u ≠ 0)
    (h : s + q (P u) / 2 ≤ 0) : s < 0 :=
  descent (transfer q P hq hi h0 u hu) h

-- A zero Gauss–Newton form works for every allowed weight, including w = 0.
example (b : ℝ → ℝ) (hb : ∀ v, v ≠ 0 → 0 < b v) (u s w : ℝ) (hu : u ≠ 0)
    (hw : 0 ≤ w) (hw' : w < 1) (h : s + (1 - w) * b u / 2 ≤ 0) : s < 0 := by
  refine blended_descent (fun _ => 0) b id (fun _ _ => le_rfl) hb
    Function.injective_id rfl u hu hw hw' ?_
  simpa using h
