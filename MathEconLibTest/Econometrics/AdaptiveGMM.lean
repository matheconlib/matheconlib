/-
Copyright (c) 2026 Mirlind Mustafa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mirlind Mustafa
-/
module

import MathEconLibExamples.Econometrics.AdaptiveGMM

/-!
# Checks for stage changes in GMM

Two stages can share one derivative oracle. A scalar nonlinear residual also shows
why the Gauss–Newton term alone can miss curvature away from an exact fit.
-/

set_option linter.privateModule false

open MathEconLib.Examples.Econometrics.AdaptiveGMM

example (m : Fin 3 → ℝ → ℝ) (d : Fin 3 → ℝ) (t : ℝ)
    (hm : ∀ i, HasDerivAt (m i) (d i) t) (R S : Fin 2 → Fin 3 → ℝ) :
    ∀ A ∈ ({R, S} : Set (Fin 2 → Fin 3 → ℝ)),
      HasDerivAt (fun x => ∑ k, (∑ i, A k i * m i x) ^ 2 / 2)
        (∑ k, (∑ i, A k i * m i t) * (∑ i, A k i * d i)) t :=
  fun A _ => score A m d t hm

example (r v : Unit → ℝ → ℝ) (t : ℝ) (hr : ∀ k, HasDerivAt (r k) (v k t) t)
    (hv : ∀ k, HasDerivAt (v k) 1 t) (h : r () t = 1) (hz : v () t = 0) :
    HasDerivAt (fun x => r () x * v () x) 1 t := by
  simpa [h, hz] using score_curvature r v (fun _ => 1) t hr hv

example (q : ℝ → ℝ) (hq : ∀ v, v ≠ 0 → 0 < q v) (P : ℝ → ℝ)
    (hi : Function.Injective P) (h0 : P 0 = 0) (u s : ℝ) (hu : u ≠ 0)
    (h : s + q (P u) / 2 ≤ 0) : s < 0 :=
  descent (transfer q P hq hi h0 u hu) h
