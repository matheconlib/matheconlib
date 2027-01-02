/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derivatives of finite-dimensional uniformly contractive fixed-point paths

A candidate affine path whose image has the proposed derivative approximates
the actual fixed-point path to first order. A uniform local contraction bound
controls the approximation error by its residual. The bound yields differentiability
of the fixed-point path.
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace MathEconLib.Examples.Econometrics.ContractivePath

variable {S : Type*} [Fintype S]

/-- A first-order consistent affine path determines the derivative of locally
uniformly contractive fixed points. -/
theorem hasDerivAt_fixedPoint
    {T : ℝ → (S → ℝ) → (S → ℝ)} {v : ℝ → S → ℝ} {dv : S → ℝ}
    {t : ℝ} {q : NNReal} (hq : q < 1)
    (hLip : ∀ᶠ s in 𝓝 t, LipschitzWith q (T s))
    (hfix : ∀ᶠ s in 𝓝 t, v s = T s (v s))
    (ha : ∀ i, HasDerivAt
      (fun s => T s (fun j => v t j + (s - t) * dv j) i) (dv i) t) :
    ∀ i, HasDerivAt (fun s => v s i) (dv i) t := by
  let a : ℝ → S → ℝ := fun s j => v t j + (s - t) * dv j
  have hat : a t = v t := by funext i; simp [a]
  have hbase : T t (a t) = v t := by rw [hat, ← hfix.self_of_nhds]
  have hr : (fun s => T s (a s) - a s) =o[𝓝 t] (fun s => s - t) := by
    apply isLittleO_pi.mpr
    intro i
    have hi := (ha i).isLittleO
    change (fun s => T s (a s) i - T t (a t) i - (s - t) • dv i)
      =o[𝓝 t] (fun s => s - t) at hi
    simpa only [hbase, Pi.sub_apply, a, smul_eq_mul, sub_add_eq_sub_sub] using hi
  have hp : 0 < 1 - (q : ℝ) := sub_pos.mpr (by exact_mod_cast hq)
  have he : (fun s => v s - a s) =O[𝓝 t] (fun s => T s (a s) - a s) := by
    apply IsBigO.of_bound (1 / (1 - (q : ℝ)))
    filter_upwards [hLip, hfix] with s hL hf
    have hd : dist (v s) (T s (a s)) ≤ (q : ℝ) * dist (v s) (a s) := by
      calc
        dist (v s) (T s (a s)) = dist (T s (v s)) (T s (a s)) := by rw [← hf]
        _ ≤ (q : ℝ) * dist (v s) (a s) := hL.dist_le_mul _ _
    have htri := dist_triangle (v s) (T s (a s)) (a s)
    simp only [dist_eq_norm] at hd htri
    calc
      ‖v s - a s‖ ≤ ‖T s (a s) - a s‖ / (1 - (q : ℝ)) := by
        apply (le_div_iff₀ hp).mpr
        nlinarith
      _ = 1 / (1 - (q : ℝ)) * ‖T s (a s) - a s‖ := by ring
  have herr := isLittleO_pi.mp (he.trans_isLittleO hr)
  intro i
  apply HasDerivAt.of_isLittleO
  simpa only [Pi.sub_apply, a, smul_eq_mul, sub_add_eq_sub_sub] using herr i

end MathEconLib.Examples.Econometrics.ContractivePath
