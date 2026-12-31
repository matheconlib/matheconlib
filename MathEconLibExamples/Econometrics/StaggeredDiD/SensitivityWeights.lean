/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityInference
import Mathlib.Tactic.Linarith

/-!
# Convex combinations of controls for one fixed comparison window

When each donor trend is restricted separately, every convex combination
inherits the corresponding weighted bound. Conversely the individual controls
are available as point masses. The implication holds pointwise for any choice
of weights on a fixed list. A restriction only on a fitted synthetic control
would be weaker. This module does not fit donor or time weights.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity

variable {C : Type*} [Fintype C] {θ : ℝ} {d δ : C → ℝ}

/-- All convex control combinations together have exactly the same content as
the individual restrictions when their tolerances are averaged as well. -/
theorem mem_band_iff_all_weights :
    θ ∈ band d δ ↔ ∀ w : FinDist C, |w.expect d - θ| ≤ w.expect δ := by
  classical
  constructor
  · intro h w
    have hlo := w.expect_mono (fun c ↦ θ - d c) δ
      (fun c ↦ (le_abs_self (θ - d c)).trans ((abs_sub_comm θ (d c)).le.trans (h c)))
    have hhi := w.expect_mono (fun c ↦ d c - θ) δ
      (fun c ↦ (le_abs_self _).trans (h c))
    rw [w.expect_sub (fun _ ↦ θ) d, FinDist.expect_const] at hlo
    rw [w.expect_sub d (fun _ ↦ θ), FinDist.expect_const] at hhi
    exact abs_le.mpr ⟨by linarith, hhi⟩
  · intro h c
    simpa only [FinDist.expect_pure] using h (FinDist.pure c)

/-- The same simultaneous event applies even when the donor mix is chosen
after seeing the sample. All individual trend restrictions remain in force.
The radius also uses the chosen weights on the same fixed control list. -/
theorem weighted_error_le {Ξ : Type*} {X r : C → Ξ → ℝ} (w : Ξ → FinDist C) (z : Ξ)
    (h : ∀ c, |X c z - d c| ≤ r c z) (hθ : θ ∈ band d δ) :
    |(w z).expect (fun c ↦ X c z) - θ| ≤ (w z).expect δ + (w z).expect (fun c ↦ r c z) := by
  rw [← FinDist.expect_add]
  exact mem_band_iff_all_weights.mp (sample_band_covers h δ hθ) (w z)

end MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity
