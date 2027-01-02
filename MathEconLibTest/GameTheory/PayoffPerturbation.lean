/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.PayoffPerturbation
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Sharp Nash payoff perturbation controls

In a one-player two-action game, the nominal gain is `ε` and the actual
payoff errors are oppositely signed, `-δ` and `+δ`. At the initial
action, actual deviation regret is exactly `ε + 2δ`. Independent mixed
actions do not remove this sharpness: the attaining deviation is a point
mass in the native simplex.
-/

@[expose] public noncomputable section

open MathEconLib.GameTheory MathEconLib.Probability StrategicGame

namespace MathEconLibTest.PayoffPerturbation

/-- Nominal two-action payoff. -/
def nominal (ε : ℝ) : StrategicGame Unit (fun _ ↦ Bool) ℝ :=
  ⟨fun _ a ↦ if a () then ε else 0⟩

/-- Actual payoff includes opposite errors. -/
def actual (ε δ : ℝ) : StrategicGame Unit (fun _ ↦ Bool) ℝ :=
  ⟨fun _ a ↦ if a () then ε + δ else -δ⟩

/-- Both payoff errors are within the uniform radius. -/
theorem error_radius (ε δ : ℝ) (hδ : 0 ≤ δ) :
    ∀ i b, |(actual ε δ).payoff i b - (nominal ε).payoff i b| ≤ δ := by
  intro i b
  cases hb : b () <;> simp [actual, nominal, hb, abs_of_nonneg hδ]

/-- The incumbent's nominal tolerance is exactly the intended `ε`. -/
theorem nominal_pure (ε : ℝ) (hε : 0 ≤ ε) :
    (nominal ε).NashWithin (fun _ ↦ ε) (fun _ ↦ false) := by
  rw [nashWithin_iff]
  intro i s
  cases i
  cases s <;> simp [nominal, hε]

/-- The actual deviation meets the perturbation bound with equality. -/
theorem sharp_pure (ε δ : ℝ) :
    (actual ε δ).payoff () (Function.update (fun _ ↦ false) () true) -
      (actual ε δ).payoff () (fun _ ↦ false) = ε + 2 * δ := by
  simp [actual]
  linarith

/-- The point-mass mixed incumbent. -/
def incumbent : FiniteMixedStrategy (fun _ : Unit ↦ Bool) :=
  fun _ ↦ FinDist.pure false

private theorem mixed_payoff_pure (G : StrategicGame Unit (fun _ ↦ Bool) ℝ) (b : Bool) :
    G.finiteExpectedPayoff () (fun _ ↦ FinDist.pure b) = G.payoff () (fun _ ↦ b) := by
  classical
  change (FinDist.productD (fun _ : Unit ↦ FinDist.pure b)).expect (G.payoff ()) = _
  rw [FinDist.productD_pure (fun _ : Unit ↦ b), FinDist.expect_pure]

/-- The explicit point mass is an approximate equilibrium against every
mixed-action deviation of the nominal game. -/
theorem nominal_mixed (ε : ℝ) (hε : 0 ≤ ε) :
    (nominal ε).finiteMixedExtension.NashWithin (fun _ ↦ ε) incumbent := by
  rw [nashWithin_iff]
  intro i τ
  cases i
  change (nominal ε).finiteExpectedPayoff () (Function.update incumbent () τ) ≤
    (nominal ε).finiteExpectedPayoff () incumbent + ε
  unfold incumbent
  rw [mixed_payoff_pure]
  classical
  let d := FinDist.productD (Function.update (fun _ : Unit ↦ FinDist.pure false) () τ)
  change d.expect ((nominal ε).payoff ()) ≤ (nominal ε).payoff () (fun _ ↦ false) + ε
  have ht := d.expect_mono ((nominal ε).payoff ()) (fun _ ↦ ε) (fun a ↦ by
    cases h : a () <;> simp [nominal, h, hε])
  rw [FinDist.expect_const] at ht
  simpa [nominal] using ht

/-- The sharp certificate and an attaining actual mixed-action deviation,
valid for every nonnegative pair of tolerances. -/
theorem sharp_mixed (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    (actual ε δ).finiteMixedExtension.NashWithin (fun _ ↦ ε + 2 * δ) incumbent ∧
      (actual ε δ).finiteExpectedPayoff ()
        (Function.update incumbent () (FinDist.pure true)) -
        (actual ε δ).finiteExpectedPayoff () incumbent = ε + 2 * δ := by
  refine ⟨finiteMixed_nashWithin_of_abs_error (nominal_mixed ε hε)
    (error_radius ε δ hδ), ?_⟩
  have hu : Function.update incumbent () (FinDist.pure true) =
      (fun _ : Unit ↦ FinDist.pure true) := by
    funext i
    cases i
    simp
  rw [hu]
  unfold incumbent
  rw [mixed_payoff_pure, mixed_payoff_pure]
  simpa [actual] using sharp_pure ε δ

end MathEconLibTest.PayoffPerturbation
