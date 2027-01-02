/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.Existence
import Mathlib.Tactic.Linarith

/-!
# Payoff perturbation certificates for Nash equilibria

Approximate Nash equilibrium is expressed using the existing
`EquilibriumProblem.IsEquilibriumWith` comparison carrier. When nominal
and actual games share action spaces, an error band of width `u_i - l_i`
on player `i`'s payoffs raises their deviation tolerance by at most that
width. Constant changes in a player's payoff level thus incur no regret.
A uniform absolute payoff error `δ` gives the familiar sharp `2δ` bound.

The same band passes through the native finite independent mixed-payoff
operator. Combining this certificate with the existing finite mixed-Nash
existence theorem (via Kakutani) produces a nominal mixed equilibrium
with a rigorous deviation guarantee for the actual game.

These statements concern fixed common action sets and bounded payoff
errors, not strategy-distance stability, selection among equilibria,
or perturbations of feasible action sets.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.GameTheory.StrategicGame

variable {ι : Type*} {A : ι → Type*} [DecidableEq ι]

/-- Playerwise deviation tolerance in the native equilibrium-comparison API. -/
abbrev NashWithin (G : StrategicGame ι A ℝ) (ε : ι → ℝ) (a : ∀ i, A i) : Prop :=
  G.nashProblem.IsEquilibriumWith (fun i x y ↦ x ≤ y + ε i) a

/-- The native approximate comparison is exactly the unilateral payoff bound. -/
theorem nashWithin_iff (G : StrategicGame ι A ℝ) (ε : ι → ℝ) (a : ∀ i, A i) :
    G.NashWithin ε a ↔ ∀ i s, G.payoff i (Function.update a i s) ≤ G.payoff i a + ε i := by
  constructor
  · intro h i s
    exact h.deviation_le i _ ⟨s, rfl⟩
  · intro h
    refine ⟨trivial, ?_⟩
    rintro i t ⟨s, rfl⟩
    exact h i s

/-- Zero tolerance recovers the native Nash predicate. -/
theorem nashWithin_zero_iff (G : StrategicGame ι A ℝ) (a : ∀ i, A i) :
    G.NashWithin (fun _ ↦ 0) a ↔ G.IsNash a := by
  rw [nashWithin_iff, isNash_iff]
  simp

/-- Playerwise payoff-error oscillation, rather than its absolute level,
is the exact sufficient perturbation tariff. -/
theorem nashWithin_of_errorBand {G H : StrategicGame ι A ℝ}
    {ε l u : ι → ℝ} {a : ∀ i, A i} (hN : G.NashWithin ε a)
    (h : ∀ i b, l i ≤ H.payoff i b - G.payoff i b ∧ H.payoff i b - G.payoff i b ≤ u i) :
    H.NashWithin (fun i ↦ ε i + (u i - l i)) a := by
  rw [nashWithin_iff] at hN ⊢
  intro i s
  linarith only [hN i s, (h i a).1, (h i (Function.update a i s)).2]

/-- In particular a uniform absolute payoff perturbation costs at most
twice its magnitude added to the nominal tolerance. -/
theorem nashWithin_of_abs_error {G H : StrategicGame ι A ℝ}
    {ε : ι → ℝ} {δ : ℝ} {a : ∀ i, A i} (hN : G.NashWithin ε a)
    (h : ∀ i b, |H.payoff i b - G.payoff i b| ≤ δ) :
    H.NashWithin (fun i ↦ ε i + 2 * δ) a := by
  have hb := nashWithin_of_errorBand (G := G) (H := H)
    (l := fun _ ↦ -δ) (u := fun _ ↦ δ) hN (fun i b ↦ abs_le.mp (h i b))
  have he : (fun i ↦ ε i + (δ - -δ)) = fun i ↦ ε i + 2 * δ := by
    funext i
    linarith
  rwa [he] at hb

section Finite

variable [Fintype ι] [∀ i, Fintype (A i)]

/-- Native expected payoffs preserve the playerwise pure-payoff error band. -/
theorem finiteMixed_errorBand {G H : StrategicGame ι A ℝ} {l u : ι → ℝ}
    (h : ∀ i b, l i ≤ H.payoff i b - G.payoff i b ∧ H.payoff i b - G.payoff i b ≤ u i)
    (i : ι) (σ : FiniteMixedStrategy A) :
    l i ≤ H.finiteMixedExtension.payoff i σ - G.finiteMixedExtension.payoff i σ ∧
      H.finiteMixedExtension.payoff i σ - G.finiteMixedExtension.payoff i σ ≤ u i := by
  classical
  let d := FinDist.productD σ
  change l i ≤ d.expect (H.payoff i) - d.expect (G.payoff i) ∧
    d.expect (H.payoff i) - d.expect (G.payoff i) ≤ u i
  have hl := d.expect_mono (fun _ ↦ l i) (fun b ↦ H.payoff i b - G.payoff i b)
    (fun b ↦ (h i b).1)
  have hu := d.expect_mono (fun b ↦ H.payoff i b - G.payoff i b) (fun _ ↦ u i)
    (fun b ↦ (h i b).2)
  rw [FinDist.expect_const, FinDist.expect_sub] at hl hu
  exact ⟨hl, hu⟩

/-- All independent mixed deviations have the same error-width tariff,
even though the mixed action spaces themselves are infinite simplexes. -/
theorem finiteMixed_nashWithin_of_errorBand {G H : StrategicGame ι A ℝ}
    {ε l u : ι → ℝ} {σ : FiniteMixedStrategy A}
    (hN : G.finiteMixedExtension.NashWithin ε σ)
    (h : ∀ i b, l i ≤ H.payoff i b - G.payoff i b ∧ H.payoff i b - G.payoff i b ≤ u i) :
    H.finiteMixedExtension.NashWithin (fun i ↦ ε i + (u i - l i)) σ :=
  nashWithin_of_errorBand hN (finiteMixed_errorBand h)

/-- The absolute error version applies to approximate finite mixed Nash
without requiring a finite mixed-action grid. -/
theorem finiteMixed_nashWithin_of_abs_error {G H : StrategicGame ι A ℝ}
    {ε : ι → ℝ} {δ : ℝ} {σ : FiniteMixedStrategy A}
    (hN : G.finiteMixedExtension.NashWithin ε σ)
    (h : ∀ i b, |H.payoff i b - G.payoff i b| ≤ δ) :
    H.finiteMixedExtension.NashWithin (fun i ↦ ε i + 2 * δ) σ := by
  have hb := finiteMixed_nashWithin_of_errorBand (G := G) (H := H)
    (l := fun _ ↦ -δ) (u := fun _ ↦ δ) hN (fun i b ↦ abs_le.mp (h i b))
  have he : (fun i ↦ ε i + (δ - -δ)) = fun i ↦ ε i + 2 * δ := by
    funext i
    linarith
  rwa [he] at hb

/-- A native nominal mixed equilibrium exists and is simultaneously an
error-width approximate equilibrium of the actual game. -/
theorem exists_nominal_mixedNash_with_actual_band [∀ i, Nonempty (A i)]
    {G H : StrategicGame ι A ℝ} {l u : ι → ℝ}
    (h : ∀ i b, l i ≤ H.payoff i b - G.payoff i b ∧ H.payoff i b - G.payoff i b ≤ u i) :
    ∃ σ : FiniteMixedStrategy A, G.IsFiniteMixedNash σ ∧
      H.finiteMixedExtension.NashWithin (fun i ↦ u i - l i) σ := by
  obtain ⟨σ, hσ⟩ := G.exists_isFiniteMixedNash
  refine ⟨σ, hσ, ?_⟩
  have hz := (nashWithin_zero_iff G.finiteMixedExtension σ).2 hσ
  simpa using finiteMixed_nashWithin_of_errorBand hz h

/-- In particular, exact nominal equilibrium supplies a genuine actual
mixed equilibrium certificate at tolerance `2δ`. -/
theorem exists_nominal_mixedNash_with_actual_abs [∀ i, Nonempty (A i)]
    {G H : StrategicGame ι A ℝ} {δ : ℝ}
    (h : ∀ i b, |H.payoff i b - G.payoff i b| ≤ δ) :
    ∃ σ : FiniteMixedStrategy A, G.IsFiniteMixedNash σ ∧
      H.finiteMixedExtension.NashWithin (fun _ ↦ 2 * δ) σ := by
  obtain ⟨σ, hσ⟩ := G.exists_isFiniteMixedNash
  refine ⟨σ, hσ, ?_⟩
  have hz := (nashWithin_zero_iff G.finiteMixedExtension σ).2 hσ
  simpa using finiteMixed_nashWithin_of_abs_error hz h

end Finite

end MathEconLib.GameTheory.StrategicGame
