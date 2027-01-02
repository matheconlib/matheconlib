/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

import MathEconLib

/-!
# Public import for finite Bayes correlated equilibrium

Pin the exported interface and recover the finite Bayesian equilibrium test with original types
revealed and deterministic recommendations from a pure Bayesian strategy.
-/

open MathEconLib.GameTheory MathEconLib.Probability MathEconLib.GameTheory.BayesCorrelated

namespace MathEconLibTest.GameTheory.BayesCorrelated

variable {I Ω : Type*} {T A : I → Type*}
  [Fintype I] [DecidableEq I] [Fintype Ω] [∀ i, Fintype (T i)] [∀ i, Fintype (A i)]
  (G : Ω → StrategicGame I A ℝ) (ψ : FinDist Ω) (π : Ω → FinDist (∀ i, T i))
  (σ : Ω → (∀ i, T i) → FinDist (∀ i, A i))

example (i : I) (f : (j : I) → T j → A j → A j) :
    (responseGame G ψ π σ).payoff i f =
      ψ.expect fun ω ↦ (π ω).expect fun t ↦ (σ ω t).expect fun a ↦
        (G ω).payoff i (fun j ↦ f j (t j) (a j)) :=
  responseGame_payoff (G := G) (ψ := ψ) (π := π) (σ := σ) (i := i) (f := f)

example (ω : Ω) (t : (j : I) → T j) (a : (j : I) → A j) :
    exAnteLaw ψ π σ (ω, t, a) = ψ ω * π ω t * σ ω t a :=
  exAnteLaw_apply (ψ := ψ) (π := π) (σ := σ) ω t a

example : IsObedient G ψ π σ ↔ ∀ i s r b, 0 ≤ obedienceSlack G ψ π σ i s r b := Iff.rfl

example : IsObedient G ψ π σ ↔ (responseGame G ψ π σ).IsNash (fun _ _ r ↦ r) :=
  isObedient_iff_isNash_follow (G := G) (ψ := ψ) (π := π) (σ := σ)

example (i : I) (s : T i) (r b : A i)
    (h : observationMass ψ π σ i s r = 0) :
    obedienceSlack G ψ π σ i s r b = 0 :=
  obedienceSlack_eq_zero_of_observationMass_eq_zero (G := G) (ψ := ψ) (π := π) (σ := σ)
    i s r b h

example (i : I) (s : T i) (r b : A i)
    (h : 0 < observationMass ψ π σ i s r) :
    obedienceSlack G ψ π σ i s r b = observationMass ψ π σ i s r *
      (conditionalPayoff G ψ π σ i s r r h - conditionalPayoff G ψ π σ i s r b h) :=
  obedienceSlack_eq_observationMass_mul (G := G) (ψ := ψ) (π := π) (σ := σ) i s r b h

example (i : I) (s : T i) (r b : A i)
    (h : 0 < observationMass ψ π σ i s r) :
    0 ≤ obedienceSlack G ψ π σ i s r b ↔
      conditionalPayoff G ψ π σ i s r b h ≤ conditionalPayoff G ψ π σ i s r r h :=
  obedienceSlack_nonneg_iff_conditionalPayoff_le (G := G) (ψ := ψ) (π := π) (σ := σ)
    i s r b h

example : IsObedient G ψ π σ ↔ ∀ i (d : T i → A i → A i),
    (responseGame G ψ π σ).payoff i (Function.update (fun _ _ r ↦ r) i d) ≤
      (responseGame G ψ π σ).payoff i (fun _ _ r ↦ r) :=
  (isObedient_iff_isNash_follow ..).trans (StrategicGame.isNash_iff ..)

section BayesianGame

variable [∀ i, DecidableEq (T i)] [∀ i, DecidableEq (A i)]
  (B : BayesianGame I T A ℝ) (p : FinDist (∀ i, T i)) (s : B.PureStrategy)

example : IsObedient B.strategicGameAt p (fun θ ↦ FinDist.pure θ)
    (fun θ _ ↦ FinDist.pure (B.actionProfile s θ)) ↔ B.IsBNEFin p s := by
  let induced (f : (j : I) → T j → A j → A j) : B.PureStrategy := fun j t ↦ f j t (s j t)
  have payoff (i : I) (f : (j : I) → T j → A j → A j) :
      (responseGame B.strategicGameAt p (fun θ ↦ FinDist.pure θ)
        (fun θ _ ↦ FinDist.pure (B.actionProfile s θ))).payoff i f = B.exAntePayoffFin p i
          (induced f) := by
    simp [responseGame_payoff, FinDist.expect_pure, BayesianGame.exAntePayoffFin,
      BayesianGame.actionProfile, induced]
    rfl
  have deviation (i : I) (d : T i → A i → A i) :
      induced (Function.update (fun _ _ r ↦ r) i d) =
        Function.update s i (fun t ↦ d t (s i t)) := by
    funext j
    simpa [induced] using
      Function.apply_update (fun j (f : T j → A j → A j) (t : T j) ↦ f t (s j t))
        (fun j (_ : T j) (r : A j) ↦ r) i d j
  rw [isObedient_iff_isNash_follow, StrategicGame.isNash_iff, B.isBNEFin_iff_exAntePayoff_update_le]
  simp_rw [payoff, deviation]
  constructor
  · exact fun h i g ↦ h i (fun t _ ↦ g t)
  · exact fun h i f ↦ h i (fun t ↦ f t (s i t))

end BayesianGame

end MathEconLibTest.GameTheory.BayesCorrelated
