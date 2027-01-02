/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-! # Public statements for PosteriorEnergy -/

open MathEconLib.Probability MathEconLib.Probability.FinDist
open scoped Classical

variable {Ω S Z : Type*} [Fintype Ω] [Fintype S] [Fintype Z] [DecidableEq Z]

example (prior : FinDist Ω) (π : Ω → FinDist S)
    (K : S → FinDist Z) (μ : S → FinDist Ω) (ν : Z → FinDist Ω)
    (hμ : ∀ s (h : 0 < (signalLaw prior π).pmf s), μ s = posterior prior π s h)
    (hν : ∀ z (h : 0 < (signalLaw prior (fun ω ↦ finMixture (π ω) K)).pmf z),
      ν z = posterior prior (fun ω ↦ finMixture (π ω) K) z h) (ω : Ω) :
    (jointLaw (signalLaw prior π) K).IsFiberMean Prod.snd
      (fun x ↦ (μ x.1).pmf ω) (fun z ↦ (ν z).pmf ω) :=
  isFiberMean_posterior_garble prior π K μ ν hμ hν ω

example (d : FinDist S) (K : S → FinDist Z)
    (μ : S → FinDist Ω) (ν : Z → FinDist Ω)
    (h : ∀ ω, (jointLaw d K).IsFiberMean Prod.snd
      (fun x ↦ (μ x.1).pmf ω) (fun z ↦ (ν z).pmf ω)) :
    posteriorEnergy d μ - posteriorEnergy (signalLaw d K) ν =
      ∑ ω, (jointLaw d K).expect (fun x ↦ ((μ x.1).pmf ω - (ν x.2).pmf ω) ^ 2) :=
  posteriorEnergy_sub_eq d K μ ν h

example (d : FinDist S) (K : S → FinDist Z)
    (μ : S → FinDist Ω) (ν : Z → FinDist Ω)
    (h : ∀ ω, (jointLaw d K).IsFiberMean Prod.snd
      (fun x ↦ (μ x.1).pmf ω) (fun z ↦ (ν z).pmf ω)) :
    posteriorEnergy d μ = posteriorEnergy (signalLaw d K) ν ↔
      ∀ x : S × Z, 0 < (jointLaw d K).pmf x → μ x.1 = ν x.2 :=
  posteriorEnergy_eq_iff d K μ ν h
