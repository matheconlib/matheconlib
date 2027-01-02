/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-! # Public statements for PosteriorCompression -/

open MathEconLib.Probability MathEconLib.Probability.FinDist
open scoped Classical

variable {Ω S Z : Type*} [Fintype Ω] [Fintype S] [Fintype Z] [DecidableEq Z]

example (d : FinDist S) (K : S → FinDist Z)
    (μ : S → FinDist Ω) (ν : Z → FinDist Ω)
    (h : ∀ ω, (jointLaw d K).IsFiberMean Prod.snd
      (fun x ↦ (μ x.1).pmf ω) (fun z ↦ (ν z).pmf ω))
    (he : posteriorEnergy d μ = posteriorEnergy (signalLaw d K) ν) :
    (d.support.image μ).card ≤ (signalLaw d K).support.card :=
  posterior_count_le d K μ ν h he

example (d : FinDist S) (μ : S → FinDist Ω) :
    ∃ tag : S → ↥(d.support.image μ),
      (∀ ω, (jointLaw d (fun s ↦ FinDist.pure (tag s))).IsFiberMean Prod.snd
        (fun x ↦ (μ x.1).pmf ω) (fun z ↦ z.val.pmf ω)) ∧
      posteriorEnergy d μ =
        posteriorEnergy (signalLaw d (fun s ↦ FinDist.pure (tag s))) Subtype.val ∧
      (signalLaw d (fun s ↦ FinDist.pure (tag s))).support.card = (d.support.image μ).card :=
  exists_posterior_compression d μ

-- The first two reports agree, the third is distinct, and the fourth is null.
-- Its posterior can be arbitrary without raising the minimum above two.
example (d : FinDist (Fin 4)) (μ : Fin 4 → FinDist Ω)
    (hs : d.support = {0, 1, 2}) (h01 : μ 0 = μ 1) (h12 : μ 1 ≠ μ 2) :
    ∃ tag : Fin 4 → ↥(d.support.image μ),
      posteriorEnergy d μ =
        posteriorEnergy (signalLaw d (fun s ↦ FinDist.pure (tag s))) Subtype.val ∧
      (signalLaw d (fun s ↦ FinDist.pure (tag s))).support.card = 2 := by
  obtain ⟨tag, _, he, hc⟩ := exists_posterior_compression d μ
  refine ⟨tag, he, hc.trans ?_⟩
  simp [hs, h01, h12]
