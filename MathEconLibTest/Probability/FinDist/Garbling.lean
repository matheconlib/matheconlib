/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

import MathEconLib
import MathEconLibExamples.GameTheory.ProsecutorJudge
import Mathlib.Tactic.NormNum

/-!
# Tests for posterior averaging

Check that an unused fine label can carry an arbitrary belief. Then garble the prosecutor's
signal with another copy of the same channel. Both fine labels can produce the coarse report
`true`, so its posterior uses both fine posteriors with nontrivial conditional weights.
-/

open MathEconLib.Probability MathEconLib.Probability.FinDist

namespace MathEconLibTest.Probability.FinDist.Garbling

-- The joint-mass identity is available even for a report outside the support.
example {Ω S Z : Type*} [Fintype Ω] [Fintype S] [Fintype Z]
    (p : FinDist Ω) (π : Ω → FinDist S) (K : S → FinDist Z) (μ : S → FinDist Ω)
    (hμ : ∀ s (h : 0 < (signalLaw p π).pmf s), μ s = posterior p π s h)
    (ω : Ω) (z : Z) (hz : (signalLaw p (fun x ↦ finMixture (π x) K)).pmf z = 0) :
    ∑ s, (jointLaw (signalLaw p π) K).pmf (s, z) * (μ s).pmf ω = 0 := by
  rw [← jointLaw_garble p π K μ hμ ω z, jointLaw_pmf]
  exact prior_mul_eq_zero_of_signalLaw_eq_zero hz ω

-- Only the fine label true is sent, so ν is arbitrary.
example {Ω Z : Type*} [Fintype Ω] [Fintype Z] (p ν : FinDist Ω) (K : Bool → FinDist Z)
    (z : Z) (hz : 0 < (signalLaw p (fun _ ↦ finMixture (FinDist.pure true) K)).pmf z) :
    IsSplitting (posterior p (fun _ ↦ finMixture (FinDist.pure true) K) z hz)
      (posterior (signalLaw p (fun _ ↦ FinDist.pure true)) K z
        (by rw [← signalLaw_garble]; exact hz)) (fun s ↦ if s then p else ν) := by
  have law : signalLaw p (fun _ ↦ FinDist.pure true) = FinDist.pure true :=
    finMixture_const p _
  refine isSplitting_posterior_garble p (fun _ ↦ FinDist.pure true) K _ ?_ z hz
  intro s h
  cases s
  · rw [law, FinDist.pure_pmf_of_ne (by decide)] at h
    exact absurd h (lt_irrefl 0)
  · apply FinDist.ext
    intro ω
    rw [ite_eq_left (show true = true from rfl), posterior_pmf, law, FinDist.pure_pmf_self,
      mul_one, div_one]

open MathEconLibExamples.GameTheory.ProsecutorJudge

-- The garbled report has probability 27/35. Its weight on the fine conviction report
-- is (3/5)/(27/35) = 7/9, so posterior guilt falls from 1/2 to 7/18.
example : ∃ h : 0 < (signalLaw prior (fun ω ↦ finMixture (kgSignal ω) kgSignal)).pmf true,
    (posterior prior (fun ω ↦ finMixture (kgSignal ω) kgSignal) true h).pmf true = 7 / 18 := by
  have pos (s : Bool) : 0 < (signalLaw prior kgSignal).pmf s := by
    cases s
    · rw [signalLaw_kgSignal_false]
      norm_num
    · rw [signalLaw_kgSignal_true]
      norm_num
  let μ := fun s ↦ posterior prior kgSignal s (pos s)
  have mt : (μ true).pmf true = 1 / 2 := posterior_kgSignal_true (pos true) true
  have mf : (μ false).pmf true = 0 := posterior_kgSignal_false (pos false) true
  have kt : (kgSignal true).pmf true = 1 := FinDist.pure_pmf_self true
  have kf : (kgSignal false).pmf true = 3 / 7 := rfl
  have mass : (signalLaw (signalLaw prior kgSignal) kgSignal).pmf true = 27 / 35 := by
    rw [signalLaw_pmf, Fintype.sum_bool, signalLaw_kgSignal_true, signalLaw_kgSignal_false, kt, kf]
    norm_num
  have hz : 0 < (signalLaw prior (fun ω ↦ finMixture (kgSignal ω) kgSignal)).pmf true := by
    rw [signalLaw_garble, mass]
    norm_num
  refine ⟨hz, ?_⟩
  rw [posterior_garble prior kgSignal kgSignal μ (fun _ _ ↦ rfl) true hz, finMixture_pmf,
    Fintype.sum_bool, mt, mf, mul_zero, add_zero, posterior_pmf, mass, signalLaw_kgSignal_true, kt]
  norm_num

end MathEconLibTest.Probability.FinDist.Garbling
