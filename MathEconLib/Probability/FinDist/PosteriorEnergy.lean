/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.ConditionalProjection
public import MathEconLib.Probability.FinDist.Garbling

/-!
# Quadratic information loss under stochastic reporting

Draw a fine signal and send it through a finite channel. At each positive report the
coarse posterior is the conditional average of the fine posterior. The loss in expected
truthful quadratic reward is the expected squared change across all state probabilities.
It vanishes precisely when every positive joint pair has the same posterior.

This is the fixed-prior criterion proposed by Sven Hardy Benson in #1833. It uses
the posterior averaging result there and the scalar prediction identity of #2159.
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability.FinDist

variable {Ω S Z : Type*} [Fintype Ω] [Fintype S] [Fintype Z] [DecidableEq Z]

/-- Expected sum of squared posterior probabilities, the truthful quadratic reward. -/
def posteriorEnergy (d : FinDist S) (μ : S → FinDist Ω) : ℝ :=
  ∑ ω, d.expect (fun s ↦ (μ s).pmf ω ^ 2)

/-- The posterior of an actual garbled experiment is a report mean in each coordinate. -/
theorem isFiberMean_posterior_garble (prior : FinDist Ω) (π : Ω → FinDist S)
    (K : S → FinDist Z) (μ : S → FinDist Ω) (ν : Z → FinDist Ω)
    (hμ : ∀ s (h : 0 < (signalLaw prior π).pmf s), μ s = posterior prior π s h)
    (hν : ∀ z (h : 0 < (signalLaw prior (fun ω ↦ finMixture (π ω) K)).pmf z),
      ν z = posterior prior (fun ω ↦ finMixture (π ω) K) z h) (ω : Ω) :
    (jointLaw (signalLaw prior π) K).IsFiberMean Prod.snd
      (fun x ↦ (μ x.1).pmf ω) (fun z ↦ (ν z).pmf ω) := by
  intro z hp
  have hz := hp
  rw [probEvent_jointLaw_snd, ← signalLaw_garble] at hz
  dsimp only
  rw [hν z hz, posterior_garble prior π K μ hμ z hz]
  exact (expect_posterior (signalLaw prior π) K z
    (by rw [← signalLaw_garble]; exact hz) hp (fun s ↦ (μ s).pmf ω)).symm

omit [DecidableEq Z] in
private theorem expect_joint_fst (d : FinDist S) (K : S → FinDist Z) (f : S → ℝ) :
    (jointLaw d K).expect (fun x ↦ f x.1) = d.expect f := by
  simp only [expect_eq_sum, Fintype.sum_prod_type, jointLaw_pmf, smul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum, sum_one, mul_one]

omit [DecidableEq Z] in
private theorem expect_joint_snd (d : FinDist S) (K : S → FinDist Z) (f : Z → ℝ) :
    (jointLaw d K).expect (fun x ↦ f x.2) = (signalLaw d K).expect f := by
  simp only [expect_eq_sum, Fintype.sum_prod_type, jointLaw_pmf, signalLaw_pmf,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_comm

/-- The quadratic reward drop is the expected squared posterior change. -/
theorem posteriorEnergy_sub_eq (d : FinDist S) (K : S → FinDist Z)
    (μ : S → FinDist Ω) (ν : Z → FinDist Ω)
    (h : ∀ ω, (jointLaw d K).IsFiberMean Prod.snd
      (fun x ↦ (μ x.1).pmf ω) (fun z ↦ (ν z).pmf ω)) :
    posteriorEnergy d μ - posteriorEnergy (signalLaw d K) ν =
      ∑ ω, (jointLaw d K).expect (fun x ↦ ((μ x.1).pmf ω - (ν x.2).pmf ω) ^ 2) := by
  rw [posteriorEnergy, posteriorEnergy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [← expect_joint_fst d K, ← expect_joint_snd d K]
  simpa only [sq] using (h ω).expect_residual_mul_residual (h ω)

/-- Equality of rewards is equivalent to agreement on positive joint pairs. -/
theorem posteriorEnergy_eq_iff (d : FinDist S) (K : S → FinDist Z)
    (μ : S → FinDist Ω) (ν : Z → FinDist Ω)
    (h : ∀ ω, (jointLaw d K).IsFiberMean Prod.snd
      (fun x ↦ (μ x.1).pmf ω) (fun z ↦ (ν z).pmf ω)) :
    posteriorEnergy d μ = posteriorEnergy (signalLaw d K) ν ↔
      ∀ x : S × Z, 0 < (jointLaw d K).pmf x → μ x.1 = ν x.2 := by
  rw [← sub_eq_zero, posteriorEnergy_sub_eq d K μ ν h,
    Finset.sum_eq_zero_iff_of_nonneg (fun ω _ ↦ expect_nonneg _ _ fun _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, expect_sq_sub_eq_zero_iff]
  exact ⟨fun he x hx ↦ FinDist.ext _ _ fun ω ↦ he ω x hx,
    fun he ω x hx ↦ congrArg (fun p : FinDist Ω ↦ p.pmf ω) (he x hx)⟩

end MathEconLib.Probability.FinDist
