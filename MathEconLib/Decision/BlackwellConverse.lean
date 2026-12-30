/-
Copyright (c) 2026 FinanceLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FinanceLib contributors
-/
module

public import MathEconLib.Decision.Information
import MathEconLib.Probability.FinDist.ObservableMixture

/-!
# The finite Blackwell converse

Compare experiments at a fixed prior by testing signed payoffs with actions in the
second report alphabet. The observable-mixture support theorem produces one lottery
over deterministic remappings. Evaluating that lottery at each original report gives a
single garbling, valid simultaneously on every state in the support of the prior.

* David Blackwell (1953), [Equivalent Comparisons of Experiments](https://doi.org/10.1214/aoms/1177729032).
* Bertschinger and Rauh, [The Blackwell relation defines no lattice](https://arxiv.org/abs/1401.3146),
  Theorem 4, pp. 3–4. Here the fixed-prior conclusion only needs equality on its support.
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability

variable {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]
  (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)

private noncomputable def reportLaw (π : FinDist Θ) (Q : Θ → FinDist Z) (i : Z × Θ) : ℝ :=
  π.pmf i.2 * (Q i.2).pmf i.1

private theorem dot_reportLaw (w : Z × Θ → ℝ) :
    dotProduct w (reportLaw π Q) = rulePayoff π Q (fun z θ ↦ w (z, θ)) id := by
  rw [rulePayoff_eq_sum, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun θ _ ↦ mul_comm _ _

private theorem dot_remap [DecidableEq Z] (w : Z × Θ → ℝ) (g : Y → Z) :
    dotProduct w (reportLaw π (fun θ ↦ (P θ).finMixture (fun y ↦ FinDist.pure (g y)))) =
      rulePayoff π P (fun z θ ↦ w (z, θ)) g := by
  rw [dot_reportLaw]
  simp only [rulePayoff, FinDist.expect_finMixture, FinDist.expect_pure, id]

variable [Nonempty Z]

/-- At a fixed prior, dominance for every payoff on the second report alphabet is
equivalent to a garbling that reproduces the second experiment on all positive-mass states. -/
theorem decisionValue_le_iff_exists_garbling_on_support :
    (∀ u : Z → Θ → ℝ, decisionValue π Q u ≤ decisionValue π P u) ↔
      ∃ M : Y → FinDist Z, ∀ θ, 0 < π.pmf θ → (P θ).finMixture M = Q θ := by
  classical
  constructor
  · intro h
    let v (g : Y → Z) := reportLaw π (fun θ ↦ (P θ).finMixture (fun y ↦ FinDist.pure (g y)))
    have hm : FiniteMixture.IsMixture v (reportLaw π Q) := by
      apply (FiniteMixture.isMixture_iff_forall_exists_dot_ge _ _).mpr
      intro w
      let u : Z → Θ → ℝ := fun z θ ↦ w (z, θ)
      obtain ⟨g, hg⟩ := exists_rulePayoff_eq_decisionValue π P u
      refine ⟨g, ?_⟩
      unfold v
      rw [dot_reportLaw, dot_remap]
      exact (rulePayoff_le_decisionValue π Q u id).trans ((h u).trans_eq hg.symm)
    obtain ⟨μ, hμ⟩ := hm
    refine ⟨fun y ↦ μ.finMixture (fun g ↦ FinDist.pure (g y)), fun θ hθ ↦ ?_⟩
    apply FinDist.ext
    intro z
    apply mul_left_cancel₀ hθ.ne'
    refine Eq.trans ?_ (hμ (z, θ)).symm
    simp only [v, reportLaw, FinDist.finMixture_pmf, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ac_rfl
  · rintro ⟨M, hM⟩ u
    have he : decisionValue π Q u = decisionValue π (fun θ ↦ (P θ).finMixture M) u := by
      unfold decisionValue
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hs : signalPayoff π Q u z =
          signalPayoff π (fun θ ↦ (P θ).finMixture M) u z := by
        funext a
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rcases (π.nonneg θ).eq_or_lt with hθ | hθ
        · simp only [← hθ, zero_mul]
        · rw [← hM θ hθ]
      rw [hs]
    exact he.trans_le (decisionValue_garble_le π P u M)

/-- Finite Blackwell comparison at one full-support prior. The action type need only
be the alphabet of the experiment whose reports are to be reproduced. -/
theorem decisionValue_le_iff_exists_garbling (hπ : ∀ θ, 0 < π.pmf θ) :
    (∀ u : Z → Θ → ℝ, decisionValue π Q u ≤ decisionValue π P u) ↔
      ∃ M : Y → FinDist Z, ∀ θ, (P θ).finMixture M = Q θ := by
  simp only [decisionValue_le_iff_exists_garbling_on_support, hπ, true_implies]

end MathEconLib.Decision
