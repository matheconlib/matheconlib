/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.SolutionConcept
public import MathEconLibExamples.Econometrics.QuantalPricing.Game
public import MathEconLibExamples.Econometrics.QuantalPricing.Variational

/-!
# Quantal response as entropy-regularized strategic optimization

An own action in the unified game is a lottery. Its value is expected utility
against independent opponents plus entropy. Positive noise recovers precisely
the simultaneous logit fixed-point condition. Zero noise recovers the mixed
Nash inequalities, while a weighted interaction bound ensures a unique
positive-noise equilibrium.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Examples.Econometrics.QuantalPricing.Strategic

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
  [∀ i, Fintype (A i)]

/-- Independent finite games with entropy-regularized lottery choices. -/
def quantal (π : I → (∀ i, A i) → ℝ) (τ : I → ℝ) :
    Game I (QuantalPricing.Profile A) (fun i ↦ A i → ℝ) where
  current p := p
  feasible _ _ q := QuantalPricing.Simplex q
  value p i q := QuantalPricing.entropicValue (τ i)
    (fun a ↦ QuantalPricing.mean p (QuantalPricing.deviations π i a)) q

variable [∀ i, Nonempty (A i)]

/-- Entropy-regularized equilibrium is exactly the simultaneous logit fixed point. -/
theorem quantal_iff (π : I → (∀ i, A i) → ℝ) {τ : I → ℝ}
    (ht : ∀ i, 0 < τ i) (p : QuantalPricing.Profile A) :
    (quantal π τ).Equilibrium p ↔ QuantalPricing.reply (QuantalPricing.deviations π) τ p = p := by
  constructor
  · intro h
    funext i
    exact ((QuantalPricing.entropic_best_iff (ht i) _ (p i)).mp (h i)).symm
  · intro h i
    exact (QuantalPricing.entropic_best_iff (ht i) _ (p i)).mpr (congrFun h i).symm

omit [∀ i, Nonempty (A i)] in
/-- With zero noise, equilibrium is precisely feasibility and all pure-deviation
mixed Nash inequalities against independent opponents. -/
theorem quantal_zero_iff (π : I → (∀ i, A i) → ℝ) (p : QuantalPricing.Profile A) :
    (quantal π 0).Equilibrium p ↔
      (∀ i, QuantalPricing.Simplex (p i)) ∧
        ∀ i a, QuantalPricing.mean p (QuantalPricing.deviations π i a) ≤
          ∑ b, p i b * QuantalPricing.mean p (QuantalPricing.deviations π i b) := by
  constructor
  · intro h
    have hh (i : I) := (QuantalPricing.entropic_zero_best_iff
      (fun a ↦ QuantalPricing.mean p (QuantalPricing.deviations π i a)) (p i)).mp (h i)
    refine ⟨fun i ↦ (hh i).1, ?_⟩
    intro i a
    simpa [QuantalPricing.entropicValue] using (hh i).2 a
  · rintro ⟨hp, hb⟩ i
    apply (QuantalPricing.entropic_zero_best_iff
      (fun a ↦ QuantalPricing.mean p (QuantalPricing.deviations π i a)) (p i)).mpr
    exact ⟨hp i, fun a ↦ by simpa [QuantalPricing.entropicValue] using hb i a⟩

/-- A weighted pure-payoff interaction bound gives a unique equilibrium of the
entropy-regularized game, with the same noise threshold as the logit map. -/
theorem existsUnique_quantal [Nonempty I] (π : I → (∀ i, A i) → ℝ)
    {τ w : I → ℝ} {C : I → I → ℝ}
    (ht : ∀ i, 0 < τ i) (hw : ∀ i, 0 < w i) (hc : ∀ i j, 0 ≤ C i j)
    (hC : ∀ i a b, QuantalPricing.BoundedDiff
      (fun x ↦ QuantalPricing.deviations π i a x - QuantalPricing.deviations π i b x) (C i))
    (hsmall : ∀ i, ∑ j, C i j * w j < 4 * τ i * w i) :
    ∃! p, (quantal π τ).Equilibrium p := by
  obtain ⟨p, hp, hu⟩ := QuantalPricing.existsUnique_reply ht hw hc hC hsmall
  refine ⟨p, (quantal_iff π ht p).mpr hp, ?_⟩
  intro q hq
  exact hu q ((quantal_iff π ht q).mp hq)

end MathEconLib.Examples.Econometrics.QuantalPricing.Strategic
