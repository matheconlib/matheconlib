/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism
public import MathEconLibExamples.Mechanism.DeterministicICTransport
public import MathEconLibExamples.Mechanism.PriorityOptOut

/-!
# Public deterministic transport and private-values contracts

Pin the approved comparison-taking mechanism APIs through the public umbrella. Consume the one
matching development for the indirect/private-values and report-restriction boundaries, and its
direct truthful client for constructive transport/reflection. Reuse the merged ordinal priority
client as a second positive application of the direct private-values converse.
-/

@[expose] public section

namespace MathEconLib.Tests.Mechanism.DeterministicICTransport

open MathEconLib MathEconLib.Mechanism MathEconLib.GameTheory

section Pins

variable {I : Type*} {T A B : I → Type*} {O : Type*} [DecidableEq I]

example (M : Mechanism I A O)
    (R : I → Profile T → (O × (I → ℝ)) → (O × (I → ℝ)) → Prop)
    (κ : (i : I) → B i → A i) (σA : (i : I) → T i → A i) (σB : (i : I) → T i → B i)
    (hσ : ∀ i t, κ i (σB i t) = σA i t) (h : M.IsDSICWith R σA) :
    (M.comap κ).IsDSICWith R σB := h.comap κ hσ

example (M : Mechanism I A O)
    (R : I → Profile T → (O × (I → ℝ)) → (O × (I → ℝ)) → Prop)
    (κ : (i : I) → B i → A i) (σA : (i : I) → T i → A i) (σB : (i : I) → T i → B i)
    (hσ : ∀ i t, κ i (σB i t) = σA i t) (h : M.IsExPostICWith R σA) :
    (M.comap κ).IsExPostICWith R σB := h.comap κ hσ

example (M : Mechanism I A O)
    (R : I → Profile T → (O × (I → ℝ)) → (O × (I → ℝ)) → Prop)
    (κ : (i : I) → B i → A i) (hκ : ∀ i, Function.Surjective (κ i))
    (σA : (i : I) → T i → A i) (σB : (i : I) → T i → B i)
    (hσ : ∀ i t, κ i (σB i t) = σA i t) :
    (M.comap κ).IsDSICWith R σB ↔ M.IsDSICWith R σA :=
  M.isDSICWith_comap_iff R κ hκ σA σB hσ

example (M : DirectMechanism I T O)
    (R : I → Profile T → (O × (I → ℝ)) → (O × (I → ℝ)) → Prop)
    (hprivate : ∀ i θ θ', θ i = θ' i → ∀ c d, R i θ c d ↔ R i θ' c d) :
    M.IsExPostICWith R (fun _ ↦ id) ↔ M.IsDSICWith R (fun _ ↦ id) :=
  M.isExPostICWith_iff_isDSICWith_of_privateValues R hprivate

end Pins

namespace MatchingClient

open MathEconLib.Examples.Mechanism.DeterministicICTransport

example : mechanism.IsExPostICWith comparison prescribed ∧
    ¬mechanism.IsDSICWith comparison prescribed := indirect_boundary

example (i : Fin 2) (θ : Fin 2 → Unit) :
    comparison i θ (mismatch, fun _ ↦ 0) ((fun _ ↦ .L), fun _ ↦ 0) ∧
      ¬comparison i θ ((fun _ ↦ .L), fun _ ↦ 0) (mismatch, fun _ ↦ 0) :=
  strictly_prefers_matching i θ

example : ∀ i θ θ', θ i = θ' i → ∀ c d, comparison i θ c d ↔ comparison i θ' c d :=
  comparison_private

example : Function.Surjective (restrictReport 0) ∧
    (mechanism.comap restrictReport).IsDSICWith comparison prescribed ∧
      ¬mechanism.IsDSICWith comparison prescribed := opponents_coverage_boundary

example : ¬Function.Surjective (restrictReport 1) := restrictReport_second_not_surjective

example : (mechanism.comap reportMap).IsExPostICWith comparison
    (fun i _ ↦ reportMap i .L) := relabeled_matching_isExPostICWith

example : (mechanism.comap reportMap).IsDSICWith ownComparison reportMap :=
  relabeled_own_isDSICWith

-- Apply reflection to the constructed relabeled client through the named public iff.
example : mechanism.IsDSICWith ownComparison (fun _ ↦ id) :=
  relabeled_own_iff.mp relabeled_own_isDSICWith

end MatchingClient

namespace PriorityClient

open MathEconLibExamples.Mechanism.PriorityOptOut

theorem comparison_private (i : Agent) (θ θ' : Reports) (hi : θ i = θ' i)
    (x y : Agent → Option Object) : comparison i θ x y ↔ comparison i θ' x y := by
  change (ordinalPreference (θ i)).le (x i) (y i) ↔
    (ordinalPreference (θ' i)).le (x i) (y i)
  simp only [hi]

-- Apply the new converse to the existing private-values ordinal priority client.
example : game.IsDominantStrategyWith comparison truthful :=
  (game.isExPostNashWith_iff_isDominantStrategyWith_of_privateValues
    comparison comparison_private).mp truthful_isExPostNashWith

end PriorityClient

end MathEconLib.Tests.Mechanism.DeterministicICTransport
