/-
Copyright (c) 2026 Yoon-Jong Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoon-Jong Lee
-/
module

import MathEconLib

/-!
# Public-import API pins for finite hidden-action contract primitives

Compile-time signature pins for `MathEconLib.ContractTheory.HiddenAction`, reached exclusively
through the public umbrella `import MathEconLib`. Each pin locks the exact statement and
polymorphic signature of the public definitions and lemmas, checks that `principalPayoff` reuses
`FinDist.expect_sub`, and verifies that subtype-restricted action domains work without `[Fintype]`
on `Action`.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.ContractTheory.HiddenAction

universe uA uO

namespace MathEconLibTest.ContractTheory.HiddenAction

/-! ## Signature pins -/

noncomputable example : ∀ {Action : Type uA} {Outcome : Type uO} [Fintype Outcome],
    (Action → FinDist Outcome) → (ℝ → ℝ) → (Action → ℝ) → (Outcome → ℝ) → Action → ℝ :=
  @agentUtility.{uA, uO}

noncomputable example : ∀ {Action : Type uA} {Outcome : Type uO} [Fintype Outcome],
    (Action → FinDist Outcome) → (Outcome → ℝ) → (Outcome → ℝ) → Action → ℝ :=
  @principalPayoff.{uA, uO}

example : ∀ {Action : Type uA} {Outcome : Type uO} [Fintype Outcome],
    (Action → FinDist Outcome) → (ℝ → ℝ) → (Action → ℝ) → (Outcome → ℝ) → Action → Prop :=
  @EffortIC.{uA, uO}

example : ∀ {Action : Type uA} {Outcome : Type uO} [Fintype Outcome]
    {P : Action → FinDist Outcome} {u : ℝ → ℝ} {c : Action → ℝ} {t : Outcome → ℝ} {a : Action},
    EffortIC P u c t a ↔ ∀ a', agentUtility P u c t a' ≤ agentUtility P u c t a :=
  @effortIC_iff.{uA, uO}

example : ∀ {Action : Type uA} {Outcome : Type uO} [Fintype Outcome],
    (Action → FinDist Outcome) → (ℝ → ℝ) → (Action → ℝ) → ℝ → (Outcome → ℝ) → Action → Prop :=
  @Participates.{uA, uO}

example : ∀ {Outcome : Type uO}, (Outcome → ℝ) → Prop :=
  @LimitedLiability.{uO}

example : ∀ {Outcome : Type uO}, ℝ → (Outcome → ℝ) → Prop :=
  @TransferCap.{uO}

/-! ## Definitional and client-use checks -/

section ClientChecks

variable {Action : Type uA} {Outcome : Type uO} [Fintype Outcome]
  (P : Action → FinDist Outcome) (u : ℝ → ℝ) (c : Action → ℝ) (r t : Outcome → ℝ)
  (outside B : ℝ) (a : Action)

example : agentUtility P u c t a = (P a).expect (u ∘ t) - c a := rfl

example : agentUtility P id c t a = (P a).expect t - c a := by
  simp [agentUtility]

example : principalPayoff P r t a = (P a).expect (fun o ↦ r o - t o) := rfl

/-- Risk-neutral principal payoff decomposes directly via `FinDist.expect_sub`. -/
example : principalPayoff P r t a = (P a).expect r - (P a).expect t :=
  FinDist.expect_sub (P a) r t

example : EffortIC P u c t a ↔ IsMaxOn (agentUtility P u c t) Set.univ a := Iff.rfl

example : EffortIC P u c t a ↔ ∀ a', agentUtility P u c t a' ≤ agentUtility P u c t a :=
  effortIC_iff

example : Participates P u c outside t a ↔ outside ≤ agentUtility P u c t a := Iff.rfl

example : LimitedLiability t ↔ ∀ o, 0 ≤ t o := Iff.rfl

example : TransferCap B t ↔ ∀ o, t o ≤ B := Iff.rfl

/-- Restricting feasible deviations via a subtype requires no `[Fintype]` on `Action` or `S`. -/
example (S : Set Action) (a₀ : S) :
    EffortIC (fun x : S ↦ P x.1) u (fun x : S ↦ c x.1) t a₀ ↔
      ∀ a' ∈ S, agentUtility P u c t a' ≤ agentUtility P u c t a₀.1 := by
  rw [effortIC_iff]
  exact ⟨fun h a' ha' ↦ h ⟨a', ha'⟩, fun h a' ↦ h a'.1 a'.2⟩

end ClientChecks

end MathEconLibTest.ContractTheory.HiddenAction
