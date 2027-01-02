/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Fixed wage API

Keep the action type arbitrary and the wage bound local to the target support.
-/

set_option autoImplicit false
set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Decision MathEconLib.ContractTheory.HiddenAction

universe uA uX

example : ∀ {A : Type uA} {X : Type uX} [Fintype X]
    (P : A → FinDist X) (u : ℝ → ℝ) (c : A → ℝ) (b : ℝ) (a : A),
    agentUtility P u c (fun _ ↦ b) a = u b - c a :=
  @agentUtility_const.{uA, uX}

example : ∀ {A : Type uA} {X : Type uX} [Fintype X]
    {P : A → FinDist X} {u : ℝ → ℝ} {c : A → ℝ} {a : A} {b : ℝ},
    EffortIC P u c (fun _ ↦ b) a ↔ ∀ a', c a ≤ c a' :=
  @effortIC_const_iff.{uA, uX}

example : ∀ {A : Type uA} {X : Type uX} [Fintype X]
    {P : A → FinDist X} {u : ℝ → ℝ} {c : A → ℝ} {a : A} {b outside : ℝ} {I : Set ℝ}
    {t : X → ℝ},
    Participates P u c outside t a → Convex ℝ I → LotteryRiskAverse u I → StrictMonoOn u I →
    b ∈ I → u b = outside + c a → (∀ x, 0 < (P a).pmf x → t x ∈ I) →
    b ≤ (P a).expect t :=
  @Participates.le_expect_wage.{uA, uX}

example : ∀ {A : Type uA} {X : Type uX} [Fintype X]
    {u : ℝ → ℝ} {c : A → ℝ} {a : A} {b outside : ℝ} {I : Set ℝ} (P : A → FinDist X),
    (∀ a', c a ≤ c a') → Convex ℝ I → LotteryRiskAverse u I → StrictMonoOn u I →
    b ∈ I → u b = outside + c a →
    EffortIC P u c (fun _ ↦ b) a ∧
    agentUtility P u c (fun _ ↦ b) a = outside ∧
    Participates P u c outside (fun _ ↦ b) a ∧
    ∀ t : X → ℝ, (∀ x, t x ∈ I) → EffortIC P u c t a → Participates P u c outside t a →
      (P a).expect (fun _ ↦ b) ≤ (P a).expect t :=
  @fixedWage_minimizes.{uA, uX}
