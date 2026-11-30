/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Mechanism

/-!
# Public feasible total-value interface

Import only the mechanism umbrella to check the feasible maximization contract, its compatibility
with whole-space and subtype efficiency, and the outcome and transfer projections.
-/

open MathEconLib MathEconLib.Mechanism MathEconLib.Preferences

variable {I : Type*} {T : I → Type*} {O : Type*}

example (P : Preference O) (F : Set O) (o : F) :
    o ∈ Choice.maximizers (P.comap Subtype.val) Set.univ ↔
      (o : O) ∈ Choice.maximizers P F := Choice.mem_maximizers_subtype_iff P o

example [Fintype I] (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O)
    (F : Set O) :
    DirectMechanism.IsTotalValueMaximizingOn E M F ↔
      ∀ θ, M.outcome θ ∈ F ∧ ∀ o ∈ F, E.totalValue θ o ≤ E.totalValue θ (M.outcome θ) :=
  DirectMechanism.isTotalValueMaximizingOn_iff E M F

example [Fintype I] (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O) :
    DirectMechanism.IsTotalValueMaximizingOn E M Set.univ ↔
      DirectMechanism.IsEfficient E M :=
  DirectMechanism.isTotalValueMaximizingOn_univ_iff_isEfficient E M

example [Fintype I] (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O)
    (F : Set O) (h : ∀ r, M.outcome r ∈ F) :
    DirectMechanism.IsTotalValueMaximizingOn E M F ↔
      DirectMechanism.IsEfficient (E.restrictOutcomes F) (M.restrictOutcomes F h) :=
  DirectMechanism.isTotalValueMaximizingOn_iff_isEfficient_subtype E M F h

example [Fintype I] (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O) :
    DirectMechanism.IsEfficient E M ↔
      ∀ θ o, E.totalValue θ o ≤ E.totalValue θ (M.outcome θ) :=
  DirectMechanism.isEfficient_iff E M

example (M : DirectMechanism I T O) (F : Set O) (h : ∀ r, M.outcome r ∈ F)
    (r : Profile T) : ((M.restrictOutcomes F h).outcome r : O) = M.outcome r := rfl

example (M : DirectMechanism I T O) (F : Set O) (h : ∀ r, M.outcome r ∈ F)
    (i : I) (r : Profile T) : (M.restrictOutcomes F h).transfer i r = M.transfer i r := rfl

/-- Vector reports and joint supply enter as ordinary types and a fixed feasible set. -/
example [Fintype I]
    (E : QuasilinearEnvironment I (fun _ ↦ ℝ × ℝ) (I → Fin 2 → ℝ))
    (M : DirectMechanism I (fun _ ↦ ℝ × ℝ) (I → Fin 2 → ℝ)) :
    DirectMechanism.IsTotalValueMaximizingOn E M
      {x | (∀ i g, 0 ≤ x i g) ∧ ∀ g, ∑ i, x i g ≤ 1} ↔
      ∀ θ, ((∀ i g, 0 ≤ M.outcome θ i g) ∧ ∀ g, ∑ i, M.outcome θ i g ≤ 1) ∧
        ∀ x ∈ {x | (∀ i g, 0 ≤ x i g) ∧ ∀ g, ∑ i, x i g ≤ 1},
          E.totalValue θ x ≤ E.totalValue θ (M.outcome θ) :=
  DirectMechanism.isTotalValueMaximizingOn_iff E M _
