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

/-- Sharing an image with a feasible input does not make the other input feasible. -/
example :
    false ∉ Choice.maximizers
      ((Preference.ofUtility (fun _ : Unit ↦ (0 : ℝ))).comap (fun _ : Bool ↦ ())) {true} := by
  rw [Choice.mem_maximizers_comap_iff]
  simp

example [Fintype I] (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O)
    (F : Set O) :
    DirectMechanism.IsTotalValueMaximizingOn E M F ↔
      ∀ θ, M.outcome θ ∈ F ∧ ∀ o ∈ F, E.totalValue θ o ≤ E.totalValue θ (M.outcome θ) :=
  DirectMechanism.isTotalValueMaximizingOn_iff E M F

example [Fintype I] (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O) :
    DirectMechanism.IsTotalValueMaximizingOn E M Set.univ ↔
      DirectMechanism.IsEfficient E M := by simp

example [Fintype I] (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O)
    (F : Set O) (h : ∀ r, M.outcome r ∈ F) :
    DirectMechanism.IsTotalValueMaximizingOn E M F ↔
      DirectMechanism.IsEfficient (E.restrictOutcomes F) (M.restrictOutcomes F h) :=
  DirectMechanism.isTotalValueMaximizingOn_iff_isEfficient_subtype E M F h

example [Fintype I] (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O)
    (F : Set O) (hmax : DirectMechanism.IsTotalValueMaximizingOn E M F) :
    DirectMechanism.IsEfficient (E.restrictOutcomes F) (M.restrictOutcomes F hmax.outcome_mem) :=
  hmax.isEfficient_subtype

example [Fintype I] (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O) :
    DirectMechanism.IsEfficient E M ↔
      ∀ θ o, E.totalValue θ o ≤ E.totalValue θ (M.outcome θ) :=
  DirectMechanism.isEfficient_iff E M

example (M : DirectMechanism I T O) (F : Set O) (h : ∀ r, M.outcome r ∈ F)
    (r : Profile T) : ((M.restrictOutcomes F h).outcome r : O) = M.outcome r := by simp

example (M : DirectMechanism I T O) (F : Set O) (h : ∀ r, M.outcome r ∈ F)
    (i : I) (r : Profile T) : (M.restrictOutcomes F h).transfer i r = M.transfer i r := by simp

example {P : Type*} (E : QuasilinearEnvironment I T O) (f : P → O)
    (i : I) (θ : Profile T) (o : P) : (E.comapOutcome f).value i θ o = E.value i θ (f o) := by
  simp

example (E : QuasilinearEnvironment I T O) (F : Set O)
    (i : I) (θ : Profile T) (o : F) : (E.restrictOutcomes F).value i θ o = E.value i θ o := by
  simp

section UnrestrictedScalar

open MathEconLib.Mechanism.Auctions.FirstAndSecondPay

example {n : ℕ} (hn : 0 < n) (M : DirectMechanism (Fin n) (fun _ ↦ ℝ) (Fin n → ℝ)) :
    ¬ DirectMechanism.IsEfficient (privateValues n) M :=
  not_isEfficient_unrestricted hn M

example {n : ℕ} (hn : 0 < n) (M : DirectMechanism (Fin n) (fun _ ↦ ℝ) (Fin n → ℝ)) :
    ¬ DirectMechanism.IsTotalValueMaximizingOn (privateValues n) M Set.univ :=
  not_isTotalValueMaximizingOn_univ hn M

/-- With zero bidders the empty sum is constant, so the positive bidder count matters. -/
example (M : DirectMechanism (Fin 0) (fun _ ↦ ℝ) (Fin 0 → ℝ)) :
    DirectMechanism.IsEfficient (privateValues 0) M := by
  rw [DirectMechanism.isEfficient_iff]
  intro θ o
  simp [QuasilinearEnvironment.totalValue]

end UnrestrictedScalar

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
