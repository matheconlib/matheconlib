/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Choice.Maximizers
public import MathEconLib.Mechanism.Core.SolutionConcepts

/-!
# Total-value maximization on a feasible outcome set

At every profile, the selected outcome must belong to a fixed feasible set and maximize the
supplied total value on that set. This is a thin use of `Choice.maximizers`; the general
objective-and-outcome contract already lives in `Choice`. Outcomes and agent-specific types are
arbitrary. Only summing values requires finitely many agents; no private-values or prior
assumption is imposed.

As in the retained `DirectMechanism.IsEfficient`, the same profile evaluates values and determines
the selected outcome. This is allocative total-value maximization, not an ordinal Pareto or
incentive/participation criterion. Transfers do not enter the objective.

## Main definitions

* `DirectMechanism.IsTotalValueMaximizingOn`: feasible selected total-value maximizers.
* `QuasilinearEnvironment.restrictOutcomes`: valuations pulled back to a feasible subtype.
* `DirectMechanism.restrictOutcomes`: a subtype-valued mechanism from all-report feasibility.

## Main statements

* `DirectMechanism.isTotalValueMaximizingOn_iff`: membership and feasible comparison inequalities.
* `DirectMechanism.isTotalValueMaximizingOn_univ_iff_isEfficient`: exact legacy recovery.
* `DirectMechanism.isTotalValueMaximizingOn_iff_isEfficient_subtype`: feasible-subtype agreement.
-/

@[expose] public section

namespace MathEconLib.Mechanism

variable {I : Type*} {T : I → Type*} {O : Type*}

namespace QuasilinearEnvironment

/-- Pull back valuations along the inclusion of the feasible outcome subtype. -/
def restrictOutcomes (E : QuasilinearEnvironment I T O) (F : Set O) :
    QuasilinearEnvironment I T F where
  value i θ o := E.value i θ o

/-- Summing pulled-back values agrees exactly with summing the original values. -/
@[simp] theorem totalValue_restrictOutcomes [Fintype I]
    (E : QuasilinearEnvironment I T O) (F : Set O) (θ : Profile T) (o : F) :
    (E.restrictOutcomes F).totalValue θ o = E.totalValue θ o := rfl

end QuasilinearEnvironment

namespace DirectMechanism

variable (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O)

/-- At every profile, the selected outcome is feasible and maximizes total outcome value on `F`.
The same profile evaluates values and is reported to the mechanism, preserving the truthful
profile scope of `IsEfficient`. This predicate does not assert existence of a selection rule. -/
def IsTotalValueMaximizingOn [Fintype I] (F : Set O) : Prop :=
  ∀ θ, M.outcome θ ∈ Choice.maximizers (Preferences.Preference.ofUtility (E.totalValue θ)) F

/-- Feasibility and domination of every feasible alternative are both required. -/
theorem isTotalValueMaximizingOn_iff [Fintype I] (F : Set O) :
    IsTotalValueMaximizingOn E M F ↔
      ∀ θ, M.outcome θ ∈ F ∧ ∀ o ∈ F, E.totalValue θ o ≤ E.totalValue θ (M.outcome θ) :=
  Iff.rfl

/-- The universal feasible set recovers the original total-value criterion without hypotheses. -/
theorem isTotalValueMaximizingOn_univ_iff_isEfficient [Fintype I] :
    IsTotalValueMaximizingOn E M Set.univ ↔ IsEfficient E M := by
  simp only [isTotalValueMaximizingOn_iff, Set.mem_univ, true_and, forall_const,
    isEfficient_iff]

/-- Lift a mechanism to the feasible subtype using feasibility at every report.
The outcome coerces to the original selection, and transfers are copied unchanged. -/
def restrictOutcomes (F : Set O) (h : ∀ r, M.outcome r ∈ F) : DirectMechanism I T F where
  outcome r := ⟨M.outcome r, h r⟩
  transfer := M.transfer

/-- Feasible-set maximization agrees with legacy efficiency on the feasible subtype, using
exactly pulled-back valuations and the original selected outcomes. All-report feasibility is
needed to construct the subtype-valued mechanism. -/
theorem isTotalValueMaximizingOn_iff_isEfficient_subtype [Fintype I] (F : Set O)
    (h : ∀ r, M.outcome r ∈ F) :
    IsTotalValueMaximizingOn E M F ↔
      IsEfficient (E.restrictOutcomes F) (M.restrictOutcomes F h) := by
  rw [← isTotalValueMaximizingOn_univ_iff_isEfficient]
  exact forall_congr' fun θ ↦
    (Choice.mem_maximizers_subtype_iff
      (Preferences.Preference.ofUtility (E.totalValue θ)) ⟨M.outcome θ, h θ⟩).symm

end DirectMechanism

end MathEconLib.Mechanism
