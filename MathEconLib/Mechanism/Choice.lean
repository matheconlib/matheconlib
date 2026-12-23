/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Choice.Value
public import MathEconLib.Mechanism.Core.SolutionConcepts

/-!
# Welfare efficiency and optimal choice

At each truthful type profile, the selected outcome belongs to a fixed feasible set and
maximizes total outcome value there. Value-induced choice permits distinct tied outcomes.
Total value sums agents' values at that profile and excludes transfers. Taking all outcomes
as feasible gives `DirectMechanism.IsEfficient`.

## Main definitions

* `DirectMechanism.IsTotalValueMaximizingOn`: feasible total-value maximization.
* `QuasilinearEnvironment.restrictOutcomes`: valuations on the feasible subtype.
* `DirectMechanism.restrictOutcomes`: a mechanism valued in the feasible subtype.

## Main statements

* `DirectMechanism.isEfficient_iff_mem_ofValue`: whole-space efficiency as value-induced choice.
* `DirectMechanism.isTotalValueMaximizingOn_iff`: feasible selection and value comparisons.
* `DirectMechanism.isTotalValueMaximizingOn_univ_iff_isEfficient`: efficiency on the whole space.
* `DirectMechanism.isTotalValueMaximizingOn_iff_isEfficient_subtype`: efficiency on the feasible
  subtype under pulled-back valuations.
-/

@[expose] public section

namespace MathEconLib.Mechanism

open Choice

universe uI uT uO

variable {I : Type uI} {T : I → Type uT} {O : Type uO}

namespace QuasilinearEnvironment

/-- Pull back valuations along the inclusion of the feasible outcome subtype. -/
def restrictOutcomes (E : QuasilinearEnvironment I T O) (F : Set O) :
    QuasilinearEnvironment I T F :=
  E.comapOutcome Subtype.val

/-- The valuation of a feasible outcome agrees with its ambient valuation. -/
@[simp] theorem value_restrictOutcomes (E : QuasilinearEnvironment I T O) (F : Set O)
    (i : I) (θ : Profile T) (o : F) : (E.restrictOutcomes F).value i θ o = E.value i θ o := rfl

/-- Summing pulled-back values agrees with summing the original values on a feasible outcome. -/
@[simp] theorem totalValue_restrictOutcomes [Fintype I]
    (E : QuasilinearEnvironment I T O) (F : Set O) (θ : Profile T) (o : F) :
    (E.restrictOutcomes F).totalValue θ o = E.totalValue θ o := rfl

end QuasilinearEnvironment

namespace DirectMechanism

/-- Efficiency selects a total-value maximizer at each truthful type profile, allowing ties.
All outcomes are feasible in the `IsEfficient` definition. -/
theorem isEfficient_iff_mem_ofValue [Fintype I]
    (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O) :
    IsEfficient E M ↔ ∀ θ,
      M.outcome θ ∈ ChoiceFunction.ofValue (E.totalValue θ) Set.univ := by
  simp only [IsEfficient, ChoiceFunction.mem_ofValue, Set.mem_univ, true_and]

variable (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O)

/-- Every report produces an outcome in the fixed feasible set `F`. At each truthful profile the
selection maximizes total value on `F`, with that profile used both to select and to value it. -/
def IsTotalValueMaximizingOn [Fintype I] (F : Set O) : Prop :=
  ∀ θ, M.outcome θ ∈ ChoiceFunction.ofValue (E.totalValue θ) F

/-- The selected outcome is feasible and weakly beats each feasible alternative in total value. -/
theorem isTotalValueMaximizingOn_iff [Fintype I] (F : Set O) :
    IsTotalValueMaximizingOn E M F ↔
      ∀ θ, M.outcome θ ∈ F ∧ ∀ o ∈ F, E.totalValue θ o ≤ E.totalValue θ (M.outcome θ) := by
  simp only [IsTotalValueMaximizingOn, ChoiceFunction.mem_ofValue, isMaxOn_iff]

/-- A feasible total-value maximizer on the entire outcome space satisfies `IsEfficient`. -/
@[simp] theorem isTotalValueMaximizingOn_univ_iff_isEfficient [Fintype I] :
    IsTotalValueMaximizingOn E M Set.univ ↔ IsEfficient E M :=
  (isEfficient_iff_mem_ofValue E M).symm

variable {E M} in
/-- A total-value maximizing rule selects a feasible outcome at every report. -/
theorem IsTotalValueMaximizingOn.outcome_mem [Fintype I] {F : Set O}
    (hmax : IsTotalValueMaximizingOn E M F) (r : Profile T) : M.outcome r ∈ F :=
  ((isTotalValueMaximizingOn_iff E M F).mp hmax r).1

variable {E M} in
/-- Each feasible alternative has weakly lower total value at the same profile. -/
theorem IsTotalValueMaximizingOn.totalValue_le [Fintype I] {F : Set O}
    (hmax : IsTotalValueMaximizingOn E M F) (θ : Profile T) {o : O} (ho : o ∈ F) :
    E.totalValue θ o ≤ E.totalValue θ (M.outcome θ) :=
  ((isTotalValueMaximizingOn_iff E M F).mp hmax θ).2 o ho

/-- Lift a mechanism into the feasible subtype using membership at every report. -/
def restrictOutcomes (F : Set O) (h : ∀ r, M.outcome r ∈ F) : DirectMechanism I T F where
  outcome r := ⟨M.outcome r, h r⟩
  transfer := M.transfer

/-- Reading the subtype outcome in the original carrier recovers the original selection. -/
@[simp] theorem outcome_restrictOutcomes (F : Set O) (h : ∀ r, M.outcome r ∈ F)
    (r : Profile T) : ((M.restrictOutcomes F h).outcome r : O) = M.outcome r := rfl

/-- Lifting a mechanism to a feasible subtype preserves its signed transfers. -/
@[simp] theorem transfer_restrictOutcomes (F : Set O) (h : ∀ r, M.outcome r ∈ F)
    (i : I) (r : Profile T) : (M.restrictOutcomes F h).transfer i r = M.transfer i r := rfl

/-- Feasible-set maximization agrees with efficiency in the feasible subtype. Valuations are
pulled back to that subtype, and the mechanism is lifted using feasibility at every report. -/
theorem isTotalValueMaximizingOn_iff_isEfficient_subtype [Fintype I] (F : Set O)
    (h : ∀ r, M.outcome r ∈ F) :
    IsTotalValueMaximizingOn E M F ↔
      IsEfficient (E.restrictOutcomes F) (M.restrictOutcomes F h) := by
  rw [← isTotalValueMaximizingOn_univ_iff_isEfficient]
  exact forall_congr' fun θ ↦
    (mem_maximizers_subtype_iff
      (Preferences.Preference.ofUtility (E.totalValue θ)) ⟨M.outcome θ, h θ⟩).symm

variable {E M} in
/-- An ambient feasible maximizer gives efficiency of its lift using its own feasibility proof. -/
theorem IsTotalValueMaximizingOn.isEfficient_subtype [Fintype I] {F : Set O}
    (hmax : IsTotalValueMaximizingOn E M F) :
    IsEfficient (E.restrictOutcomes F) (M.restrictOutcomes F hmax.outcome_mem) :=
  (isTotalValueMaximizingOn_iff_isEfficient_subtype E M F hmax.outcome_mem).mp hmax

end DirectMechanism

end MathEconLib.Mechanism
