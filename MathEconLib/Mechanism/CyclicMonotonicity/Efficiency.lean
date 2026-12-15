/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.Choice
public import MathEconLib.Mechanism.CyclicMonotonicity

/-!
# Total-value maximizers are cyclically monotone

Under private values, an outcome rule that maximizes total value on a fixed feasible set has
cyclically monotone slices. Fix an agent and the other agents' reports. The other agents' welfare
at the selected outcome, with a minus sign, is a payment schedule that makes truthful reporting
optimal on that slice. Rochet's one-agent theorem then gives cyclic monotonicity. These are Groves
payments, but the argument uses only the maximization inequality, not Groves' theorem.

Rochet's theorem then implements every such rule with anchored Rochet transfers. For the same
outcome rule, the Rochet payment bounds each DSIC payment minus its payment at the anchor on that
slice. It is pointwise greatest among DSIC payments that vanish at the anchor.
`MathEconLibExamples.Mechanism.SecondPriceRochet` uses both facts to recover the second-price
payment: implementability comes from efficiency alone, and the Clarke pivot payments enter only as
a lower bound.

## Main statements

* `DirectMechanism.Quasilinear.cyclicallyMonotone_slice_of_isTotalValueMaximizingOn`: each slice
  of a feasible total-value maximizer is cyclically monotone.
* `DirectMechanism.Quasilinear.sliceCyclicallyMonotone_of_isTotalValueMaximizingOn`: the whole
  rule is slice-cyclically monotone.
* `DirectMechanism.Quasilinear.isDSIC_rochet_of_isTotalValueMaximizingOn`: Rochet transfers
  implement it.

## References

Jean-Charles Rochet (1987), *A necessary and sufficient condition for rationalizability in a
quasi-linear context*, *Journal of Mathematical Economics* **16**(2), 191–200.
[DOI: 10.1016/0304-4068(87)90007-3](https://doi.org/10.1016/0304-4068(87)90007-3).

## Tags

mechanism design, cyclic monotonicity, efficiency, Groves mechanisms
-/

@[expose] public section

namespace MathEconLib.Mechanism.DirectMechanism.Quasilinear

variable {I : Type*} {T : I → Type*} {O : Type*} [Fintype I] [DecidableEq I]
  {v : (i : I) → T i → O → ℝ} {M : DirectMechanism I T O} {F : Set O}

/-- Under private values, each slice of a feasible total-value maximizer is cyclically monotone.
The other agents' welfare at the slice outcome, with a minus sign, supplies the payments. -/
theorem cyclicallyMonotone_slice_of_isTotalValueMaximizingOn
    (hmax : IsTotalValueMaximizingOn (.ofPrivate v) M F) (i : I) (r : Profile T) :
    CyclicallyMonotone (v i) fun t ↦ M.outcome (Function.update r i t) := by
  let E : QuasilinearEnvironment I T O := .ofPrivate v
  refine (exists_payment_iff_cyclicallyMonotone _ _).1
    ⟨fun t ↦ -E.welfareExcl i r (M.outcome (Function.update r i t)), fun t s ↦ ?_⟩
  have hw (o : O) : E.welfareExcl i (Function.update r i t) o = E.welfareExcl i r o :=
    E.welfareExcl_update (QuasilinearEnvironment.isPrivateValues_ofPrivate v) i r t o
  have hv (o : O) : E.value i (Function.update r i t) o = v i t o := by
    simp [E]
  have hle := hmax.totalValue_le (Function.update r i t)
    (hmax.outcome_mem (Function.update r i s))
  rw [← E.value_add_welfareExcl, ← E.value_add_welfareExcl, hw, hw, hv, hv] at hle
  linarith

/-- Under private values, a feasible total-value maximizer is slice-cyclically monotone. -/
theorem sliceCyclicallyMonotone_of_isTotalValueMaximizingOn
    (hmax : IsTotalValueMaximizingOn (.ofPrivate v) M F) :
    SliceCyclicallyMonotone v M.outcome :=
  cyclicallyMonotone_slice_of_isTotalValueMaximizingOn hmax

/-- Rochet transfers implement a feasible total-value maximizer under private values. -/
theorem isDSIC_rochet_of_isTotalValueMaximizingOn
    (hmax : IsTotalValueMaximizingOn (.ofPrivate v) M F) (a : Profile T) :
    IsDSIC (.ofPrivate v) (rochet v M.outcome a) :=
  isDSIC_rochet (sliceCyclicallyMonotone_of_isTotalValueMaximizingOn hmax) a

end MathEconLib.Mechanism.DirectMechanism.Quasilinear
