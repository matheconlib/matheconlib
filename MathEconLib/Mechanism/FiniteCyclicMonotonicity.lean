/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.ForMathlib.Combinatorics.Quiver.Path.FinitePotential
public import MathEconLib.Mechanism.CyclicMonotonicity

/-!
# Finite cyclic monotonicity and Rochet payments

It suffices to check cycles with duplicate-free intermediate lists. On a finite report domain
this is a finite family of checks. The anchored Rochet payment is then attained by a path from
the anchor to the report with a duplicate-free intermediate list.
-/

@[expose] public section

namespace MathEconLib.Mechanism.DirectMechanism.Quasilinear

open Quiver.Complete

variable {T O : Type*} {v : T → O → ℝ} {f : T → O}

/-- Checking closed paths with duplicate-free intermediate lists suffices for Rochet's
condition. The edge from report `s` to true type `t` weighs `misreportLoss v f s t`. -/
theorem cyclicallyMonotone_iff_nodup_cycles :
    CyclicallyMonotone v f ↔
      ∀ a l, l.Nodup → 0 ≤ (path a l a).addWeight (weight (misreportLoss v f)) :=
  hasNoNegativeCycle_iff_nodup

/-- On a finite report domain, a path with duplicate-free intermediate reports attains the
infimum defining the anchor-normalized payment. Self-report losses are zero, including on a
singleton domain. -/
theorem CyclicallyMonotone.exists_nodup_pathPotential_eq [Finite T]
    (h : CyclicallyMonotone v f) (a t : T) :
    ∃ l : List T, l.Nodup ∧
      Quiver.pathPotential (weight (misreportLoss v f)) ⟨a⟩ ⟨t⟩ =
        (path a l t).addWeight (weight (misreportLoss v f)) :=
  Quiver.Complete.exists_nodup_pathPotential_eq h (fun s ↦ sub_self (v s (f s))) a t

variable {I : Type*} {Θ : I → Type*} [DecidableEq I]
  {value : (i : I) → Θ i → O → ℝ} {outcome : Profile Θ → O}

/-- A finite own-report domain suffices for an agent's Rochet payment to be attained.
The other agents' reports stay fixed throughout the path. -/
theorem SliceCyclicallyMonotone.exists_nodup_payment_rochet_eq
    (h : SliceCyclicallyMonotone value outcome) (a r : Profile Θ) (i : I) [Finite (Θ i)] :
    ∃ l : List (Θ i), l.Nodup ∧
      (rochet value outcome a).payment i r =
        (path (a i) l (r i)).addWeight
          (weight (misreportLoss (value i) fun t ↦ outcome (Function.update r i t))) := by
  rw [payment_rochet]
  exact (h i r).exists_nodup_pathPotential_eq (a i) (r i)

end MathEconLib.Mechanism.DirectMechanism.Quasilinear

end
