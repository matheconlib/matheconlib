/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.ForMathlib.Combinatorics.Quiver.Path.FinitePotential
public import MathEconLib.Mechanism.CyclicMonotonicity
import MathEconLib.Mechanism.CyclicMonotonicity.Uniqueness

/-!
# Finite cyclic monotonicity and Rochet payments

It suffices to check cycles with duplicate-free intermediate lists. On a finite report domain
this is a finite family of checks. The anchored Rochet payment is then attained by a path from
the anchor to the report with a duplicate-free intermediate list. The anchored schedule is unique
exactly when every report has a zero-weight round trip to and from the anchor.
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

/-- On a finite report domain, the path potentials to and from the anchor sum to zero exactly
when paths in the two directions concatenate to a path of weight zero. Each direction can use a
duplicate-free list of intermediate reports. -/
theorem CyclicallyMonotone.pathPotential_add_eq_zero_iff_exists_nodup_round_trip [Finite T]
    (h : CyclicallyMonotone v f) (a t : T) :
    Quiver.pathPotential (weight (misreportLoss v f)) ⟨a⟩ ⟨t⟩ +
        Quiver.pathPotential (weight (misreportLoss v f)) ⟨t⟩ ⟨a⟩ = 0 ↔
      ∃ l m : List T, l.Nodup ∧ m.Nodup ∧
        ((path a l t).comp (path t m a)).addWeight (weight (misreportLoss v f)) = 0 := by
  obtain ⟨l, hl, hforward⟩ := h.exists_nodup_pathPotential_eq a t
  obtain ⟨m, hm, hreturn⟩ := h.exists_nodup_pathPotential_eq t a
  rw [hforward, hreturn, ← Quiver.Path.addWeight_comp]
  refine ⟨fun hz ↦ ⟨l, m, hl, hm, hz⟩, ?_⟩
  rintro ⟨l', m', _, _, hz⟩
  apply le_antisymm _ (h _)
  have hforward_le := h.pathPotential_le (path t m' a) (path a l' t)
  have hreturn_le := h.pathPotential_le (path a l' t) (path t m' a)
  rw [hforward] at hforward_le
  rw [hreturn] at hreturn_le
  rw [Quiver.Path.addWeight_comp] at hz ⊢
  exact (add_le_add hforward_le hreturn_le).trans_eq hz

/-- A cyclically monotone rule on a finite report domain has exactly one implementing payment
schedule that vanishes at `a` if and only if each report `t` admits a zero-weight round trip from
`a` through `t`. Both paths can have duplicate-free intermediate reports. -/
theorem existsUnique_payment_iff_forall_exists_zero_weight_round_trip [Finite T]
    (h : CyclicallyMonotone v f) (a : T) :
    (∃! p : T → ℝ, (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧ p a = 0) ↔
      ∀ t, ∃ l m : List T, l.Nodup ∧ m.Nodup ∧
        ((path a l t).comp (path t m a)).addWeight (weight (misreportLoss v f)) = 0 :=
  (existsUnique_payment_iff h a).trans
    (forall_congr' fun t ↦ h.pathPotential_add_eq_zero_iff_exists_nodup_round_trip a t)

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
