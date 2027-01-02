/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism

/-!
# Allocation graph signatures through the public mechanism import

The evaluation checks include an arbitrary anchor and a report in the same fiber.
-/

@[expose] public section

namespace MathEconLibTest.Mechanism.AllocationGraphPublicImport

open MathEconLib.Mechanism.DirectMechanism.Quasilinear
open Set (range rangeFactorization)

variable {T O : Type*} {v : T → O → ℝ} {f : T → O} (h : CyclicallyMonotone v f)
  (p : {p : T → ℝ // ∀ t s, v t (f s) - p s ≤ v t (f t) - p t})
  (q : {q : range f → ℝ // ∀ x y, q y - q x ≤ allocationWeight v f x y})

include h in
noncomputable example : {p : T → ℝ // ∀ t s, v t (f s) - p s ≤ v t (f t) - p t} ≃
    {q : range f → ℝ // ∀ x y, q y - q x ≤ allocationWeight v f x y} :=
  paymentEquivAllocationPotential h

example (a : T) :
    (paymentEquivAllocationPotential h p).val (rangeFactorization f a) = 0 ↔ p.val a = 0 := by
  rw [paymentEquivAllocationPotential_apply]

example (a : T) :
    ((paymentEquivAllocationPotential h).symm q).val a = 0 ↔
      q.val (rangeFactorization f a) = 0 := by
  rw [paymentEquivAllocationPotential_symm_apply]

example (x : range f) : allocationWeight v f x x = 0 := allocationWeight_self v x

include h in
example (s t : T) (e : f s = f t) :
    Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨s⟩ ⟨t⟩ = 0 := by
  have he : rangeFactorization f s = rangeFactorization f t := Subtype.ext e
  rw [pathPotential_eq_allocation h, he, (hasNoNegativeCycle_allocationWeight h).pathPotential_self]

include h in
example (s t : T) :
    Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨s⟩ ⟨t⟩ =
      Quiver.pathPotential (Quiver.Complete.weight (allocationWeight v f))
        ⟨rangeFactorization f s⟩ ⟨rangeFactorization f t⟩ :=
  pathPotential_eq_allocation h s t

include h in
example (a t : T) (c : ℝ) :
    (∃ p : T → ℝ, (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧ p a = 0 ∧ p t = c) ↔
      c ∈ Set.Icc
        (-Quiver.pathPotential (Quiver.Complete.weight (allocationWeight v f))
          ⟨rangeFactorization f t⟩ ⟨rangeFactorization f a⟩)
        (Quiver.pathPotential (Quiver.Complete.weight (allocationWeight v f))
          ⟨rangeFactorization f a⟩ ⟨rangeFactorization f t⟩) :=
  exists_payment_eq_iff_allocation h a t c

include h in
example (a : T) :
    (∃! p : T → ℝ, (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧ p a = 0) ↔
      ∀ x : range f, Quiver.pathPotential (Quiver.Complete.weight (allocationWeight v f))
          ⟨rangeFactorization f a⟩ ⟨x⟩ +
        Quiver.pathPotential (Quiver.Complete.weight (allocationWeight v f))
          ⟨x⟩ ⟨rangeFactorization f a⟩ = 0 :=
  existsUnique_payment_iff_allocation h a

include h in
example :
    (∀ p q : T → ℝ, (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) →
        (∀ t s, v t (f s) - q s ≤ v t (f t) - q t) → ∃ c, ∀ t, p t = q t + c) ↔
      ∀ x y : range f,
        Quiver.pathPotential (Quiver.Complete.weight (allocationWeight v f)) ⟨x⟩ ⟨y⟩ =
          -Quiver.pathPotential (Quiver.Complete.weight (allocationWeight v f)) ⟨y⟩ ⟨x⟩ :=
  forall_payment_eq_add_const_iff_allocation h

end MathEconLibTest.Mechanism.AllocationGraphPublicImport

end
