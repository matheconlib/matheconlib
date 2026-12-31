/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib

/-!
# Public import checks for uniqueness of anchored payments

These pins check that the extremal potentials, the extremal implementing payments and the
uniqueness criteria are available through `import MathEconLib` alone.
-/

@[expose] public section

namespace MathEconLibTest.Mechanism.CyclicMonotonicityUniquenessPublicImport

section Quiver

open Quiver

universe u

variable {V : Type*} [Quiver.{u} V] {w : ∀ {i j : V}, (i ⟶ j) → ℝ}

example {φ : V → ℝ} (hφ : ∀ {s t : V} (e : s ⟶ t), φ t - φ s ≤ w e) {a t : V}
    [Nonempty (Path t a)] : -pathPotential w t a ≤ φ t - φ a :=
  neg_pathPotential_le hφ

example (h : HasNoNegativeCycle w) {a s t : V} [Nonempty (Path t a)] (q : Path a s)
    (e : s ⟶ t) : -pathPotential w t a - -pathPotential w s a ≤ w e :=
  h.neg_pathPotential_sub_le q e

example (h : HasNoNegativeCycle w) (hV : IsStronglyConnected V) (a t : V) (c : ℝ) :
    (∃ φ : V → ℝ, (∀ {x y : V} (e : x ⟶ y), φ y - φ x ≤ w e) ∧ φ a = 0 ∧ φ t = c) ↔
      c ∈ Set.Icc (-pathPotential w t a) (pathPotential w a t) :=
  h.exists_potential_eq_iff hV a t c

example (h : HasNoNegativeCycle w) (hV : IsStronglyConnected V) (a : V) :
    (∀ φ ψ : V → ℝ, (∀ {x y : V} (e : x ⟶ y), φ y - φ x ≤ w e) →
        (∀ {x y : V} (e : x ⟶ y), ψ y - ψ x ≤ w e) → ∃ c, ∀ t, φ t = ψ t + c) ↔
      ∀ t, pathPotential w a t + pathPotential w t a = 0 :=
  h.forall_potential_eq_add_const_iff hV a

example (h : HasNoNegativeCycle w) (hV : IsStronglyConnected V) (a : V) :
    (∃! φ : V → ℝ, (∀ {x y : V} (e : x ⟶ y), φ y - φ x ≤ w e) ∧ φ a = 0) ↔
      ∀ t, pathPotential w a t + pathPotential w t a = 0 :=
  h.existsUnique_potential_iff hV a

end Quiver

open MathEconLib MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

section OneAgent

variable {T : Type*} {O : Type*} {v : T → O → ℝ} {f : T → O}

example (h : CyclicallyMonotone v f) (a : T) :
    IsGreatest {p : T → ℝ | (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧ p a = 0}
      fun t ↦ Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨a⟩ ⟨t⟩ :=
  isGreatest_payment h a

example (h : CyclicallyMonotone v f) (a : T) :
    IsLeast {p : T → ℝ | (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧ p a = 0}
      fun t ↦ -Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨t⟩ ⟨a⟩ :=
  isLeast_payment h a

example (h : CyclicallyMonotone v f) (a t : T) (c : ℝ) :
    (∃ p : T → ℝ, (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧ p a = 0 ∧ p t = c) ↔
      c ∈ Set.Icc
        (-Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨t⟩ ⟨a⟩)
        (Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨a⟩ ⟨t⟩) :=
  exists_payment_eq_iff h a t c

example (h : CyclicallyMonotone v f) (a : T) :
    (∃! p : T → ℝ, (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧ p a = 0) ↔
      ∀ t, Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨a⟩ ⟨t⟩ +
        Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨t⟩ ⟨a⟩ = 0 :=
  existsUnique_payment_iff h a

example (h : CyclicallyMonotone v f) (a : T) :
    (∀ p q : T → ℝ, (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) →
        (∀ t s, v t (f s) - q s ≤ v t (f t) - q t) → ∃ c, ∀ t, p t = q t + c) ↔
      ∀ t, Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨a⟩ ⟨t⟩ +
        Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨t⟩ ⟨a⟩ = 0 :=
  forall_payment_eq_add_const_iff h a

end OneAgent

section Multiagent

variable {I : Type*} {T : I → Type*} {O : Type*} [DecidableEq I]
  {v : (i : I) → T i → O → ℝ} {f : Profile T → O}

example (a : Profile T) : (lowerRochet v f a).outcome = f := outcome_lowerRochet v f a

example (a : Profile T) (i : I) (r : Profile T) :
    (lowerRochet v f a).payment i r = -Quiver.pathPotential
      (Quiver.Complete.weight (misreportLoss (v i) fun t ↦ f (Function.update r i t))) ⟨r i⟩
        ⟨a i⟩ :=
  payment_lowerRochet v f a i r

example (a : Profile T) (i : I) (r : Profile T) (t : T i) :
    (lowerRochet v f a).payment i (Function.update r i t) = -Quiver.pathPotential
      (Quiver.Complete.weight (misreportLoss (v i) fun t ↦ f (Function.update r i t))) ⟨t⟩
        ⟨a i⟩ :=
  payment_lowerRochet_update v f a i r t

example (h : SliceCyclicallyMonotone v f) (a : Profile T) :
    IsDSIC (.ofPrivate v) (lowerRochet v f a) :=
  isDSIC_lowerRochet h a

example (h : SliceCyclicallyMonotone v f) (a r : Profile T) (i : I) :
    (lowerRochet v f a).payment i (Function.update r i (a i)) = 0 :=
  payment_lowerRochet_update_anchor h a r i

example {M : DirectMechanism I T O} (hM : IsDSIC (.ofPrivate v) M) (a : Profile T) (i : I)
    (r : Profile T) :
    (lowerRochet v M.outcome a).payment i r ≤
      M.payment i r - M.payment i (Function.update r i (a i)) :=
  payment_lowerRochet_le_payment_sub hM a i r

example (h : SliceCyclicallyMonotone v f) (a : Profile T) :
    (∀ τ τ' : (i : I) → Profile T → ℝ, IsDSIC (.ofPrivate v) ⟨f, τ⟩ →
        IsDSIC (.ofPrivate v) ⟨f, τ'⟩ → ∀ i (r : Profile T), ∃ c, ∀ t,
          Mechanism.payment ⟨f, τ⟩ i (Function.update r i t) =
            Mechanism.payment ⟨f, τ'⟩ i (Function.update r i t) + c) ↔
      ∀ i (r : Profile T) (t : T i),
        Quiver.pathPotential (Quiver.Complete.weight
          (misreportLoss (v i) fun s ↦ f (Function.update r i s))) ⟨a i⟩ ⟨t⟩ +
        Quiver.pathPotential (Quiver.Complete.weight
          (misreportLoss (v i) fun s ↦ f (Function.update r i s))) ⟨t⟩ ⟨a i⟩ = 0 :=
  forall_transfer_payment_eq_add_const_iff h a

example (h : SliceCyclicallyMonotone v f) (a : Profile T) :
    (∃! τ : (i : I) → Profile T → ℝ, IsDSIC (.ofPrivate v) ⟨f, τ⟩ ∧
        ∀ i (r : Profile T), Mechanism.payment ⟨f, τ⟩ i (Function.update r i (a i)) = 0) ↔
      ∀ i (r : Profile T) (t : T i),
        Quiver.pathPotential (Quiver.Complete.weight
          (misreportLoss (v i) fun s ↦ f (Function.update r i s))) ⟨a i⟩ ⟨t⟩ +
        Quiver.pathPotential (Quiver.Complete.weight
          (misreportLoss (v i) fun s ↦ f (Function.update r i s))) ⟨t⟩ ⟨a i⟩ = 0 :=
  existsUnique_transfer_iff h a

end Multiagent

end MathEconLibTest.Mechanism.CyclicMonotonicityUniquenessPublicImport
