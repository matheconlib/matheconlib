/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz,
Bo Cowgill
-/
module

import MathEconLib.Mechanism

/-!
# Public Rochet cyclic monotonicity interface

The mechanism umbrella exposes the potential theorem for weighted quiver paths, Rochet's
characterization for one agent and for dominant-strategy incentive compatibility, the anchored
Rochet construction with its outcome, anchor and maximality lemmas, and the DSIC core's
equal-outcome payment lemma. The same import exposes the duplicate-free criterion and
finite path attainment, including for the payment on an individual agent's report slice,
and the finite criterion for anchored payment uniqueness.
-/

open MathEconLib MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

variable {I : Type*} {T : I → Type*} {O : Type*} [DecidableEq I]

example {V : Type*} [Quiver V] (w : ∀ {i j : V}, (i ⟶ j) → ℝ)
    (hV : Quiver.IsStronglyConnected V) :
    Quiver.HasNoNegativeCycle w ↔ ∃ φ : V → ℝ, ∀ {s t : V} (e : s ⟶ t), φ t - φ s ≤ w e :=
  Quiver.hasNoNegativeCycle_iff_exists_potential hV

example {V : Type*} [Quiver V] {w : ∀ {i j : V}, (i ⟶ j) → ℝ} (h : Quiver.HasNoNegativeCycle w)
    {a s t : V} [Nonempty (Quiver.Path a s)] (q : Quiver.Path t a) (e : s ⟶ t) :
    Quiver.pathPotential w a t - Quiver.pathPotential w a s ≤ w e :=
  h.pathPotential_sub_le q e

example {S X : Type*} (v : S → X → ℝ) (f : S → X) :
    (∃ p : S → ℝ, ∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ↔ CyclicallyMonotone v f :=
  exists_payment_iff_cyclicallyMonotone v f

example (v : (i : I) → T i → O → ℝ) (f : Profile T → O) :
    (∃ τ : (i : I) → Profile T → ℝ, IsDSIC (.ofPrivate v) ⟨f, τ⟩) ↔
      SliceCyclicallyMonotone v f :=
  exists_isDSIC_iff_sliceCyclicallyMonotone v f

example (v : (i : I) → T i → O → ℝ) (f : Profile T → O) (a : Profile T) :
    (rochet v f a).outcome = f :=
  outcome_rochet v f a

example (v : (i : I) → T i → O → ℝ) (f : Profile T → O) (h : SliceCyclicallyMonotone v f)
    (a : Profile T) : IsDSIC (.ofPrivate v) (rochet v f a) :=
  isDSIC_rochet h a

example (v : (i : I) → T i → O → ℝ) (f : Profile T → O) (h : SliceCyclicallyMonotone v f)
    (a r : Profile T) (i : I) : (rochet v f a).payment i (Function.update r i (a i)) = 0 :=
  payment_rochet_update_anchor h a r i

example (v : (i : I) → T i → O → ℝ) (M : DirectMechanism I T O)
    (hM : IsDSIC (.ofPrivate v) M) (a r : Profile T) (i : I) :
    M.payment i r - M.payment i (Function.update r i (a i)) ≤
      (rochet v M.outcome a).payment i r :=
  payment_sub_le_payment_rochet hM a i r

example (v : (i : I) → T i → O → ℝ) (M : DirectMechanism I T O)
    (hM : IsDSIC (.ofPrivate v) M) (a : Profile T)
    (h₀ : ∀ i (r : Profile T), M.payment i (Function.update r i (a i)) = 0) (i : I)
    (r : Profile T) : M.payment i r ≤ (rochet v M.outcome a).payment i r :=
  payment_le_payment_rochet hM a h₀ i r

example (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O) (hM : IsDSIC E M)
    (i : I) (r : Profile T) {s t : T i}
    (h : M.outcome (Function.update r i s) = M.outcome (Function.update r i t)) :
    M.payment i (Function.update r i s) = M.payment i (Function.update r i t) :=
  hM.payment_eq_of_outcome_eq i r h

example {S X : Type*} (v : S → X → ℝ) (f : S → X) :
    CyclicallyMonotone v f ↔ ∀ a l, l.Nodup →
      0 ≤ (Quiver.Complete.path a l a).addWeight (Quiver.Complete.weight (misreportLoss v f)) :=
  cyclicallyMonotone_iff_nodup_cycles

example {S X : Type*} [Finite S] {v : S → X → ℝ} {f : S → X}
    (h : CyclicallyMonotone v f) (a t : S) :
    ∃ l : List S, l.Nodup ∧
      Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨a⟩ ⟨t⟩ =
        (Quiver.Complete.path a l t).addWeight (Quiver.Complete.weight (misreportLoss v f)) :=
  h.exists_nodup_pathPotential_eq a t

example {v : (i : I) → T i → O → ℝ} {f : Profile T → O} (h : SliceCyclicallyMonotone v f)
    (a r : Profile T) (i : I) [Finite (T i)] :
    ∃ l : List (T i), l.Nodup ∧
      (rochet v f a).payment i r =
        (Quiver.Complete.path (a i) l (r i)).addWeight
          (Quiver.Complete.weight (misreportLoss (v i) fun t ↦ f (Function.update r i t))) :=
  h.exists_nodup_payment_rochet_eq a r i

example {S X : Type*} [IsEmpty S] (v : S → X → ℝ) (f : S → X) :
    CyclicallyMonotone v f :=
  cyclicallyMonotone_iff_nodup_cycles.mpr fun a _ _ ↦ isEmptyElim a

example {X : Type*} (v : Unit → X → ℝ) (f : Unit → X) :
    ∃ l : List Unit, l.Nodup ∧
      Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨()⟩ ⟨()⟩ =
        (Quiver.Complete.path () l ()).addWeight (Quiver.Complete.weight (misreportLoss v f)) := by
  have h : CyclicallyMonotone v f :=
    (exists_payment_iff_cyclicallyMonotone _ _).mp
      ⟨fun _ ↦ 0, by rintro ⟨⟩ ⟨⟩; exact le_rfl⟩
  exact h.exists_nodup_pathPotential_eq () ()

section FiniteUniqueness

open Quiver.Complete

variable {S X : Type*} [Finite S] {v : S → X → ℝ} {f : S → X}

example (h : CyclicallyMonotone v f) (a t : S) :
    Quiver.pathPotential (weight (misreportLoss v f)) ⟨a⟩ ⟨t⟩ +
        Quiver.pathPotential (weight (misreportLoss v f)) ⟨t⟩ ⟨a⟩ = 0 ↔
      ∃ l m : List S, l.Nodup ∧ m.Nodup ∧
        ((path a l t).comp (path t m a)).addWeight (weight (misreportLoss v f)) = 0 :=
  h.pathPotential_add_eq_zero_iff_exists_nodup_round_trip a t

example (h : CyclicallyMonotone v f) (a : S) :
    (∃! p : S → ℝ, (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧ p a = 0) ↔
      ∀ t, ∃ l m : List S, l.Nodup ∧ m.Nodup ∧
        ((path a l t).comp (path t m a)).addWeight (weight (misreportLoss v f)) = 0 :=
  existsUnique_payment_iff_forall_exists_zero_weight_round_trip h a

end FiniteUniqueness
