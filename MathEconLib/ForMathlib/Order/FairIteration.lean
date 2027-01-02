/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ForMathlib.Order.IterateFiniteSet

/-!
# Fair asynchronous iteration

Finite monotone fixed-point iteration packages a simultaneous update.
A growing trace may instead apply only some of the available updates at
each step. If updates are sound and enabled consequences eventually
appear, the trace stabilizes at the same least fixed point.

The results use the existing `OrderHom.lfp` and
`Function.isFixedPt_iterate_card_of_inflationary` APIs; no alternative
closure type or scheduler is introduced. Bounded fairness gives an
explicit deadline on finite powersets.
-/

@[expose] public section

open Function

namespace OrderHom

/-- Sound partial steps starting at bottom cannot overshoot the least
fixed point. Fairness is not needed for this safety direction. -/
theorem trace_le_lfp_of_step_le {L : Type*} [CompleteLattice L]
    (f : L →o L) (x : ℕ → L) (hstart : x 0 = ⊥)
    (hstep : ∀ n, x (n+1) ≤ f (x n)) (n : ℕ) : x n ≤ f.lfp := by
  induction n with
  | zero => rw [hstart]; exact bot_le
  | succ n ih =>
    calc
      x (n+1) ≤ f (x n) := hstep n
      _ ≤ f f.lfp := f.monotone ih
      _ = f.lfp := f.map_lfp

/-- Fairness plus soundness identifies the eventual value of a growing
finite-order trace, without requiring an executable scheduler. -/
theorem eventually_eq_lfp_of_fair_trace {L : Type*} [CompleteLattice L] [Finite L]
    (f : L →o L) (x : ℕ → L) (hstart : x 0 = ⊥) (hmono : Monotone x)
    (hstep : ∀ n, x (n+1) ≤ f (x n))
    (hfair : ∀ n, ∃ m ≥ n, f (x n) ≤ x m) :
    ∃ N, ∀ n ≥ N, x n = f.lfp := by
  obtain ⟨N,hN⟩ := WellFoundedGT.monotone_chain_condition (⟨x,hmono⟩ : ℕ →o L)
  obtain ⟨m,hm,hfm⟩ := hfair N
  have hclosed : f (x N) ≤ x N := hfm.trans_eq (hN m hm).symm
  have he : x N = f.lfp :=
    le_antisymm (f.trace_le_lfp_of_step_le x hstart hstep N) (f.lfp_le hclosed)
  exact ⟨N,fun n hn => (hN n hn).symm.trans he⟩

/-- A delay bound transfers each parallel iteration to a concrete time
in a trace. This comparison requires neither finiteness nor soundness. -/
theorem iterate_bot_le_trace_of_delay {L : Type*} [Preorder L] [OrderBot L]
    (f : L →o L) (x : ℕ → L) (d : ℕ) (hstart : x 0 = ⊥)
    (hdelay : ∀ n, f (x n) ≤ x (n+d)) (k : ℕ) :
    (f : L → L)^[k] ⊥ ≤ x (k*d) := by
  induction k with
  | zero => simp [hstart]
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul]
    exact (f.monotone ih).trans (hdelay (k*d))

/-- On a finite powerset, every sound growing trace whose enabled
updates appear within d steps reaches the least fixed point by
d times the carrier cardinality, and stays there. -/
theorem eq_lfp_of_bounded_delay_set {X : Type*} [Fintype X]
    (f : Set X →o Set X) (hinfl : ∀ A, A ⊆ f A)
    (x : ℕ → Set X) (d : ℕ) (hstart : x 0 = ∅) (hmono : Monotone x)
    (hstep : ∀ n, x (n+1) ⊆ f (x n))
    (hdelay : ∀ n, f (x n) ⊆ x (n+d)) {n : ℕ}
    (hn : Fintype.card X*d ≤ n) : x n = f.lfp := by
  let K := Fintype.card X
  have hfix : IsFixedPt (f : Set X → Set X) ((f : Set X → Set X)^[K] ∅) :=
    Function.isFixedPt_iterate_card_of_inflationary f hinfl
  have hl : (f : Set X → Set X)^[K] ∅ = f.lfp := by
    apply le_antisymm _ (f.lfp_le_fixed hfix)
    calc
      _ ≤ (f : Set X → Set X)^[K] f.lfp := f.monotone.iterate K (Set.empty_subset _)
      _ = f.lfp := Function.iterate_fixed f.isFixedPt_lfp K
  have hlow := f.iterate_bot_le_trace_of_delay x d hstart hdelay K
  change (f : Set X → Set X)^[K] ∅ ⊆ x (K*d) at hlow
  rw [hl] at hlow
  exact le_antisymm (f.trace_le_lfp_of_step_le x hstart hstep n) (hlow.trans (hmono hn))

end OrderHom
