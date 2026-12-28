/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (AI-assisted)
-/
module

public import MathEconLibExamples.Choice.AidEntry
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FunProp

/-!
# Minimum aid before uncertain disruptions

One contribution vector must serve all states. Routes and aid draws may
respond to the state. A bloc with no operating gateway cannot count on any
direct aid, no matter how large the external reserve.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.AidReserve

open AidEntry

variable {I Ω : Type*} [Fintype I] [DecidableEq I]
  (C : Finset I → ℝ) (cap : I → ℝ) (L : Ω → I → I → ℝ)
  (E : Ω → Finset I) (d : I → Ω → ℝ)

/-- Contributions respect fiscal caps and the exit cost of every coalition. -/
def allowed : Set (I → ℝ) :=
  Set.Icc 0 cap ∩ {x | ∀ S, ∑ i ∈ S, x i ≤ C S}

/-- Feasible external reserve commitments. -/
def budgets : Set ℝ :=
  {g | ∃ x ∈ allowed C cap, ∀ w, gateway (L w) (fun i => d i w - x i) g (E w)}

/-- Surviving vectors satisfy every cut without an entry point. -/
def viable : Set (I → ℝ) :=
  allowed C cap ∩ {x | ∀ w (S : Finset I), Disjoint S (E w) →
    ∑ i ∈ S, (d i w - x i) ≤ incoming (L w) S}

theorem compact : IsCompact (viable C cap L E d) := by
  have ha : IsCompact (allowed C cap) := by
    unfold allowed
    refine (isCompact_Icc (a := 0) (b := cap)).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun S => isClosed_le (by fun_prop) continuous_const
  unfold viable
  refine ha.inter_right ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun w => isClosed_iInter fun S =>
    isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

variable [Fintype Ω] [Nonempty Ω]

/-- Worst shortfall over all states and all blocs. -/
def worst (x : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun w => price (L w) (fun i => d i w - x i)

theorem budget_iff (hL : ∀ w i j, 0 ≤ L w i j) (g : ℝ) :
    g ∈ budgets C cap L E d ↔ ∃ x ∈ viable C cap L E d, worst L d x ≤ g := by
  constructor
  · rintro ⟨x, hx, h⟩
    have hw w := (gateway_iff _ _ _ _ (hL w)).mp (h w)
    exact ⟨x, ⟨hx, fun w => (hw w).2⟩, Finset.sup'_le _ _ fun w _ => (hw w).1⟩
  · rintro ⟨x, ⟨hx, hc⟩, h⟩
    exact ⟨x, hx, fun w => (gateway_iff _ _ _ _ (hL w)).mpr
      ⟨(Finset.le_sup' (f := fun u => price (L u) (fun i => d i u - x i))
        (Finset.mem_univ w)).trans h, hc w⟩⟩

/-- The minimum worst cut is attained with a single ex ante contribution vector. -/
theorem minimum (hL : ∀ w i j, 0 ≤ L w i j) (hne : (viable C cap L E d).Nonempty) :
    ∃ x ∈ viable C cap L E d, IsLeast (budgets C cap L E d) (worst L d x) := by
  have h : Continuous (worst L d) := by
    unfold worst price
    fun_prop
  obtain ⟨x, hx, ho⟩ := (compact C cap L E d).exists_isMinOn hne h.continuousOn
  refine ⟨x, hx, (budget_iff C cap L E d hL _).mpr ⟨x, hx, le_rfl⟩, ?_⟩
  intro g hg
  obtain ⟨y, hy, he⟩ := (budget_iff C cap L E d hL g).mp hg
  exact (ho hy).trans he

omit [Fintype Ω] [Nonempty Ω] in
/-- Failure even with unlimited funds has a cut witness for each proposed
allocation. The witness may depend on the allocation. -/
theorem impossible [Finite Ω] (hL : ∀ w i j, 0 ≤ L w i j) :
    budgets C cap L E d = ∅ ↔ ∀ x ∈ allowed C cap,
      ∃ w S, Disjoint S (E w) ∧ incoming (L w) S < ∑ i ∈ S, (d i w - x i) := by
  constructor
  · intro h x hx
    by_contra! he
    let := Fintype.ofFinite Ω
    let p := fun w => price (L w) (fun i => d i w - x i)
    have hg : (∑ w, p w) ∈ budgets C cap L E d := by
      refine ⟨x, hx, fun w => (gateway_iff _ _ _ _ (hL w)).mpr ⟨?_, he w⟩⟩
      exact Finset.single_le_sum (f := p) (fun u _ => nonneg _ _) (Finset.mem_univ w)
    rw [h] at hg
    exact hg
  · intro h
    apply Set.eq_empty_of_forall_notMem
    rintro g ⟨x, hx, hg⟩
    obtain ⟨w, S, hs, hw⟩ := h x hx
    exact (not_le.mpr hw) (((gateway_iff _ _ _ _ (hL w)).mp (hg w)).2 S hs)

end MathEconLib.Examples.AidReserve
