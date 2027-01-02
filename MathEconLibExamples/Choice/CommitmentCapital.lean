/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# The capital cost of committing before a shock

A firm must fund one operating design in every possible state. Committing now fixes
the design but permits state-dependent spending. Perfect information allows selection
after observing the state. The fee is paid in the same units from the same reserve.
No distribution over states is required.
-/

@[expose] public section

namespace MathEconLib.Examples.Choice.CommitmentCapital

open MathEconLib.Preferences MathEconLib.Choice

variable {A S : Type*} {menu : Finset A} {states : Finset S}
  (hm : menu.Nonempty) (hs : states.Nonempty) (need : A → S → ℕ)

/-- Capital required by a fixed design. -/
def reserve (a : A) := states.sup' hs (need a)

/-- Least capital when the design must be fixed in advance. -/
def committed := menu.inf' hm (reserve hs need)

/-- Least capital when state information arrives before design selection. -/
def informed := states.sup' hs fun s => menu.inf' hm fun a => need a s

/-- A single optimal design works for every budget above the threshold. -/
theorem optimal_design :
    ∃ a ∈ maximizers (Preference.ofUtility fun x => -Int.ofNat (reserve hs need x))
        (menu : Set A), committed hm hs need = reserve hs need a := by
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_inf' hm (reserve hs need)
  refine ⟨a, ?_, he⟩
  rw [mem_maximizers_ofUtility]
  refine ⟨ha, fun x hx => Int.neg_le_neg (Int.ofNat_le.mpr ?_)⟩
  exact he.symm.le.trans (Finset.inf'_le _ hx)

/-- One design must fit the budget in all states. -/
theorem committed_le_iff (b : ℕ) :
    committed hm hs need ≤ b ↔ ∃ a ∈ menu, ∀ s ∈ states, need a s ≤ b := by
  constructor
  · intro hb
    obtain ⟨a, ha, he⟩ := optimal_design hm hs need
    exact ⟨a, ha.1, (Finset.sup'_le_iff ..).mp (he.symm.le.trans hb)⟩
  · rintro ⟨a, ha, h⟩
    exact (Finset.inf'_le (reserve hs need) ha).trans ((Finset.sup'_le_iff ..).mpr h)

/-- When selection can wait, different states may use different designs. -/
theorem informed_le_iff (b : ℕ) :
    informed hm hs need ≤ b ↔ ∀ s ∈ states, ∃ a ∈ menu, need a s ≤ b := by
  rw [informed, Finset.sup'_le_iff]
  constructor
  · intro h s hstate
    obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_inf' hm (fun a => need a s)
    exact ⟨a, ha, he.symm.le.trans (h s hstate)⟩
  · intro h s hstate
    obtain ⟨a, ha, hx⟩ := h s hstate
    exact (Finset.inf'_le (fun x => need x s) ha).trans hx

theorem informed_le_committed : informed hm hs need ≤ committed hm hs need := by
  obtain ⟨a, ha, h⟩ := (committed_le_iff hm hs need _).mp le_rfl
  exact (informed_le_iff hm hs need _).mpr fun s hstate => ⟨a, ha, h s hstate⟩

/-- The capital premium is the smallest attainable worst overrun relative to the
informed reserve. A design may be suboptimal in some states and still incur no premium. -/
theorem premium_isLeast :
    IsLeast {extra : ℕ | ∃ a ∈ menu, ∀ s ∈ states, need a s - informed hm hs need ≤ extra}
      (committed hm hs need - informed hm hs need) := by
  obtain ⟨a, ha, h⟩ := (committed_le_iff hm hs need _).mp le_rfl
  refine ⟨⟨a, ha, fun s hstate => Nat.sub_le_sub_right (h s hstate) _⟩, ?_⟩
  rintro extra ⟨x, hx, he⟩
  apply Nat.sub_le_iff_le_add.mpr
  exact (committed_le_iff hm hs need _).mpr
    ⟨x, hx, fun s hstate => Nat.sub_le_iff_le_add.mp (he s hstate)⟩

/-- Greatest fee that buys perfect information without raising the original budget. -/
theorem greatest_fee :
    IsGreatest {fee : ℕ | ∀ s ∈ states, ∃ a ∈ menu, fee + need a s ≤ committed hm hs need}
      (committed hm hs need - informed hm hs need) := by
  have le := informed_le_committed hm hs need
  constructor
  · intro s hstate
    obtain ⟨a, ha, h⟩ := (informed_le_iff hm hs need _).mp le_rfl s hstate
    exact ⟨a, ha, by omega⟩
  · intro fee h
    obtain ⟨s, hstate⟩ := id hs
    obtain ⟨a, _, ha⟩ := h s hstate
    have hb : informed hm hs need ≤ committed hm hs need - fee := by
      apply (informed_le_iff hm hs need _).mpr
      intro t ht
      obtain ⟨x, hx, he⟩ := h t ht
      exact ⟨x, hx, by omega⟩
    omega

/-- The premium can be arbitrarily large, even for two designs and two states. -/
theorem sharp (n : ℕ) :
    let h : ({true, false} : Finset Bool).Nonempty := ⟨true, by simp⟩
    let cost := fun a s : Bool => if a = s then 0 else n
    committed h h cost = n ∧ informed h h cost = 0 := by
  intro h cost
  have peak (x : Bool) : reserve h cost x = n := by
    rw [reserve, Finset.sup'_insert (Finset.singleton_nonempty _)]
    cases x <;> simp [cost]
  constructor
  · obtain ⟨a, _, ha⟩ := optimal_design h h cost
    exact ha.trans (peak a)
  · exact Nat.eq_zero_of_le_zero ((informed_le_iff h h cost _).mpr
      fun s hs' => ⟨s, hs', by simp [cost]⟩)

end MathEconLib.Examples.Choice.CommitmentCapital
