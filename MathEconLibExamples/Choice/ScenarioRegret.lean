/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Procurement regret from separate cost ceilings

A buyer selects one contract before observing a shock. Each scenario determines all
cost components simultaneously. The buyer minimizes worst total cost. A conservative
alternative adds the separate worst costs, potentially combining incompatible shocks.

Adapted from the paired continuation costs in
https://github.com/Svyable/frontier-lab/blob/583433051ba3883548521e27dfa5f385246cab5d/experiments/verified-readout/Readout.lean
to signed integer costs, finitely many components and arbitrary feasible menus.
-/

@[expose] public section

namespace MathEconLib.Examples.Choice.ScenarioRegret

open MathEconLib.Preferences MathEconLib.Choice

variable {ι Ω A : Type*} [Fintype ι] {S : Finset Ω} (h : S.Nonempty)
  (cost : A → ι → Ω → ℤ)

/-- Worst total on the supplied scenarios. -/
def joint (a : A) := S.sup' h fun s => ∑ i, cost a i s

/-- Sum of the separate ceilings. -/
def separate (a : A) := ∑ i, S.sup' h (cost a i)

/-- Shortfall from simultaneous attainment of all component ceilings. -/
def slack (a : A) (s : Ω) := ∑ i, (S.sup' h (cost a i) - cost a i s)

/-- The componentwise calculation weakly overstates worst total cost. -/
theorem joint_le_separate (a : A) : joint h cost a ≤ separate h cost a := by
  apply (Finset.sup'_le_iff ..).mpr
  exact fun _ hs => Finset.sum_le_sum fun i _ => Finset.le_sup' (cost a i) hs

/-- The excess is the smallest aggregate shortfall, with an attaining scenario. -/
theorem gap_isLeast (a : A) :
    IsLeast (slack h cost a '' (S : Set Ω)) (separate h cost a - joint h cost a) := by
  constructor
  · obtain ⟨s, hs, he⟩ := Finset.exists_mem_eq_sup' h (fun s => ∑ i, cost a i s)
    exact ⟨s, hs, by rw [slack, Finset.sum_sub_distrib, joint, he, separate]⟩
  · rintro _ ⟨s, hs, rfl⟩
    rw [slack, Finset.sum_sub_distrib]
    exact sub_le_sub_left (Finset.le_sup' (fun t => ∑ i, cost a i t) hs) _

/-- Exactness requires one common worst scenario, including ties. -/
theorem exact_iff (a : A) :
    separate h cost a = joint h cost a ↔ ∃ s ∈ S, ∀ i, cost a i s = S.sup' h (cost a i) := by
  constructor
  · intro eq
    obtain ⟨s, hs, he⟩ := Finset.exists_mem_eq_sup' h (fun s => ∑ i, cost a i s)
    refine ⟨s, hs, fun i => ?_⟩
    have sumEq : (∑ j, cost a j s) = separate h cost a := he.symm.trans eq.symm
    exact (Finset.sum_eq_sum_iff_of_le
      (fun j _ => Finset.le_sup' (cost a j) hs)).mp sumEq i (Finset.mem_univ i)
  · rintro ⟨s, hs, he⟩
    apply le_antisymm _ (joint_le_separate h cost a)
    refine le_trans ?_ (Finset.le_sup' (fun t => ∑ i, cost a i t) hs)
    exact le_of_eq (Finset.sum_congr rfl fun i _ => (he i).symm)

/-- The true optimum's overstatement pays for three nonnegative quantities.
They are realized worst-cost regret, the winning margin under separate ceilings
and the chosen contract's own overstatement. -/
theorem regret_accounting {menu : Set A} {a b : A}
    (ha : a ∈ maximizers (Preference.ofUtility fun x => -joint h cost x) menu)
    (hb : b ∈ maximizers (Preference.ofUtility fun x => -separate h cost x) menu) :
    0 ≤ joint h cost b - joint h cost a ∧
    0 ≤ separate h cost a - separate h cost b ∧
    0 ≤ separate h cost b - joint h cost b ∧
    separate h cost a - joint h cost a =
      (joint h cost b - joint h cost a) + (separate h cost a - separate h cost b) +
        (separate h cost b - joint h cost b) := by
  rw [mem_maximizers_ofUtility] at ha hb
  have h₁ : -joint h cost b ≤ -joint h cost a := ha.2 hb.1
  have h₂ : -separate h cost a ≤ -separate h cost b := hb.2 ha.1
  have := joint_le_separate h cost b
  omega

/-- Only the approximation error at a true optimum is needed to bound regret. -/
theorem regret_le_gap {menu : Set A} {a b : A}
    (ha : a ∈ maximizers (Preference.ofUtility fun x => -joint h cost x) menu)
    (hb : b ∈ maximizers (Preference.ofUtility fun x => -separate h cost x) menu) :
    joint h cost b - joint h cost a ≤ separate h cost a - joint h cost a := by
  obtain ⟨_, h₁, h₂, he⟩ := regret_accounting h cost ha hb
  omega

/-- Contract true pays twice the unit cost in one fixed component.
Contract false pays once, with the component determined by the shock. -/
def quote (n : ℕ) (fixed i s : Bool) : ℤ :=
  if fixed then (if i then 2 * n else 0) else if i = s then n else 0

/-- A tie under separate ceilings can incur the full gap at any scale. -/
theorem sharp (n : ℕ) :
    let hs : ({true, false} : Finset Bool).Nonempty := ⟨true, by simp⟩
    let J := joint hs (quote n)
    let C := separate hs (quote n)
    false ∈ maximizers (Preference.ofUtility fun x => -J x) Set.univ ∧
    true ∈ maximizers (Preference.ofUtility fun x => -C x) Set.univ ∧
    J true - J false = n ∧ C false - J false = n := by
  intro hs J C
  have hJ (x : Bool) : J x = if x then (2 : ℤ) * n else n := by
    unfold J joint
    rw [Finset.sup'_insert (Finset.singleton_nonempty _)]
    cases x <;> simp [quote]
  have hC (x : Bool) : C x = (2 : ℤ) * n := by
    unfold C separate
    rw [Fintype.sum_bool, Finset.sup'_insert (Finset.singleton_nonempty _),
      Finset.sup'_insert (Finset.singleton_nonempty _)]
    cases x <;> simp [quote]
    omega
  rw [mem_maximizers_ofUtility, mem_maximizers_ofUtility]
  refine ⟨⟨Set.mem_univ _, fun x _ => ?_⟩, ⟨Set.mem_univ _, fun x _ => ?_⟩, ?_, ?_⟩
  · change -J x ≤ -J false
    rw [hJ, hJ]
    split <;> simp
    omega
  · change -C x ≤ -C true
    rw [hC, hC]
  · simp [hJ]
    omega
  · simp [hC, hJ]
    omega

end MathEconLib.Examples.Choice.ScenarioRegret
