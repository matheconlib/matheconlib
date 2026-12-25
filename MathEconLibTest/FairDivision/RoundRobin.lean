/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

import MathEconLib.FairDivision
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Round-robin regression checks

Checked clients of the indivisible-goods API. Every statement about a greedy run quantifies over
all runs, so it holds for every tie-breaking rule.

* Three identical goods and two agents: bundles of sizes two and one, EF1 but not envy-free, and
  a share below the proportional one for the second agent.
* One good and two agents: an empty bundle, EF1 but not envy-free.
* Zero-valued goods: conservation and EF1 for every run, and two runs with different allocations.
* Three goods with heterogeneous weights: the unique run and its envy comparisons.
* Alternating round orders: a forward round followed by a reverse round is prefix-balanced.
* Boundaries: a concentrated allocation is not EF1; with chores round-robin need not be EF1;
  weights outside the available goods are irrelevant; there may be no goods, or more agents than
  goods.
-/

-- This module only contains checks, which are never public.
set_option linter.privateModule false

open MathEconLib.FairDivision MathEconLib.Preferences

namespace FairDivisionRoundRobin

/-- Two agents picking in the order `0, 1, 0, 1, …`. -/
abbrev order {m : ℕ} : Fin m → Fin 2 := roundRobinTurn (Equiv.refl (Fin 2)) Nat.two_pos

/-! ## Three identical goods -/

section ThreeIdentical

abbrev three : Finset (Fin 3) := Finset.univ

abbrev unit : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 1

example : Nonempty (GreedyTrace three unit order) := nonempty_greedyTrace _ _ _

theorem three_identical (τ : GreedyTrace three unit order) :
    (bundle τ.alloc 0).card = 2 ∧ (bundle τ.alloc 1).card = 1 ∧ IsEF1 three unit τ.alloc ∧
      ¬ IsEF three unit τ.alloc ∧
      bundleValue unit 1 (bundle τ.alloc 1) < bundleValue unit 1 three / 2 := by
  have h0 : (bundle τ.alloc 0).card = 2 := by
    rw [τ.bundle_alloc, Finset.card_map]
    decide
  have h1 : (bundle τ.alloc 1).card = 1 := by
    rw [τ.bundle_alloc, Finset.card_map]
    decide
  have hv : ∀ (i : Fin 2) (B : Finset (Fin 3)), bundleValue unit i B = B.card := fun _ B ↦ by
    simp [bundleValue]
  refine ⟨h0, h1, τ.isEF1 fun _ _ _ ↦ zero_le_one, fun h ↦ ?_, ?_⟩
  · have := isEF_iff.1 h 1 0
    rw [hv, hv, h0, h1] at this
    norm_num at this
  · rw [hv, hv, h1]
    norm_num

end ThreeIdentical

/-! ## One good, two agents -/

section OneGood

abbrev one : Finset (Fin 1) := Finset.univ

abbrev unitOne : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1

example : Nonempty (GreedyTrace one unitOne order) := nonempty_greedyTrace _ _ _

theorem one_good (τ : GreedyTrace one unitOne order) :
    (bundle τ.alloc 0).card = 1 ∧ bundle τ.alloc 1 = ∅ ∧ IsEF1 one unitOne τ.alloc ∧
      ¬ IsEF one unitOne τ.alloc := by
  have h0 : (bundle τ.alloc 0).card = 1 := by
    rw [τ.bundle_alloc, Finset.card_map]
    decide
  have h1 : bundle τ.alloc 1 = ∅ := by
    rw [τ.bundle_alloc, Finset.map_eq_empty]
    decide
  have hv : ∀ (i : Fin 2) (B : Finset (Fin 1)), bundleValue unitOne i B = B.card := fun _ B ↦ by
    simp [bundleValue]
  refine ⟨h0, h1, τ.isEF1 fun _ _ _ ↦ zero_le_one, fun h ↦ ?_⟩
  have := isEF_iff.1 h 1 0
  rw [hv, hv, h0, h1] at this
  norm_num at this

end OneGood

/-! ## Zero-valued goods and arbitrary tie-breaking -/

section ZeroValued

abbrev five : Finset (Fin 5) := Finset.univ

/-- The first agent values only good `0`; the other two value nothing. -/
abbrev sparse : Fin 3 → Fin 5 → ℝ := fun i g ↦ if i = 0 ∧ g = 0 then 1 else 0

abbrev order₃ {m : ℕ} : Fin m → Fin 3 := roundRobinTurn (Equiv.refl (Fin 3)) Nat.succ_pos'

theorem zero_valued (τ : GreedyTrace five sparse order₃) :
    Finset.univ.biUnion (bundle τ.alloc) = five ∧
      (Set.univ : Set (Fin 3)).PairwiseDisjoint (bundle τ.alloc) ∧
      IsEF1 five sparse τ.alloc :=
  ⟨biUnion_bundle _, pairwiseDisjoint_bundle _ _,
    τ.isEF1 fun i g _ ↦ by unfold sparse; split <;> norm_num⟩

abbrev two : Finset (Fin 2) := Finset.univ

/-- With all weights zero every enumeration of the goods is a greedy run. -/
def zeroRun (e : Fin two.card ≃ ↥two) : GreedyTrace two (fun _ _ ↦ 0) (order (m := two.card)) :=
  ⟨e, fun _ _ _ ↦ le_rfl⟩

/-- Different tie-breaking yields different allocations; both are complete and EF1. -/
theorem zeroRun_alloc_ne :
    (zeroRun two.equivFin.symm).alloc ≠
      (zeroRun ((Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩).trans two.equivFin.symm)).alloc := by
  intro h
  have := congrFun h (two.equivFin.symm ⟨0, by decide⟩)
  simp only [zeroRun, GreedyTrace.alloc, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left] at this
  exact absurd this (by decide)

example (e : Fin two.card ≃ ↥two) : IsEF1 two (fun _ _ ↦ 0) (zeroRun e).alloc :=
  (zeroRun e).isEF1 fun _ _ _ ↦ le_rfl

end ZeroValued

/-! ## Heterogeneous weights -/

section Heterogeneous

/-- Goods `a = 0`, `b = 1`, `c = 2`. -/
abbrev abc : Finset (Fin 3) := Finset.univ

abbrev hetero : Fin 2 → Fin 3 → ℝ := ![![4, 3, 0], ![4, 1, 3]]

theorem hetero_nonneg : NonnegOn abc hetero := by
  intro i g _
  fin_cases i <;> fin_cases g <;> norm_num

example : Nonempty (GreedyTrace abc hetero order) := nonempty_greedyTrace _ _ _

/-- The greedy run is unique: `a`, then `c`, then `b`. -/
theorem hetero_alloc (τ : GreedyTrace abc hetero order) :
    τ.alloc = fun g : ↥abc ↦ if (g : Fin 3) = 2 then (1 : Fin 2) else 0 := by
  have h0 : (τ.pick ⟨0, by decide⟩ : Fin 3) = 0 := by
    have h := τ.greedy (s := ⟨0, by decide⟩) (t := τ.pick.symm ⟨0, Finset.mem_univ _⟩)
      (Fin.le_def.2 (Nat.zero_le _))
    rw [τ.pick.apply_symm_apply] at h
    change hetero 0 0 ≤ hetero 0 (τ.pick ⟨0, by decide⟩) at h
    revert h
    generalize (τ.pick ⟨0, by decide⟩ : Fin 3) = g
    fin_cases g <;> norm_num
  have hinj : ∀ s t : Fin abc.card, (τ.pick s : Fin 3) = τ.pick t → s = t :=
    fun s t h ↦ τ.pick.injective (Subtype.ext h)
  have h1 : (τ.pick ⟨1, by decide⟩ : Fin 3) = 2 := by
    have hlate : (⟨1, by decide⟩ : Fin abc.card) ≤ τ.pick.symm ⟨2, Finset.mem_univ _⟩ := by
      refine Fin.le_def.2 (Nat.one_le_iff_ne_zero.2 fun hz ↦ ?_)
      have : τ.pick.symm ⟨2, Finset.mem_univ _⟩ = ⟨0, by decide⟩ := Fin.ext hz
      rw [← this, τ.pick.apply_symm_apply] at h0
      exact absurd h0 (by decide)
    have h := τ.greedy hlate
    rw [τ.pick.apply_symm_apply] at h
    change hetero 1 2 ≤ hetero 1 (τ.pick ⟨1, by decide⟩) at h
    have hne : (τ.pick ⟨1, by decide⟩ : Fin 3) ≠ 0 := fun h' ↦
      absurd (hinj _ _ (h'.trans h0.symm)) (by simp [Fin.ext_iff])
    revert h hne
    generalize (τ.pick ⟨1, by decide⟩ : Fin 3) = g
    fin_cases g <;> norm_num
  have h2 : (τ.pick ⟨2, by decide⟩ : Fin 3) = 1 := by
    have hne0 : (τ.pick ⟨2, by decide⟩ : Fin 3) ≠ 0 := fun h' ↦
      absurd (hinj _ _ (h'.trans h0.symm)) (by simp [Fin.ext_iff])
    have hne2 : (τ.pick ⟨2, by decide⟩ : Fin 3) ≠ 2 := fun h' ↦
      absurd (hinj _ _ (h'.trans h1.symm)) (by simp [Fin.ext_iff])
    revert hne0 hne2
    generalize (τ.pick ⟨2, by decide⟩ : Fin 3) = g
    fin_cases g <;> simp
  funext g
  obtain ⟨t, rfl⟩ := τ.pick.surjective g
  rw [τ.alloc_pick]
  have ht : (t : ℕ) < 3 := t.2
  obtain ht0 | ht1 | ht2 : (t : ℕ) = 0 ∨ (t : ℕ) = 1 ∨ (t : ℕ) = 2 := by omega
  · have : t = ⟨0, by decide⟩ := Fin.ext ht0
    subst this
    rw [h0]
    decide
  · have : t = ⟨1, by decide⟩ := Fin.ext ht1
    subst this
    rw [h1]
    decide
  · have : t = ⟨2, by decide⟩ := Fin.ext ht2
    subst this
    rw [h2]
    decide

theorem heterogeneous (τ : GreedyTrace abc hetero order) :
    bundle τ.alloc 0 = {0, 1} ∧ bundle τ.alloc 1 = {2} ∧ IsEF1 abc hetero τ.alloc ∧
      bundleValue hetero 1 (bundle τ.alloc 1) = 3 ∧
      bundleValue hetero 1 (bundle τ.alloc 0) = 5 ∧
      bundleValue hetero 1 ((bundle τ.alloc 0).erase 0) = 1 ∧
      bundleValue hetero 0 (bundle τ.alloc 0) = 7 ∧
      bundleValue hetero 0 (bundle τ.alloc 1) = 0 ∧ ¬ IsEF abc hetero τ.alloc := by
  have h0 : bundle τ.alloc 0 = {0, 1} := by
    rw [hetero_alloc τ]
    decide
  have h1 : bundle τ.alloc 1 = {2} := by
    rw [hetero_alloc τ]
    decide
  have herase : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
  have h10 : bundleValue hetero 1 (bundle τ.alloc 0) = 5 := by
    norm_num [h0, bundleValue, Finset.sum_pair]
  have h11 : bundleValue hetero 1 (bundle τ.alloc 1) = 3 := by
    norm_num [h1, bundleValue]
  refine ⟨h0, h1, τ.isEF1 hetero_nonneg, h11, h10, ?_, ?_, ?_, fun h ↦ ?_⟩
  · norm_num [h0, herase, bundleValue]
  · norm_num [h0, bundleValue, Finset.sum_pair]
  · norm_num [h1, bundleValue]
  · have := isEF_iff.1 h 1 0
    rw [h10, h11] at this
    norm_num at this

end Heterogeneous

/-! ## Boundaries -/

section Boundaries

/-- Giving all three identical goods to one agent is not EF1. -/
example : ¬ IsEF1 three unit (fun _ ↦ (0 : Fin 2)) := by
  intro h
  have h0 : bundle (I := Fin 2) (G := three) (fun _ ↦ 0) 0 = three := by decide
  have h1 : bundle (I := Fin 2) (G := three) (fun _ ↦ 0) 1 = ∅ := by decide
  obtain ⟨g, hg, hle⟩ := isEF1_iff.1 h 1 0 (h0 ▸ Finset.univ_nonempty)
  rw [h1, h0] at hle
  rw [h0] at hg
  norm_num [bundleValue, Finset.card_erase_of_mem hg] at hle

/-- With chores (negative weights) a greedy round-robin run need not satisfy the guarded
predicate, so the nonnegativity hypothesis of `GreedyTrace.isEF1` cannot be dropped. -/
theorem chores_not_isEF1 (τ : GreedyTrace three (fun _ _ ↦ -1) order) :
    ¬ IsEF1 three (fun _ _ ↦ -1) τ.alloc := by
  intro h
  have h0 : (bundle τ.alloc 0).card = 2 := by
    rw [τ.bundle_alloc, Finset.card_map]
    decide
  have h1 : (bundle τ.alloc 1).card = 1 := by
    rw [τ.bundle_alloc, Finset.card_map]
    decide
  obtain ⟨g, hg, hle⟩ := isEF1_iff.1 h 0 1 (Finset.card_pos.1 (by omega))
  have herase : (bundle τ.alloc 1).erase g = ∅ := by
    rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hg, h1]
  rw [herase] at hle
  norm_num [bundleValue, h0] at hle

example : Nonempty (GreedyTrace three (fun _ _ ↦ (-1 : ℝ)) order) := nonempty_greedyTrace _ _ _

/-- Ordinal envy does not require additivity: with unit demand, agents who each receive
something do not envy each other. -/
example : IsEnvyFreeWith
    (fun _ : Fin 2 ↦ Preference.ofUtility fun B : Finset (Fin 3) ↦ min B.card 1)
    (fun g : ↥three ↦ if (g : Fin 3) = 0 then (0 : Fin 2) else 1) := by
  intro i j
  rw [Preference.ofUtility_le_iff]
  fin_cases i <;> fin_cases j <;> decide

/-- Only weights on the available goods matter. -/
example : ∃ A : Alloc ({0, 1} : Finset (Fin 3)) Bool,
    IsEF1 ({0, 1} : Finset (Fin 3)) (fun _ g ↦ if g = 2 then -5 else 1) A :=
  exists_isEF1 fun _ g hg ↦ by
    have : g ≠ 2 := by rintro rfl; simp at hg
    simp [this]

/-- No goods. -/
example (w : Fin 3 → ℕ → ℝ) : ∃ A : Alloc (∅ : Finset ℕ) (Fin 3), IsEF1 ∅ w A :=
  exists_isEF1 fun _ _ hg ↦ absurd hg (Finset.notMem_empty _)

/-- More agents than goods. -/
example : ∃ A : Alloc one (Fin 4), IsEF1 one (fun _ _ ↦ 1) A :=
  exists_isEF1 fun _ _ _ ↦ zero_le_one

end Boundaries

section SnakeDraft

abbrev four : Finset (Fin 4) := Finset.univ

/-- The first round visits agents in forward order and the next round reverses it. -/
abbrev snake : Fin 4 → Fin 2 := ![0, 1, 1, 0]

private theorem snake_isPrefixBalanced : IsPrefixBalanced snake := by
  intro t i j
  fin_cases t <;> fin_cases i <;> fin_cases j <;> decide

example : ∃ τ : GreedyTrace four (fun _ _ ↦ (1 : ℝ)) snake,
    IsEF1 four (fun _ _ ↦ 1) τ.alloc := by
  obtain ⟨τ⟩ := nonempty_greedyTrace four (fun _ _ ↦ (1 : ℝ)) snake
  exact ⟨τ, τ.isEF1_of_isPrefixBalanced (fun _ _ _ ↦ zero_le_one) snake_isPrefixBalanced⟩

end SnakeDraft

end FairDivisionRoundRobin
