/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.RevealedPreference.WGARP.FiniteCMU
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Weighted voting games: properness and a three-voter instance

A *weighted voting game* assigns each voter `i` a nonnegative weight `w i`; a coalition
is *winning* when its total weight reaches a quota `q`. The game is *proper* when two
disjoint coalitions cannot both be winning, so no two incompatible decisions can both
pass. Properness holds as soon as the quota exceeds half of the total weight, and the
strict inequality is sharp.

The second section works out the three-voter instance with weights `(1/2, 3/10, 1/5)`:
at quota exactly half of the total weight the disjoint coalitions `{0}` and `{1, 2}`
are both winning, while under strict majority the winning coalitions are exactly
`{0, 1}`, `{0, 2}` and `{0, 1, 2}`.

The example also instantiates Victor H. Aguiar's existing finite coalition system;
no new foundational voting or coalition carrier is introduced. Related design issue #506.

## References

* Alan D. Taylor and William S. Zwicker (1999), *Simple Games: Desirability Relations,
  Trading, Pseudoweightings*. Princeton University Press.
-/

@[expose] public section

namespace MathEconLibExamples.RevealedPreference.WeightedVoting

open MathEconLib.RevealedPreference

variable {ι : Type*} [Fintype ι]

/-- A coalition `S` is winning in the weighted voting game with weights `w` and quota
`q` when the total weight of its members reaches the quota. -/
def Winning (w : ι → ℝ) (q : ℝ) (S : Finset ι) : Prop :=
  q ≤ ∑ i ∈ S, w i

/-- **Properness.** If the quota exceeds half of the total weight, then two disjoint
coalitions cannot both be winning. -/
theorem not_winning_and_winning_of_disjoint (w : ι → ℝ) (q : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∑ i, w i < 2 * q)
    {S T : Finset ι} (hST : Disjoint S T) :
    ¬ (Winning w q S ∧ Winning w q T) := by
  classical
  rintro ⟨hS, hT⟩
  have hsum : ∑ i ∈ S ∪ T, w i = ∑ i ∈ S, w i + ∑ i ∈ T, w i :=
    Finset.sum_union hST
  have hle : ∑ i ∈ S ∪ T, w i ≤ ∑ i, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => hw i)
  unfold Winning at hS hT
  linarith

/-- The three-voter weights `(1/2, 3/10, 1/5)`, of total weight `1`. -/
noncomputable def deckWeights : Fin 3 → ℝ := ![1 / 2, 3 / 10, 1 / 5]

theorem deckWeights_zero : deckWeights 0 = 1 / 2 := rfl

theorem deckWeights_one : deckWeights 1 = 3 / 10 := rfl

theorem deckWeights_two : deckWeights 2 = 1 / 5 := rfl

theorem deckWeights_nonneg : ∀ i, 0 ≤ deckWeights i := by
  intro i
  fin_cases i
  · change (0 : ℝ) ≤ 1 / 2
    norm_num
  · change (0 : ℝ) ≤ 3 / 10
    norm_num
  · change (0 : ℝ) ≤ 1 / 5
    norm_num

theorem deckWeights_total : ∑ i, deckWeights i = 1 := by
  rw [Fin.sum_univ_three, deckWeights_zero, deckWeights_one, deckWeights_two]
  norm_num

/-- The coalition `{0, 2}` carries weight `7 / 10` against `3 / 10` for `{1}`. -/
theorem deck_card_totals :
    (∑ i ∈ ({0, 2} : Finset (Fin 3)), deckWeights i) = 7 / 10 ∧
      (∑ i ∈ ({1} : Finset (Fin 3)), deckWeights i) = 3 / 10 := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), deckWeights_zero, deckWeights_two]
    norm_num
  · rw [Finset.sum_singleton, deckWeights_one]

/-- At quota exactly half of the total weight, the disjoint coalitions `{0}` and
`{1, 2}` are both winning: the strict inequality in
`not_winning_and_winning_of_disjoint` cannot be weakened to `≤`. -/
theorem deck_half_quota_not_proper :
    Winning deckWeights (1 / 2 : ℝ) {0} ∧ Winning deckWeights (1 / 2 : ℝ) {1, 2} ∧
      Disjoint ({0} : Finset (Fin 3)) {1, 2} := by
  refine ⟨?_, ?_, by decide⟩
  · change (1 / 2 : ℝ) ≤ ∑ i ∈ ({0} : Finset (Fin 3)), deckWeights i
    rw [Finset.sum_singleton, deckWeights_zero]
  · change (1 / 2 : ℝ) ≤ ∑ i ∈ ({1, 2} : Finset (Fin 3)), deckWeights i
    rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), deckWeights_one, deckWeights_two]
    norm_num

/-- A strict-majority winning coalition for `deckWeights` contains voter `0` and at
least one of voters `1` and `2`, so it is one of `{0, 1}`, `{0, 2}` and `{0, 1, 2}`. -/
theorem deck_eq_of_strictMajority {S : Finset (Fin 3)}
    (hS : (1 / 2 : ℝ) < ∑ i ∈ S, deckWeights i) :
    S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 1, 2} := by
  have h0 : (0 : Fin 3) ∈ S := by
    by_contra h0
    have hsub : S ⊆ {1, 2} := by
      intro i hi
      fin_cases i
      · exact absurd hi h0
      · simp
      · simp
    have hle : ∑ i ∈ S, deckWeights i ≤
        ∑ i ∈ ({1, 2} : Finset (Fin 3)), deckWeights i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => deckWeights_nonneg i)
    rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), deckWeights_one,
      deckWeights_two] at hle
    linarith
  have h12 : (1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S := by
    by_contra h
    rw [not_or] at h
    have hsub : S ⊆ {0} := by
      intro i hi
      fin_cases i
      · simp
      · exact absurd hi h.1
      · exact absurd hi h.2
    have hle : ∑ i ∈ S, deckWeights i ≤
        ∑ i ∈ ({0} : Finset (Fin 3)), deckWeights i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => deckWeights_nonneg i)
    rw [Finset.sum_singleton, deckWeights_zero] at hle
    linarith
  rcases h12 with h1 | h2
  · by_cases h2 : (2 : Fin 3) ∈ S
    · right
      right
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    · left
      ext i
      fin_cases i <;> simp [h0, h1, h2]
  · by_cases h1 : (1 : Fin 3) ∈ S
    · right
      right
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    · right
      left
      ext i
      fin_cases i <;> simp [h0, h1, h2]

/-- Each of `{0, 1}`, `{0, 2}` and `{0, 1, 2}` is strict-majority winning for
`deckWeights`. -/
theorem deck_strictMajority_of_eq {S : Finset (Fin 3)}
    (hS : S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 1, 2}) :
    (1 / 2 : ℝ) < ∑ i ∈ S, deckWeights i := by
  rcases hS with rfl | rfl | rfl
  · rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), deckWeights_zero, deckWeights_one]
    norm_num
  · rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), deckWeights_zero, deckWeights_two]
    norm_num
  · rw [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), deckWeights_zero, deckWeights_one,
      deckWeights_two]
    norm_num

/-- Under strict majority — weight strictly more than half of the total — the winning
coalitions for `deckWeights` are exactly `{0, 1}`, `{0, 2}` and `{0, 1, 2}`. -/
theorem deck_strictMajority_winning (S : Finset (Fin 3)) :
    (1 / 2 : ℝ) < ∑ i ∈ S, deckWeights i ↔
      S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 1, 2} :=
  ⟨deck_eq_of_strictMajority, deck_strictMajority_of_eq⟩



/-- Any finite coalition system whose admissible coalitions win a weighted game
with quota above half the total weight is coherent. -/
theorem coherent_of_winning {C : Type*} (coalitions : FiniteCoalitionSystem C ι)
    (w : ι → ℝ) (q : ℝ) (hw : ∀ i, 0 ≤ w i) (hq : ∑ i, w i < 2 * q)
    (hwin : ∀ c, Winning w q (coalitions.members c)) : coalitions.IsCoherent := by
  intro c d
  by_contra! h
  have hd : Disjoint (coalitions.members c) (coalitions.members d) :=
    Finset.disjoint_left.mpr fun i hi hj => h i hi hj
  exact not_winning_and_winning_of_disjoint w q hw hq hd ⟨hwin c, hwin d⟩

/-- The three strict-majority coalitions, represented in the existing CMU API. -/
def deckCoalitions : FiniteCoalitionSystem (Fin 3) (Fin 3) where
  members := ![{0, 1}, {0, 2}, {0, 1, 2}]
  members_nonempty := by
    intro c
    fin_cases c <;> simp

/-- All three admissible coalitions meet the quota 3/5. -/
theorem deckCoalitions_winning (c : Fin 3) :
    Winning deckWeights (3 / 5) (deckCoalitions.members c) := by
  fin_cases c
  · change (3 / 5 : ℝ) ≤ ∑ i ∈ ({0, 1} : Finset (Fin 3)), deckWeights i
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), deckWeights_zero, deckWeights_one]
    norm_num
  · change (3 / 5 : ℝ) ≤ ∑ i ∈ ({0, 2} : Finset (Fin 3)), deckWeights i
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), deckWeights_zero, deckWeights_two]
    norm_num
  · change (3 / 5 : ℝ) ≤ ∑ i ∈ ({0, 1, 2} : Finset (Fin 3)), deckWeights i
    rw [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), deckWeights_zero, deckWeights_one,
      deckWeights_two]
    norm_num

/-- Weighted properness certifies coherence of the native coalition system. -/
theorem deckCoalitions_coherent : deckCoalitions.IsCoherent :=
  coherent_of_winning deckCoalitions deckWeights (3 / 5) deckWeights_nonneg
    (by rw [deckWeights_total]; norm_num) deckCoalitions_winning

/-- Native CMU cannot assign strictly positive scores in both directions. -/
theorem deck_finiteCMU_add_swap_nonpos {X : Type*} (u : Fin 3 → X → ℝ) (x y : X) :
    finiteCMU deckCoalitions u x y + finiteCMU deckCoalitions u y x ≤ 0 :=
  finiteCMU_add_swap_nonpos deckCoalitions u deckCoalitions_coherent x y

end MathEconLibExamples.RevealedPreference.WeightedVoting
