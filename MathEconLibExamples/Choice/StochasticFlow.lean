/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.Flow
import Mathlib.Tactic

/-!
# A three-alternative test of random utility

A consumer chooses option one over zero, then chooses zero when option two enters.
The change gives a negative Block–Marschak coefficient. Those two observations
alone also exclude a feasible flow. A second rule cycles on three binary menus
and earns a score of three, although every ranking earns at most two.
-/

@[expose] public section

namespace MathEconLib.Examples.StochasticFlow

open MathEconLib.Probability MathEconLib.Choice.Stochastic
open Menus FullMenus RandomUtility

/-- Choose 1 from {0,1}; choose 0 from any other menu containing it. -/
noncomputable def reversal : FullRule (Fin 3) := fun A =>
  if h : A.val.val = {0, 1} then
    FinDist.pure ⟨1, by rw [h]; decide⟩
  else if h₀ : 0 ∈ A.val.val then FinDist.pure ⟨0, h₀⟩
  else FinDist.pure ⟨A.val.property.choose, A.val.property.choose_spec⟩

private theorem supersets_pair :
    Finset.univ.filter (fun B : Finset (Fin 3) => ({0, 1} : Finset (Fin 3)) ⊆ B) =
      {{0, 1}, Finset.univ} := by decide

/-- Option zero loses the binary comparison. -/
theorem pair_probability : probOfFinset reversal {0, 1} 0 = 0 := by
  rw [probOfFinset_of_mem reversal (by decide)]
  simp [reversal]

/-- Adding the third option makes zero the certain choice. -/
theorem full_probability : probOfFinset reversal Finset.univ 0 = 1 := by
  rw [probOfFinset_of_mem reversal (Finset.mem_univ _)]
  have h : (Finset.univ : Finset (Fin 3)) ≠ {0, 1} := by decide
  simp [reversal, h]

/-- The probability of 0 rises from 0 to 1 upon adding alternative 2. -/
theorem reversal_coefficient :
    Falmagne.blockMarschak (probOfFinset reversal) 0 {0, 1} = -1 := by
  have h : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have hc : ((Finset.univ : Finset (Fin 3)) \ {0, 1}).card = 1 := by decide
  unfold Falmagne.blockMarschak EconomicsNextProof.upperMobius
  rw [supersets_pair, Finset.sum_pair h]
  dsimp only
  rw [pair_probability, full_probability]
  simp [hc]

/-- No common distribution over rankings generates this rule. -/
theorem reversal_fails : ¬ IsCommonMixture Ranking.choose reversal := by
  intro hr
  have h := (fullMenu_iff_blockMarschak reversal).mp hr 0 {0, 1} (by decide)
  rw [reversal_coefficient] at h
  norm_num at h

/-- The same observed reversal makes the unit-flow constraints infeasible. -/
theorem reversal_has_no_flow :
    ¬ ∃ q, Flow.IsUnitFlow q ∧ Flow.Recovers q reversal :=
  fun h => reversal_fails ((Flow.fullMenu_iff_flow reversal).mpr h)

/-- The strict ranking zero, then one, then two. -/
def ranking012 : Ranking.Order (Fin 3) := ⟨[0, 1, 2], by constructor <;> decide⟩

/-- A point mass on this ranking passes every full-menu Block–Marschak test. -/
theorem ranking012_blockMarschak_nonneg (x : Fin 3) (A : Finset (Fin 3))
    (hx : x ∈ A) :
    0 ≤ Falmagne.blockMarschak
      (probOfFinset (mixedRule Set.univ Ranking.choose (FinDist.pure ranking012))) x A :=
  (fullMenu_iff_blockMarschak _).mp ⟨FinDist.pure ranking012, rfl⟩ x A hx

/-- A population sharing the order zero, one, two yields a unit flow on any menu domain. -/
theorem ranking012_has_flow (D : Set (Menu (Fin 3))) :
    let r := ranking012
    ∃ q, Flow.IsUnitFlow q ∧ Flow.Recovers q (mixedRule D Ranking.choose (FinDist.pure r)) := by
  dsimp only
  apply (Flow.partialMenu_iff_flow D _).mp
  exact ⟨_, rfl⟩

/-- Only the binary menu and its three-option expansion are recorded. -/
def reversalDomain : Set (Menu (Fin 3)) :=
  {A | A.val = {0, 1} ∨ A.val = Finset.univ}

example : (⟨{1, 2}, by decide⟩ : Menu (Fin 3)) ∉ reversalDomain := by
  change ¬ (({1, 2} : Finset (Fin 3)) = {0, 1} ∨ {1, 2} = Finset.univ)
  decide

/-- Two observations suffice: the recovery equation for the binary menu adds
a nonnegative edge to the probability of zero on the three-option menu. -/
theorem partial_reversal_has_no_flow :
    ¬ ∃ q, Flow.IsUnitFlow q ∧
      Flow.Recovers q (restrict (Set.subset_univ reversalDomain) reversal) := by
  rintro ⟨q, hq, hr⟩
  have recover := (Flow.recovers_iff_upperSum _ _).mp hr
  have hp := recover ⟨⟨{0, 1}, by decide⟩, Or.inl rfl⟩ ⟨0, by decide⟩
  have ht := recover ⟨⟨Finset.univ, by decide⟩, Or.inr rfl⟩ ⟨0, by decide⟩
  change probOfFinset reversal {0, 1} 0 = ∑ B ∈ Finset.univ.filter
    (fun B : Finset (Fin 3) => {0, 1} ⊆ B), q 0 B at hp
  change probOfFinset reversal Finset.univ 0 = ∑ B ∈ Finset.univ.filter
    (fun B : Finset (Fin 3) => Finset.univ ⊆ B), q 0 B at ht
  have h : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  rw [pair_probability, supersets_pair, Finset.sum_pair h] at hp
  rw [full_probability] at ht
  have hs : Finset.univ.filter (fun B : Finset (Fin 3) => Finset.univ ⊆ B) =
      {Finset.univ} := by decide
  rw [hs, Finset.sum_singleton] at ht
  linarith [hq.nonneg 0 {0, 1} (by decide)]

/-- The three binary menus, indexed by the designated cyclic winner. -/
abbrev binaryMenu (i : Fin 3) : Menu (Fin 3) := ⟨{i, i + 1}, by simp⟩

def binaryDomain : Set (Menu (Fin 3)) := Set.range binaryMenu

private theorem binaryMenu_injective : Function.Injective binaryMenu := by decide +revert

abbrev observedPair (i : Fin 3) : binaryDomain := ⟨binaryMenu i, i, rfl⟩

def winner (i : Fin 3) : ↥(binaryMenu i).val := ⟨i, by simp⟩

/-- The designated winner is chosen with probability one at each binary menu. -/
noncomputable def cyclicRule : Rule binaryDomain := fun A =>
  let i := A.property.choose
  FinDist.pure ⟨i, by rw [← A.property.choose_spec]; exact (winner i).property⟩

/-- Reward one unit per observed cyclic comparison won. -/
def cycleScore (p : Rule binaryDomain) : ℝ :=
  ∑ i : Fin 3, (p (observedPair i)).pmf (winner i)

theorem cyclicRule_score : cycleScore cyclicRule = 3 := by
  classical
  have hw (i : Fin 3) : (cyclicRule (observedPair i)).pmf (winner i) = 1 := by
    let x : ↥(binaryMenu i).val := ⟨(observedPair i).property.choose, by
      have he := binaryMenu_injective (observedPair i).property.choose_spec
      rw [he]
      exact (winner i).property⟩
    change (FinDist.pure x).pmf (winner i) = 1
    have he : x = winner i :=
      Subtype.ext (binaryMenu_injective (observedPair i).property.choose_spec)
    rw [he, FinDist.pure_pmf_self]
  simp only [cycleScore, hw]
  norm_num

private theorem winning_lt (r : Ranking.Order (Fin 3)) (i : Fin 3)
    (h : Ranking.choose r (binaryMenu i) = winner i) :
    r.val.idxOf i < r.val.idxOf (i + 1) := by
  have hle := Ranking.choose_spec r (binaryMenu i) (i + 1)
    (show i + 1 ∈ (binaryMenu i).val by simp)
  rw [h] at hle
  have hne : i ≠ i + 1 := by fin_cases i <;> decide
  exact lt_of_le_of_ne hle (fun he => hne ((List.idxOf_inj (Ranking.mem_list r i)).mp he))

/-- A strict ranking wins at most two of the three cyclic comparisons. -/
theorem ranking_cycle_bound (r : Ranking.Order (Fin 3)) :
    ∑ i : Fin 3, (FinDist.pure (Ranking.choose r (binaryMenu i))).pmf (winner i) ≤ 2 := by
  classical
  rw [Fin.sum_univ_three]
  by_cases h₀ : Ranking.choose r (binaryMenu 0) = winner 0 <;>
    by_cases h₁ : Ranking.choose r (binaryMenu 1) = winner 1 <;>
    by_cases h₂ : Ranking.choose r (binaryMenu 2) = winner 2 <;>
    norm_num [FinDist.pure_pmf, h₀, h₁, h₂]
  have a := winning_lt r 0 h₀
  have b := winning_lt r 1 h₁
  have c := winning_lt r 2 h₂
  change r.val.idxOf 0 < r.val.idxOf 1 at a
  change r.val.idxOf 1 < r.val.idxOf 2 at b
  change r.val.idxOf 2 < r.val.idxOf 0 at c
  omega

/-- The order zero, one, two attains the upper bound by winning the first two comparisons. -/
theorem ranking012_cycle_score :
    cycleScore (mixedRule binaryDomain Ranking.choose (FinDist.pure ranking012)) = 2 := by
  classical
  have hc (i : Fin 3) : (Ranking.choose ranking012 (binaryMenu i) : Fin 3) =
      if i = 2 then 0 else i := by
    have hm := (Ranking.choose ranking012 (binaryMenu i)).property
    have hl := Ranking.choose_spec ranking012 (binaryMenu i) (if i = 2 then 0 else i)
      (by fin_cases i <;> decide)
    generalize (Ranking.choose ranking012 (binaryMenu i) : Fin 3) = c at hm hl ⊢
    fin_cases i <;> fin_cases c <;> norm_num [ranking012, binaryMenu] at *
  unfold cycleScore
  rw [Fin.sum_univ_three]
  norm_num [mixedRule, FinDist.finMixture_pure_left, Subtype.ext_iff,
    observedPair, hc, winner]

/-- Averaging each ranking's score under one common law preserves its bound. -/
theorem cyclicRule_fails : ¬ IsCommonMixture Ranking.choose cyclicRule := by
  classical
  rintro ⟨d, hd⟩
  have hs := cyclicRule_score
  rw [hd] at hs
  simp only [cycleScore, mixedRule, observedPair, FinDist.finMixture_pmf, FinDist.pure_pmf] at hs
  rw [Finset.sum_comm] at hs
  simp_rw [← Finset.mul_sum] at hs
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    mul_le_mul_of_nonneg_left (ranking_cycle_bound r) (d.nonneg r))
  rw [← Finset.sum_mul, d.sum_one, one_mul] at hb
  simp only [FinDist.pure_pmf] at hb
  have h : (3 : ℝ) ≤ 2 := by
    rw [← hs]
    apply le_trans (le_of_eq ?_) hb
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : Ranking.choose r (binaryMenu i) = winner i <;> simp [h]
  norm_num at h

theorem cyclicRule_has_no_flow :
    ¬ ∃ q, Flow.IsUnitFlow q ∧ Flow.Recovers q cyclicRule :=
  fun h => cyclicRule_fails ((Flow.partialMenu_iff_flow binaryDomain _).mpr h)

end MathEconLib.Examples.StochasticFlow
