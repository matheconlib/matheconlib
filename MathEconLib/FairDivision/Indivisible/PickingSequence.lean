/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# Prefix-balanced picking sequences

A picking sequence assigns each position to an agent. In a sequence satisfying `IsPrefixBalanced`,
the numbers of turns of any two agents differ by at most one on every prefix. After discarding the
first turn of agent `j`, each remaining turn of `j` can be paired with a distinct turn of agent `i`
at or before it. This pairing permits comparisons of the goods chosen by greedy agents.

## References

Georgios Amanatidis, Haris Aziz, Georgios Birmpas, Aris Filos-Ratsikas, Bo Li, Hervé Moulin,
Alexandros A. Voudouris, and Xiaowei Wu (2023), *Fair division of indivisible goods: Recent
progress and open questions*, Section 3.1. [arXiv:2208.08782](https://arxiv.org/abs/2208.08782).

## Tags

picking sequence, prefix balance, fair division
-/

@[expose] public section

namespace MathEconLib.FairDivision

/-- A picking sequence is prefix-balanced if, through each position `t`, any agent `j` has at
most one more turn than any agent `i`. -/
def IsPrefixBalanced {m : ℕ} {I : Type*} [DecidableEq I] (turn : Fin m → I) : Prop :=
  ∀ (t : Fin m) (i j : I), (Finset.univ.filter (fun s ↦ s ≤ t ∧ turn s = j)).card ≤
    (Finset.univ.filter (fun s ↦ s ≤ t ∧ turn s = i)).card + 1

/-- If more than `k` elements of `s` are at most `t`, then the element at zero-based index `k`
in increasing order is at most `t`. -/
private theorem orderEmbOfFin_le_of_lt_card_filter {α : Type*} [LinearOrder α]
    (s : Finset α) (k : Fin s.card) (t : α) (hk : (k : ℕ) < (s.filter (· ≤ t)).card) :
    s.orderEmbOfFin rfl k ≤ t := by
  let e := s.orderEmbOfFin rfl
  change e k ≤ t
  by_contra hkt
  have hsub : s.filter (· ≤ t) ⊆ (Finset.Iio k).map e.toEmbedding := by
    intro a ha
    obtain ⟨ha, hat⟩ := Finset.mem_filter.1 ha
    have harange : a ∈ Set.range e := by simpa [e] using ha
    obtain ⟨l, rfl⟩ := harange
    exact Finset.mem_map_of_mem _
      (Finset.mem_Iio.2 (e.lt_iff_lt.1 (hat.trans_lt (lt_of_not_ge hkt))))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map, Fin.card_Iio] at hc
  exact (not_lt_of_ge hc) hk

/-- If `j` has a turn in a prefix-balanced sequence, all but one of its turns can be paired
injectively with turns of `i` that come no later. -/
theorem IsPrefixBalanced.exists_injOn_turn_le {m : ℕ} {I : Type*} [DecidableEq I]
    {turn : Fin m → I} (h : IsPrefixBalanced turn) (i j : I) (hne : ∃ t, turn t = j) :
    ∃ t₀ : Fin m, turn t₀ = j ∧ ∃ f : Fin m → Fin m,
      (∀ t, turn t = j → t ≠ t₀ → turn (f t) = i ∧ f t ≤ t) ∧
      Set.InjOn f {t | turn t = j ∧ t ≠ t₀} := by
  let picks (a : I) := Finset.univ.filter fun t ↦ turn t = a
  let turnsThrough (a : I) (t : Fin m) := (picks a).filter (· ≤ t)
  have mem_picks (a : I) (t : Fin m) : t ∈ picks a ↔ turn t = a := by simp [picks]
  have mem_turnsThrough (a : I) (s t : Fin m) : s ∈ turnsThrough a t ↔ s ≤ t ∧ turn s = a := by
    simp [turnsThrough, picks, and_comm]
  have hj : (picks j).Nonempty := by simpa only [Finset.Nonempty, mem_picks] using hne
  let t₀ := (picks j).min' hj
  have ht₀ : turn t₀ = j := (mem_picks j t₀).1 (Finset.min'_mem _ _)
  refine ⟨t₀, ht₀, ?_⟩
  have hone_lt_card {t : Fin m} (ht : turn t = j ∧ t ≠ t₀) : 1 < (turnsThrough j t).card := by
    have ht₀t : t₀ ≤ t := Finset.min'_le _ _ ((mem_picks j t).2 ht.1)
    exact Finset.one_lt_card_iff.2
      ⟨t, t₀, (mem_turnsThrough j t t).2 ⟨le_rfl, ht.1⟩,
        (mem_turnsThrough j t₀ t).2 ⟨ht₀t, ht₀⟩, ht.2⟩
  -- The second turn of `j` is matched to the first turn of `i`, and so on.
  let rank (t : Fin m) := (turnsThrough j t).card - 2
  have hrank {t : Fin m} (ht : turn t = j ∧ t ≠ t₀) : rank t < (turnsThrough i t).card := by
    have hbal : (turnsThrough j t).card ≤ (turnsThrough i t).card + 1 := by
      simpa only [turnsThrough, picks, Finset.filter_filter, and_comm] using h t i j
    have htcard := hone_lt_card ht
    dsimp only [rank]
    omega
  have hmono : StrictMonoOn rank {t | turn t = j ∧ t ≠ t₀} := by
    intro s hs t ht hst
    have hsub : turnsThrough j s ⊆ turnsThrough j t := by
      intro u hu
      obtain ⟨hus, huj⟩ := (mem_turnsThrough j u s).1 hu
      exact (mem_turnsThrough j u t).2 ⟨hus.trans hst.le, huj⟩
    have hssub : turnsThrough j s ⊂ turnsThrough j t := (Finset.ssubset_iff_of_subset hsub).2
      ⟨t, (mem_turnsThrough j t t).2 ⟨le_rfl, ht.1⟩,
        fun h ↦ hst.not_ge ((mem_turnsThrough j t s).1 h).1⟩
    have hcard := Finset.card_lt_card hssub
    have hscard := hone_lt_card hs
    dsimp only [rank]
    omega
  let k (t : Fin m) (ht : turn t = j ∧ t ≠ t₀) : Fin (picks i).card :=
    ⟨rank t, (hrank ht).trans_le (Finset.card_le_card (Finset.filter_subset _ _))⟩
  let e := (picks i).orderEmbOfFin rfl
  refine ⟨fun t ↦ if ht : turn t = j ∧ t ≠ t₀ then e (k t ht) else t, ?_, ?_⟩
  · intro t ht hne
    have ht' := And.intro ht hne
    simp only [dite_eq_left ht']
    exact ⟨(mem_picks i _).1 (Finset.orderEmbOfFin_mem _ _ _),
      orderEmbOfFin_le_of_lt_card_filter _ _ _ (hrank ht')⟩
  · intro s hs t ht hst
    change turn s = j ∧ s ≠ t₀ at hs
    change turn t = j ∧ t ≠ t₀ at ht
    have heq : e (k s hs) = e (k t ht) := by
      simpa only [dite_eq_left hs, dite_eq_left ht] using hst
    exact hmono.injOn hs ht (congrArg Fin.val (e.injective heq))

end MathEconLib.FairDivision
