/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Choice.Value
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Retaining demanded items under exchange

For value-induced choice on finite bundles, maximize overlap with an old optimum
among all new optima. This needs neither a finite ground set nor a finite menu.
An exchange inequality then gives gross substitutes for price increases, or
retention after dropping offers. With an infinite menu, new demand must be attained.

For economic context see Hatfield and Milgrom (2005), *Matching with Contracts*,
AER 95(4), 913–935, [DOI](https://doi.org/10.1257/0002828054825466), and
Ostrovsky and Paes Leme (2015), *Gross substitutes and endowed assignment valuations*,
Theoretical Economics 10, 853–865, [DOI](https://doi.org/10.3982/TE1840).
These are sufficient conditions for demand retention, not a matching existence theorem.
-/

public section

open Finset

namespace MathEconLib.Choice.ChoiceFunction

variable {E : Type*} [DecidableEq E]

/-- Maximize overlap inside a possibly infinite set of tied optimizers.
Neither the set of objects nor the feasible menu has to be finite. -/
theorem exists_mem_ofValue_of_exchange {S T : Set (Finset E)} {f g : Finset E → ℝ} {X : Finset E}
    (hx : X ∈ ofValue f S) (att : (ofValue g T).Nonempty) (keep : E → Prop)
    (step : ∀ Y ∈ T, ∀ i ∈ X, keep i → i ∉ Y →
      ∃ U ∈ S, ∃ Z ∈ T, i ∈ Z ∧ X ∩ Y ⊆ Z ∧ f X + g Y ≤ f U + g Z) :
    ∃ Y ∈ ofValue g T, ∀ i ∈ X, keep i → i ∈ Y := by
  classical
  let P := fun n ↦ ∃ Y ∈ ofValue g T, (X ∩ Y).card = n
  obtain ⟨R, hr⟩ := att
  have ok : P (X ∩ R).card := ⟨R, hr, rfl⟩
  obtain ⟨Y, hy, hm⟩ := Nat.findGreatest_spec (card_le_card inter_subset_left) ok
  refine ⟨Y, hy, ?_⟩
  intro i hi hk
  by_contra hn
  obtain ⟨hs, hg⟩ := (mem_ofValue g).mp hy
  obtain ⟨U, hu, Z, hz, hiz, hsub, h⟩ := step Y hs i hi hk hn
  have hf : f U ≤ f X := ((mem_ofValue f).mp hx).2 hu
  have hgz : g Y ≤ g Z := by linarith
  have hopt : Z ∈ ofValue g T := (mem_ofValue g).mpr
    ⟨hz, fun _ ht ↦ (hg ht).trans hgz⟩
  have hlt : X ∩ Y ⊂ X ∩ Z := by
    refine ⟨fun k ht ↦ mem_inter.mpr ⟨(mem_inter.mp ht).1, hsub ht⟩, fun hs' ↦ ?_⟩
    exact hn (mem_inter.mp (hs' (mem_inter.mpr ⟨hi, hiz⟩))).2
  have hl := Nat.le_findGreatest (card_le_card inter_subset_left)
    (show P (X ∩ Z).card from ⟨Z, hopt, rfl⟩)
  exact (card_lt_card hlt).not_ge (hl.trans hm.ge)

/-- Application to gross substitutes on finite bundles, with attained new demand. -/
theorem exists_mem_ofValue_of_priceRise (v : Finset E → ℝ)
    (ex : ∀ X Y : Finset E, ∀ i ∈ X, i ∉ Y →
      v X + v Y ≤ v (X.erase i) + v (insert i Y) ∨
      ∃ j ∈ Y, j ∉ X ∧ v X + v Y ≤ v (insert j (X.erase i)) + v (insert i (Y.erase j)))
    {p q : E → ℝ} (hp : ∀ i, p i ≤ q i) {X : Finset E}
    (hx : X ∈ ofValue (fun B ↦ v B - ∑ i ∈ B, p i) Set.univ)
    (att : (ofValue (fun B ↦ v B - ∑ i ∈ B, q i) Set.univ).Nonempty) :
    ∃ Y ∈ ofValue (fun B ↦ v B - ∑ i ∈ B, q i) Set.univ,
      ∀ i ∈ X, p i = q i → i ∈ Y := by
  apply exists_mem_ofValue_of_exchange hx att (fun i ↦ p i = q i)
  intro Y _ i hi he ho
  have h1 := sum_erase_add X p hi
  rcases ex X Y i hi ho with h | ⟨j, hj, hn, h⟩
  · refine ⟨X.erase i, trivial, insert i Y, trivial, mem_insert_self ..,
      fun k hk ↦ mem_insert_of_mem (mem_inter.mp hk).2, ?_⟩
    rw [sum_insert ho]
    linarith
  · refine ⟨insert j (X.erase i), trivial, insert i (Y.erase j), trivial,
      mem_insert_self .., ?_, ?_⟩
    · intro k hk
      obtain ⟨hkx, hky⟩ := mem_inter.mp hk
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun h ↦ hn (h ▸ hkx), hky⟩)
    · have h3 := sum_erase_add Y q hj
      rw [sum_insert (fun h ↦ hn (mem_erase.mp h).2),
        sum_insert (fun h ↦ ho (mem_erase.mp h).2)]
      linarith [hp j]

/-- Removing items from a finite offer, without a global finite item type.
The old demand may have been selected from an infinite menu. -/
theorem exists_mem_ofValue_of_restrictOffers (v : Finset E → ℝ)
    (ex : ∀ X Y : Finset E, ∀ i ∈ X, i ∉ Y →
      v X + v Y ≤ v (X.erase i) + v (insert i Y) ∨
      ∃ j ∈ Y, j ∉ X ∧ v X + v Y ≤ v (insert j (X.erase i)) + v (insert i (Y.erase j)))
    {A : Set E} {B X : Finset E} (sub : ∀ i ∈ B, i ∈ A)
    (hx : X ∈ ofValue v {U | ∀ i ∈ U, i ∈ A}) :
    ∃ Y ∈ ofValue v {U | U ⊆ B}, X ∩ B ⊆ Y := by
  have fin : Set.Finite {U | U ⊆ B} := by
    exact B.powerset.finite_toSet.subset fun _ h ↦ mem_powerset.mpr h
  have att : (ofValue v {U | U ⊆ B}).Nonempty :=
    maximizers_nonempty_of_finite (MathEconLib.Preferences.CompletePreference.ofUtility v)
      fin ⟨∅, empty_subset B⟩
  have old : ∀ i ∈ X, i ∈ A := ((mem_ofValue v).mp hx).1
  suffices h : ∃ Y ∈ ofValue v {U | U ⊆ B}, ∀ i ∈ X, i ∈ B → i ∈ Y by
    obtain ⟨Y, hy, ht⟩ := h
    exact ⟨Y, hy, fun i hi ↦ ht i (mem_inter.mp hi).1 (mem_inter.mp hi).2⟩
  apply exists_mem_ofValue_of_exchange hx att (fun i ↦ i ∈ B)
  intro Y hy i hi hb hn
  change Y ⊆ B at hy
  rcases ex X Y i hi hn with h | ⟨j,hj,hno,h⟩
  · exact ⟨X.erase i, fun k hk ↦ old k (mem_erase.mp hk).2, insert i Y,
      insert_subset hb hy, mem_insert_self .., fun k hk ↦
        mem_insert_of_mem (mem_inter.mp hk).2, h⟩
  refine ⟨insert j (X.erase i), ?_, insert i (Y.erase j),
    insert_subset hb ((erase_subset ..).trans hy), mem_insert_self .., ?_, h⟩
  · intro k hk
    rcases mem_insert.mp hk with eq | hk
    · exact eq.symm ▸ sub j (hy hj)
    exact old k (mem_erase.mp hk).2
  intro k hk
  obtain ⟨hkx,hky⟩ := mem_inter.mp hk
  exact mem_insert_of_mem (mem_erase.mpr ⟨fun h ↦ hno (h ▸ hkx), hky⟩)

end MathEconLib.Choice.ChoiceFunction
