/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.FiniteLP
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/-!
# Jointly profitable activity portfolios

Select a finite set of new activities and run them at nonnegative real scales.
A price system blocking a target must cover every selected column. Different
columns may be needed to rule out different price systems.

In the delivery example returns are negative costs and negative resource
rows encode minimum deliveries. A single incumbent bundle competes with
specialists. Fixed entry costs are outside the model.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.ActivityPortfolio

open Optimization.FiniteLP Finset

variable {R I J : Type*} [Fintype R] [Fintype I]

/-- Append just the selected columns to the incumbent technology. -/
def expand (A : Matrix R I ℝ) (D : Matrix R J ℝ) (s : Finset J) : Matrix R (I ⊕ ↥s) ℝ :=
  Matrix.of fun r => Sum.elim (A r) (fun j => D r j.val)

/-- An actual plan, using any mix of the incumbent and selected activities,
beats the target. The expanded value need not be finite. -/
def Beats (A : Matrix R I ℝ) (b : R → ℝ) (c : I → ℝ)
    (D : Matrix R J ℝ) (d : J → ℝ) (t : ℝ) (s : Finset J) : Prop :=
  ∃ y, Feasible (expand A D s) b y ∧ t < dotProduct (Sum.elim c (fun j => d j.val)) y

variable {A : Matrix R I ℝ} {b p : R → ℝ} {c x : I → ℝ} {D : Matrix R J ℝ}
  {d : J → ℝ} {t : ℝ} {s : Finset J}

omit [Fintype I] in
private theorem covers_expand :
    Covers (expand A D s) (Sum.elim c (fun j => d j.val)) p ↔
      Covers A c p ∧ ∀ j ∈ s, d j ≤ D.transpose.mulVec p j := by
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨⟨hp, fun i => h (.inl i)⟩, fun j hj => h (.inr ⟨j, hj⟩)⟩
  · rintro ⟨⟨hp, h⟩, hs⟩
    refine ⟨hp, ?_⟩
    rintro (i | j)
    · exact h i
    · exact hs _ j.property

omit [Fintype R] in
private theorem incumbent (hx : Feasible A b x) (D : Matrix R J ℝ) (s : Finset J) :
    Feasible (expand A D s) b (Sum.elim x 0) := by
  constructor
  · rintro (i | j)
    · exact hx.1 i
    · exact le_rfl
  · intro r
    simpa [Matrix.mulVec, dotProduct, expand, Fintype.sum_sum_type] using hx.2 r

/-- A single price vector certifies failure of the entire portfolio. -/
theorem blocked_iff (hx : Feasible A b x) :
    ¬ Beats A b c D d t s ↔
      ∃ p, Covers A c p ∧ dotProduct b p ≤ t ∧ ∀ j ∈ s, d j ≤ D.transpose.mulVec p j := by
  constructor
  · intro h
    obtain ⟨p, hp, ht⟩ := prices (c := Sum.elim c (fun j => d j.val)) (M := t)
      (incumbent hx D s) (fun y hy => le_of_not_gt fun h' => h ⟨y, hy, h'⟩)
    exact ⟨p, (covers_expand.mp hp).1, ht, (covers_expand.mp hp).2⟩
  · rintro ⟨p, hp, ht, hs⟩ ⟨y, hy, h⟩
    exact h.not_ge ((weak hy (covers_expand.mpr ⟨hp, hs⟩)).trans ht)

/-- Each low-bill price must underprice some selected column. There is no
requirement that a single column work for every price. -/
theorem beats_iff (hx : Feasible A b x) :
    Beats A b c D d t s ↔ ∀ p, Covers A c p → dotProduct b p ≤ t →
      ∃ j ∈ s, D.transpose.mulVec p j < d j := by
  rw [← not_not (a := Beats A b c D d t s), blocked_iff hx]
  push Not
  rfl

/-- To attain a specified target, exclude exactly the prices strictly below it.
In contrast, strict improvement also has to exclude prices at the target. -/
theorem reaches_iff (hx : Feasible A b x) :
    (∃ y, Feasible (expand A D s) b y ∧
      t ≤ dotProduct (Sum.elim c (fun j => d j.val)) y) ↔
      ∀ p, Covers A c p → dotProduct b p < t →
        ∃ j ∈ s, D.transpose.mulVec p j < d j := by
  constructor
  · rintro ⟨y, hy, ht⟩ p hp hl
    by_contra! hn
    exact hl.not_ge (ht.trans (weak hy (covers_expand.mpr ⟨hp, hn⟩)))
  · intro h
    by_contra! hn
    obtain ⟨y, p, hy, hp, he⟩ := strong (c := Sum.elim c (fun j => d j.val))
      (incumbent hx D s) ⟨t, fun z hz => (hn z hz).le⟩
    obtain ⟨hc, hs⟩ := covers_expand.mp hp
    obtain ⟨j, hj, hlt⟩ := h p hc (he ▸ hn y hy)
    exact hlt.not_ge (hs j hj)

/-- At an attained incumbent optimum only the old optimal prices matter. -/
theorem improves_iff (hx : Feasible A b x) :
    Beats A b c D d (dotProduct c x) s ↔
      ∀ p, Covers A c p → dotProduct b p = dotProduct c x →
        ∃ j ∈ s, D.transpose.mulVec p j < d j := by
  rw [beats_iff hx]
  exact ⟨fun h p hp he => h p hp he.le,
    fun h p hp hl => h p hp (le_antisymm hl (weak hx hp))⟩

/-- A smallest successful subset exists. For each of its members a price
system covers all the other selected activities but underprices that one. -/
theorem smallest (hx : Feasible A b x) (hs : Beats A b c D d t s) :
    ∃ m ⊆ s, Beats A b c D d t m ∧
      (∀ l ⊆ s, Beats A b c D d t l → m.card ≤ l.card) ∧
      ∀ j ∈ m, ∃ p, Covers A c p ∧ dotProduct b p ≤ t ∧
        D.transpose.mulVec p j < d j ∧
        ∀ k ∈ m, k ≠ j → d k ≤ D.transpose.mulVec p k := by
  classical
  let L := s.powerset.filter (Beats A b c D d t)
  have hn : L.Nonempty := ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hs⟩⟩
  obtain ⟨m, hm, hmin⟩ := L.exists_min_image card hn
  obtain ⟨hsub, hb⟩ := mem_filter.mp hm
  have hms := mem_powerset.mp hsub
  have least (l : Finset J) (hl : l ⊆ s) (h : Beats A b c D d t l) : m.card ≤ l.card :=
    hmin l (mem_filter.mpr ⟨mem_powerset.mpr hl, h⟩)
  refine ⟨m, hms, hb, least, fun j hj => ?_⟩
  have fail : ¬ Beats A b c D d t (m.erase j) := fun h =>
    (card_erase_lt_of_mem hj).not_ge (least _ ((erase_subset j m).trans hms) h)
  obtain ⟨p, hp, ht, hcov⟩ := (blocked_iff hx).mp fail
  refine ⟨p, hp, ht, ?_, fun k hk hne => hcov k (mem_erase.mpr ⟨hne, hk⟩)⟩
  obtain ⟨k, hk, hlt⟩ := (beats_iff hx).mp hb p hp ht
  by_cases he : k = j
  · exact he ▸ hlt
  · exact False.elim (hlt.not_ge (hcov k (mem_erase.mpr ⟨he, hk⟩)))

namespace Delivery

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- One incumbent unit supplies one of every food. Each specialist can supply
only its own food. Each row requires at least one unit through negative use. -/
def Saves (fee : F → ℝ) (s : Finset F) : Prop :=
  Beats (Matrix.of fun (_ : F) (_ : Unit) => (-1 : ℝ)) (fun _ => -1) (fun _ => -1)
    (Matrix.of fun i j => if i = j then -1 else 0) (fun j => -fee j) (-1) s

/-- Every proper subportfolio fails. With all suppliers available, the sum of
their individual fees must strictly undercut the incumbent's unit bill. -/
theorem saves_iff (fee : F → ℝ) (hf : ∀ i, 0 ≤ fee i) (s : Finset F) :
    Saves fee s ↔ s = univ ∧ (∑ i, fee i) < 1 := by
  have hx : Feasible (Matrix.of fun (_ : F) (_ : Unit) => (-1 : ℝ))
      (fun _ => -1) (fun _ => 1) := by
    simp [Feasible, Matrix.mulVec, dotProduct]
  have he : Saves fee s ↔ ∀ p : F → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      ∃ j ∈ s, fee j < p j := by
    unfold Saves
    conv_lhs =>
      arg 6
      rw [show (-1 : ℝ) = dotProduct (fun _ : Unit => (-1 : ℝ)) (fun _ => 1) by simp [dotProduct]]
    rw [improves_iff hx]
    simp only [Covers, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      neg_mul, one_mul, sum_neg_distrib, neg_le_neg_iff, forall_const, univ_unique,
      PUnit.default_eq_unit, mul_one, sum_const, card_singleton, one_smul, neg_inj, ite_mul,
      zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, neg_lt_neg_iff, and_imp]
    exact ⟨fun h p hp he => h p hp he.le he, fun h p hp _ => h p hp⟩
  rw [he]
  constructor
  · intro h
    constructor
    · apply eq_univ_of_forall
      intro i
      obtain ⟨j, hj, hj'⟩ := h (Pi.single i 1)
        (fun k => by simp [Pi.single_apply]; split <;> norm_num) (by simp [Pi.single_apply])
      by_cases hij : j = i
      · exact hij ▸ hj
      · rw [Pi.single_eq_of_ne hij] at hj'
        exact False.elim (hj'.not_ge (hf j))
    · by_contra! hh
      have hpos : 0 < ∑ i, fee i := zero_lt_one.trans_le hh
      obtain ⟨j, _, hj⟩ := h (fun i => fee i / ∑ k, fee k)
        (fun i => div_nonneg (hf i) hpos.le) (by rw [← sum_div, div_self hpos.ne'])
      exact hj.not_ge (div_le_self (hf j) hh)
  · rintro ⟨rfl, h⟩ p _ hp
    by_contra! hn
    exact h.not_ge (hp.ge.trans (sum_le_sum hn))

end Delivery

end MathEconLib.Examples.ActivityPortfolio
