/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Decision.Exemplar
import Mathlib.Tactic.NormNum

/-!
# An obstruction from multiple exemplars

An observation (c, i) matches only the diagonal coefficient i in the correct action c.
In each rival action it matches every off-diagonal coefficient in that action's block.
These are simultaneous unit-tolerance matches on one fixed training table. An action
with largest off-diagonal score limits all others to one correct observation per product.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Decision.Exemplar

open Finset
open scoped Classical

variable {C H R : Type*}

/-- Feature (d, j) separates exemplar j from the others in action d. -/
def training (d : C) (e : H) (z : C × H) : ℤ :=
  if z.1 = d then (if e = z.2 then 0 else 3) else 9

/-- An observation asks for the diagonal in its own block and off-diagonals elsewhere. -/
def query (i z : C × H) : ℤ :=
  if z.1 = i.1 then (if z.2 = i.2 then 0 else 6) else 3

/-- Match incidence for the sharpness family. -/
def panel (i : C × H) (d : C) (e : H) (z : C × H) : Prop :=
  z.1 = d ∧ (if d = i.1 then z.2 = i.2 ∧ e = z.2 else e ≠ z.2)

theorem panel_iff (i : C × H) (d : C) (e : H) (z : C × H) :
    panel i d e z ↔ |training d e z - query i z| ≤ 1 := by
  by_cases h : z.1 = d
  · by_cases hd : d = i.1 <;> by_cases he : e = z.2 <;> by_cases hz : z.2 = i.2 <;>
      norm_num [panel, training, query, h, hd, he, hz] <;> grind
  · by_cases hd : z.1 = i.1 <;> by_cases hz : z.2 = i.2 <;>
      norm_num [panel, training, query, h, hd, hz]

variable [Fintype C] [Fintype H]

/-- Total off-diagonal weight within an action's feature block. -/
def leak (M : C → H → C × H → ℝ) (d : C) : ℝ :=
  ∑ j, ∑ e, if e ≠ j then M d e (d, j) else 0

theorem panel_score (M : C → H → C × H → ℝ) (c d : C) (i : H) :
    score panel M (c, i) d = if d = c then M d i (d, i) else leak M d := by
  unfold score
  rw [Fintype.sum_prod_type, sum_eq_single d]
  · by_cases hd : d = c
    · subst d
      rw [sum_eq_single i]
      · simp [panel]
      · intro j _ hj
        simp [panel, hj]
      · simp
    · simp [panel, hd, leak]
  · intro b _ hb
    simp [panel, hb]
  · simp

/-- Observation indices correctly handled for action c. -/
def covered (M : C → H → C × H → ℝ) (c : C) : Finset H :=
  univ.filter fun i ↦ wins (score panel M (c, i)) c

/-- Total correct observations, each worth one unit. -/
def count (M : C → H → C × H → ℝ) : ℕ :=
  ∑ c, (covered M c).card

/-- Free coefficients can fit every observation. -/
def identityTable (d : C) (e : H) (z : C × H) : ℝ :=
  if z = (d, e) then 1 else 0

theorem free_count :
    count (identityTable : C → H → C × H → ℝ) = Fintype.card C * Fintype.card H := by
  have hl : ∀ d : C, leak (identityTable : C → H → C × H → ℝ) d = 0 := by
    intro d
    refine sum_eq_zero fun j _ ↦ sum_eq_zero fun e _ ↦ ?_
    by_cases h : e = j
    · simp [h]
    · simp [identityTable, Ne.symm h]
  have he : ∀ c : C, covered (identityTable : C → H → C × H → ℝ) c = univ := by
    intro c
    apply eq_univ_of_forall
    intro i
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold wins
    rw [sum_eq_zero fun d hd ↦ by simp [panel_score, (mem_erase.mp hd).1, hl]]
    simp [panel_score, identityTable]
  simp [count, he]

variable [Fintype R]

omit [Fintype C] in
/-- An index outside the row maximizers of all components contributes no more
on its diagonal than the off-diagonal mass of its own feature. -/
theorem missed_le_leak (w : R → C → H → ℝ) (x : R → C × H → ℝ)
    (hw : ∀ t d e, 0 ≤ w t d e) (hx : ∀ t j, 0 ≤ x t j)
    (c : C) (pick : R → H) (hp : ∀ t e, w t c e ≤ w t c (pick t))
    (i : H) (hi : i ∉ univ.image pick) :
    products w x c i (c, i) ≤ leak (products w x) c := by
  have nn : ∀ j e : H, 0 ≤ (if e ≠ j then products w x c e (c, j) else 0) := by
    intro j e
    split
    · exact sum_nonneg fun t _ ↦ mul_nonneg (hw t c e) (hx t _)
    · exact le_rfl
  unfold leak
  refine le_trans ?_ (single_le_sum (fun j _ ↦ sum_nonneg fun e _ ↦ nn j e) (mem_univ i))
  have eq : (∑ e, if e ≠ i then products w x c e (c, i) else 0) =
      ∑ t, ∑ e, if e ≠ i then w t c e * x t (c, i) else 0 := by
    symm
    rw [sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    by_cases h : e = i <;> simp [h, products]
  rw [eq]
  unfold products
  refine sum_le_sum fun t _ ↦ ?_
  have ne : pick t ≠ i := fun e ↦ hi (mem_image.mpr ⟨t, mem_univ _, e⟩)
  refine le_trans ?_ (single_le_sum (f := fun e ↦
    if e ≠ i then w t c e * x t (c, i) else 0) ?_ (mem_univ (pick t)))
  · simpa [ne] using mul_le_mul_of_nonneg_right (hp t i) (hx t (c, i))
  · intro e _
    split
    · exact mul_nonneg (hw t c e) (hx t _)
    · exact le_rfl

/-- Every action except one has at most r correct observations. -/
theorem other_bound [Nonempty H] (w : R → C → H → ℝ) (x : R → C × H → ℝ)
    (hw : ∀ t d e, 0 ≤ w t d e) (hx : ∀ t j, 0 ≤ x t j)
    (c d : C) (ne : c ≠ d) (hd : leak (products w x) c ≤ leak (products w x) d) :
    (covered (products w x) c).card ≤ Fintype.card R := by
  choose pick _hmem hp using fun t ↦ exists_max_image univ (w t c) univ_nonempty
  have sub : covered (products w x) c ⊆ univ.image pick := by
    intro i hi
    by_contra hn
    have low := missed_le_leak w x hw hx c pick (fun t e ↦ hp t e (mem_univ e)) i hn
    have pos : ∀ b e j, 0 ≤ products w x b e j :=
      fun b e j ↦ sum_nonneg fun t _ ↦ mul_nonneg (hw t b e) (hx t j)
    have hit := (mem_filter.mp hi).2
    unfold wins at hit
    have gt := lt_of_le_of_lt
      (single_le_sum (f := score panel (products w x) (c, i))
        (fun b _ ↦ score_nonneg panel pos (c, i) b)
        (mem_erase.mpr ⟨Ne.symm ne, mem_univ d⟩)) hit
    simp only [panel_score, Ne.symm ne, ↓reduceIte] at gt
    exact (not_lt_of_ge (low.trans hd)) gt
  exact (card_le_card sub).trans card_image_le

/-- The free table gets k m hits. Every r-product table gets at most m + (k-1) r. -/
theorem panel_bound [Nonempty C] [Nonempty H] (w : R → C → H → ℝ) (x : R → C × H → ℝ)
    (hw : ∀ t d e, 0 ≤ w t d e) (hx : ∀ t j, 0 ≤ x t j) :
    count (products w x) ≤ Fintype.card H + (Fintype.card C - 1) * Fintype.card R := by
  obtain ⟨d, _, best⟩ := exists_max_image univ (leak (products w x)) univ_nonempty
  unfold count
  rw [← sum_erase_add _ _ (mem_univ d), add_comm]
  refine Nat.add_le_add (card_le_univ _) ?_
  calc
    _ ≤ ∑ _c ∈ univ.erase d, Fintype.card R :=
      sum_le_sum fun c hc ↦ other_bound w x hw hx c d (mem_erase.mp hc).1 (best c (mem_univ c))
    _ = _ := by rw [sum_const, card_erase_of_mem (mem_univ d), card_univ, smul_eq_mul]

end MathEconLib.Examples.Decision.Exemplar
