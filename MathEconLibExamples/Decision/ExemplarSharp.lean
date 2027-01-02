/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Decision.ExemplarPanel
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# Attainment and sharpness for exemplar-based decisions

On the unit-tolerance panel, use one dense action and r isolated diagonals for each
other action. The isolated diagonals outweigh the dense action's entire rival score.
The same r profiles can serve all these actions because their feature blocks are disjoint.
The resulting finite optimum implies sharpness over unrestricted exemplar counts.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Decision.Exemplar

open Finset MathEconLib.Probability

variable {C H R : Type*} [Fintype C] [Fintype H] [Fintype R]

/-- One dense action and r hits in each remaining action attain the upper bound.
The injection specifies the selected exemplar indices and requires r ≤ m. -/
theorem panel_attained [Nonempty H] (d : C) (t₀ : R) (b : R → H) (hb : Function.Injective b) :
    ∃ (w : R → C → H → ℝ) (x : R → C × H → ℝ),
      (∀ t c e, 0 ≤ w t c e) ∧ (∀ t z, 0 ≤ x t z) ∧
      count (products w x) = Fintype.card H + (Fintype.card C - 1) * Fintype.card R := by
  classical
  let : Nonempty C := ⟨d⟩
  let L := leak (fun (_ : C) (_ : H) (_ : C × H) ↦ (1 : ℝ)) d
  have hL : 0 ≤ L := by
    refine sum_nonneg fun j _ ↦ sum_nonneg fun e _ ↦ ?_
    split <;> simp
  let w := fun t c e ↦ if c = d then (1 : ℝ) else if e = b t then L + 1 else 0
  let x := fun t (z : C × H) ↦
    if z.1 = d then (if t = t₀ then (1 : ℝ) else 0) else if z.2 = b t then 1 else 0
  have hw : ∀ t c e, 0 ≤ w t c e := by
    intro t c e
    unfold w
    split_ifs <;> linarith
  have hx : ∀ t z, 0 ≤ x t z := by
    intro t z
    unfold x
    split_ifs <;> simp
  let M := products w x
  have dense : ∀ e j, M d e (d, j) = 1 := by
    intro e j
    simp [M, products, w, x]
  have mass : leak M d = L := by simp [L, leak, dense]
  have zero : ∀ c, c ≠ d → leak M c = 0 := by
    intro c hc
    refine sum_eq_zero fun j _ ↦ sum_eq_zero fun e _ ↦ ?_
    split
    · rename_i he
      refine sum_eq_zero fun t _ ↦ ?_
      by_cases hj : j = b t
      · have hn : e ≠ b t := fun h ↦ he (h.trans hj.symm)
        simp [w, hc, hn]
      · simp [x, hc, hj]
    · rfl
  have all : covered M d = univ := by
    apply eq_univ_of_forall
    intro i
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold wins
    rw [sum_eq_zero fun c hc ↦ by
      have ne := (mem_erase.mp hc).1
      simp [panel_score, ne, zero c ne]]
    simp [panel_score, dense]
  have rest : ∀ c ∈ univ.erase d, Fintype.card R ≤ (covered M c).card := by
    intro c hc
    have ne := (mem_erase.mp hc).1
    have sub : univ.image b ⊆ covered M c := by
      intro i hi
      obtain ⟨t, _, rfl⟩ := mem_image.mp hi
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      unfold wins
      rw [sum_eq_single d]
      · have ht : L < w t c (b t) * x t (c, b t) := by simp [w, x, ne]
        have gt : L < M c (b t) (c, b t) :=
          ht.trans_le (single_le_sum (f := fun u ↦ w u c (b t) * x u (c, b t))
            (fun u _ ↦ mul_nonneg (hw u _ _) (hx u _)) (mem_univ t))
        simpa [panel_score, Ne.symm ne, mass] using gt
      · intro a ha had
        have hn := (mem_erase.mp ha).1
        simp [panel_score, hn, zero a had]
      · exact fun hn ↦ (hn (mem_erase.mpr ⟨Ne.symm ne, mem_univ _⟩)).elim
    simpa only [card_image_of_injective _ hb, card_univ] using card_le_card sub
  refine ⟨w, x, hw, hx, le_antisymm (panel_bound w x hw hx) ?_⟩
  change _ ≤ ∑ c, (covered M c).card
  rw [← sum_erase_add _ _ (mem_univ d), all, card_univ, add_comm]
  have h := sum_le_sum rest
  rw [sum_const, card_erase_of_mem (mem_univ d), card_univ, smul_eq_mul] at h
  omega

/-- Unit gains and a uniform prior translate the panel's counts to expected rewards. -/
theorem uniform_value [Nonempty C] [Nonempty H] (M : C → H → C × H → ℝ) :
    (FinDist.uniform (α := C × H)).expect (reward panel Prod.fst (fun _ ↦ 1) M) =
      (count M : ℝ) / (Fintype.card C * (Fintype.card H : ℝ)) := by
  classical
  rw [FinDist.expect_uniform, Fintype.expect_eq_sum_div_card, Fintype.card_prod,
    Nat.cast_mul, Fintype.sum_prod_type]
  congr 1
  unfold count
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro c _
  simp [reward, covered]

/-- For any fixed finite product budget, no fraction strictly above 1/k works
uniformly over the number of exemplars. The comparator is the free identity table. -/
theorem sharp [Nonempty C] (R : Type*) [Fintype R] (q : ℝ)
    (hq : 1 < q * Fintype.card C) :
    ∃ n : ℕ, ∀ (w : R → C → Fin (n + 1) → ℝ) (x : R → C × Fin (n + 1) → ℝ),
      (∀ t c e, 0 ≤ w t c e) → (∀ t z, 0 ≤ x t z) →
      (count (products w x) : ℝ) <
        q * count (identityTable : C → Fin (n + 1) → C × Fin (n + 1) → ℝ) := by
  classical
  let s : ℕ := (Fintype.card C - 1) * Fintype.card R
  obtain ⟨n, hn⟩ := exists_nat_gt ((s : ℝ) / (q * Fintype.card C - 1))
  refine ⟨n, fun w x hw hx ↦ ?_⟩
  have hr := (div_lt_iff₀ (sub_pos.mpr hq)).mp hn
  have upper : count (products w x) ≤ n + 1 + s := by
    simpa only [Fintype.card_fin, s] using panel_bound w x hw hx
  refine lt_of_le_of_lt (Nat.cast_le.mpr upper) ?_
  rw [free_count, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  linarith

/-- No larger factor works even for unit payoffs with an equiprobable FinDist prior. -/
theorem expected_sharp [Nonempty C] (R : Type*) [Fintype R] (q : ℝ)
    (hq : 1 < q * Fintype.card C) :
    ∃ n : ℕ, ∃ M : C → Fin (n + 1) → C × Fin (n + 1) → ℝ,
      (∀ c e j, 0 ≤ M c e j) ∧
      ∀ (w : R → C → Fin (n + 1) → ℝ) (x : R → C × Fin (n + 1) → ℝ),
        (∀ t c e, 0 ≤ w t c e) → (∀ t z, 0 ≤ x t z) →
        FinDist.uniform.expect (reward panel Prod.fst (fun _ ↦ 1) (products w x)) <
          q * FinDist.uniform.expect (reward panel Prod.fst (fun _ ↦ 1) M) := by
  obtain ⟨n, hn⟩ := sharp R q hq
  refine ⟨n, identityTable, ?_, ?_⟩
  · intro c e j
    unfold identityTable
    split <;> simp
  · intro w x hw hx
    rw [uniform_value, uniform_value, ← mul_div_assoc]
    have pos : 0 < (Fintype.card C : ℝ) * (Fintype.card (Fin (n + 1)) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
    exact (div_lt_div_iff_of_pos_right pos).mpr (hn w x hw hx)

end MathEconLib.Examples.Decision.Exemplar
