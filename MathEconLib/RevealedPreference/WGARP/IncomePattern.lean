/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.RevealedPreference.WGARP.Counterfactual

/-!
# Arbitrary income patterns in WGARP predictions

Fix three goods, unit counterfactual prices and a finite set of positive incomes.
Designate any subset as forbidden. A single WGARP history can exclude every
purchase at each forbidden income while permitting every budget-exhausting
purchase at each remaining income. All observed prices can be arbitrarily close
to one, and no observed bundle is on a tested budget boundary.

The construction puts three cyclic price rows just below each forbidden income.
Their average excludes the entire target simplex. Choosing a common perturbation
small enough keeps distinct income levels from interfering.

For background on empty W-demand see Victor H. Aguiar, Per Hjertstrand,
Roberto Serrano and Özgür Evren (2026), [A Rationalization of the Weak Axiom
of Revealed Preference](https://arxiv.org/abs/1906.00296).
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.RevealedPreference

namespace IncomePattern

private theorem margin (F : Finset (ℝ × ℝ)) (u : ℝ) (hu : 0 < u) :
    ∃ d : ℝ, 0 < d ∧ d < u ∧
      ∀ p ∈ F, 0 < p.2 → p.1 < p.2 → p.1 < (1 - 6 * d) * p.2 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨u / 2, by linarith, by linarith, by simp⟩
  | @insert p F _ ih =>
    obtain ⟨d, hd, hdu, H⟩ := ih
    by_cases e : 0 < p.2 ∧ p.1 < p.2
    · let r := (p.2 - p.1) / (12 * p.2)
      have hr : 0 < r := div_pos (sub_pos.mpr e.2) (by linarith [e.1])
      refine ⟨min d r, lt_min hd hr, lt_of_le_of_lt (min_le_left _ _) hdu, ?_⟩
      intro q hq hpos hlt
      rcases Finset.mem_insert.mp hq with he | hq
      · subst q
        have hh := (le_div_iff₀ (by linarith : 0 < 12 * p.2)).mp (min_le_right d r)
        linarith
      · have hh := mul_le_mul_of_nonneg_right (min_le_left d r) hpos.le
        linarith [H q hq hpos hlt]
    · refine ⟨d, hd, hdu, ?_⟩
      intro q hq hpos hlt
      rcases Finset.mem_insert.mp hq with he | hq
      · subst q
        exact (e ⟨hpos, hlt⟩).elim
      · exact H q hq hpos hlt

private def row (d : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then 1 else if j = i + 1 then 1 + d else 1 - 5 * d

private theorem bounds {d : ℝ} (hd : 0 < d) (i j : Fin 3) :
    1 - 5 * d ≤ row d i j ∧ row d i j ≤ 1 + d := by
  unfold row
  split_ifs <;> constructor <;> linarith

variable {S B : Finset ℝ} {d : ℝ}

private def sample (B : Finset ℝ) (hb : ∀ b ∈ B, 0 < b) (hd : 0 < d) (hu : d < 1 / 6) :
    Dataset 3 (↥B × Fin 3) where
  price t := row d t.2
  choice t := Pi.single t.2 ((1 - d) * t.1.val)
  price_pos t j := by linarith [(bounds hd t.2 j).1]
  choice_nonneg t j := by
    simp only [Pi.single_apply]
    split
    · exact mul_nonneg (by linarith) (hb _ t.1.property).le
    · exact le_rfl

private theorem consistent (hb : ∀ b ∈ B, 0 < b) (hd : 0 < d) (hu : d < 1 / 6)
    (sep : ∀ a ∈ B, ∀ b ∈ B, a < b → a < (1 - 6 * d) * b) :
    WGARP (sample B hb hd hu) := by
  have cross (a b : ↥B) (i j : Fin 3) (h : a.val < b.val) :
      a.val < row d i j * b.val := by
    have hpos := hb _ b.property
    have hle := mul_le_mul_of_nonneg_right (bounds hd i j).1 hpos.le
    linarith [sep _ a.property _ b.property h, mul_pos hd hpos]
  rintro ⟨a, i⟩ ⟨b, j⟩
  rw [expenditureGap_eq, expenditureGap_eq]
  simp only [expenditure, dot, sample, dotProduct_single]
  have diag (k : Fin 3) : row d k k = 1 := by simp [row]
  rw [diag, diag, one_mul, one_mul, mul_left_comm (row d j i), mul_left_comm (row d i j)]
  have hp : 0 < 1 - d := by linarith
  intro h
  have H := le_of_mul_le_mul_left (sub_nonneg.mp h) hp
  apply sub_nonpos.mpr
  apply mul_le_mul_of_nonneg_left _ hp.le
  rcases lt_trichotomy a.val b.val with hlt | he | hgt
  · exact (cross a b i j hlt).le
  · rw [he] at H ⊢
    have hb' := hb _ b.property
    have hh := le_of_mul_le_mul_right (H.trans (one_mul b.val).symm.le) hb'
    have hr : 1 ≤ row d i j := by
      have cyc : ∀ k l : Fin 3, k = l ∨ k = l + 1 ∨ l = k + 1 := by decide
      have hcyc := cyc i j
      unfold row at hh ⊢
      split_ifs at * <;> first | linarith | grind
    simpa using mul_le_mul_of_nonneg_right hr hb'.le
  · exact ((cross b a j i hgt).not_ge H).elim

private theorem characterize (hb : ∀ b ∈ B, 0 < b) (hd : 0 < d) (hu : d < 1 / 6)
    (hD : WGARP (sample B hb hd hu)) (w : ℝ) (hw : 0 < w)
    (low : ∀ b ∈ B, b < w → b < (1 - 6 * d) * w)
    (high : ∀ b ∈ B, w < b → w < (1 - 6 * d) * b)
    (x : Bundle 3) (hx : Nonnegative x) (ex : ∑ i, x i = w) :
    WGARP ((sample B hb hd hu).withUnitPurchase x hx) ↔ w ∉ B := by
  let D := sample B hb hd hu
  let E := D.withUnitPurchase x hx
  have newGap (b : ↥B) (i : Fin 3) :
      expenditureGap E none (some (b, i)) = w - (1 - d) * b.val := by
    rw [expenditureGap_eq]
    simp [E, D, Dataset.withUnitPurchase, expenditure, dot, dotProduct, sample,
      Pi.single_apply, ex]
  have oldGap (b : ↥B) (i : Fin 3) :
      expenditureGap E (some (b, i)) none = (1 - d) * b.val - dot (row d i) x := by
    rw [expenditureGap_eq]
    change dot (row d i) (Pi.single i ((1 - d) * b.val)) - _ = _
    rw [dot, dotProduct_single, show row d i i = 1 by simp [row], one_mul]
    rfl
  constructor
  · intro H hmem
    let b : ↥B := ⟨w, hmem⟩
    have test (i : Fin 3) : (1 - d) * w ≤ dot (row d i) x := by
      have hn : 0 ≤ expenditureGap E none (some (b, i)) := by
        rw [newGap]
        change 0 ≤ w - (1 - d) * w
        linarith [mul_pos hd hw]
      have hh : expenditureGap E (some (b, i)) none ≤ 0 := H _ _ hn
      rw [oldGap] at hh
      exact sub_nonpos.mp hh
    have total : dot (row d 0) x + dot (row d 1) x + dot (row d 2) x =
        (3 - 4 * d) * w := by
      rw [← ex]
      simp [dot, dotProduct, Fin.sum_univ_three, row, show (2 : Fin 3) + 1 = 0 by decide,
        show (1 : Fin 3) + 1 = 2 by decide]
      ring
    linarith [test 0, test 1, test 2, mul_pos hd hw]
  · intro hwB
    have pair (b : ↥B) (i : Fin 3) :
        expenditureGap E none (some (b, i)) < 0 ∨ expenditureGap E (some (b, i)) none < 0 := by
      rw [newGap, oldGap]
      have hpos := hb _ b.property
      rcases lt_or_gt_of_ne (show w ≠ b.val from fun e => hwB (e.symm ▸ b.property)) with h | h
      · left
        linarith [high _ b.property h, mul_pos hd hpos]
      · right
        have lower : (1 - 5 * d) * w ≤ dot (row d i) x := by
          rw [← ex, Finset.mul_sum]
          unfold dot dotProduct
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (bounds hd i j).1 (hx j)
        linarith [low _ b.property h, mul_pos hd hw, mul_pos hd hpos]
    change WGARP E
    rintro (_ | ⟨a, i⟩) (_ | ⟨b, j⟩) h
    · simp
    · exact ((pair b j).resolve_right (not_lt.mpr h)).le
    · exact ((pair a i).resolve_left (not_lt.mpr h)).le
    · exact hD (a, i) (b, j) h

end IncomePattern

open IncomePattern

/-- Any prescribed finite pattern of full and empty WGARP demand is attainable
with three goods. At unit prices each tested income permits either its entire
simplex or none of it. Prices can lie in any prescribed neighborhood of one,
with no affordability ties between old purchases and tested incomes. -/
theorem exists_wgarp_income_pattern (S B : Finset ℝ) (hS : ∀ w ∈ S, 0 < w)
    (hB : B ⊆ S) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Dataset 3 (↥B × Fin 3), WGARP D ∧
      (∀ t j, |D.price t j - 1| < ε) ∧
      (∀ w ∈ S, ∀ t, ∑ j, D.choice t j ≠ w) ∧
      ∀ w ∈ S, ∀ (x : Bundle 3) (hx : Nonnegative x), ∑ j, x j = w →
        (WGARP (D.withUnitPurchase x hx) ↔ w ∉ B) := by
  obtain ⟨d, hd, hsmall, H⟩ := margin (S ×ˢ S) (min (1 / 6) (ε / 5)) (by positivity)
  obtain ⟨hu, he⟩ := lt_min_iff.mp hsmall
  have sep (a : ℝ) (ha : a ∈ S) (b : ℝ) (hb : b ∈ S) (h : a < b) :
      a < (1 - 6 * d) * b :=
    H (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩) (hS b hb) h
  have hb : ∀ b ∈ B, 0 < b := fun b h => hS b (hB h)
  have hD := consistent hb hd hu (fun a ha b h => sep a (hB ha) b (hB h))
  refine ⟨sample B hb hd hu, hD, ?_, ?_, ?_⟩
  · intro t j
    change |row d t.2 j - 1| < ε
    obtain ⟨hl, hr⟩ := bounds hd t.2 j
    rw [abs_lt]
    constructor <;> linarith
  · intro w hw t
    simp only [sample, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hp := mul_pos hd (hb _ t.1.property)
    rcases lt_or_ge w t.1.val with h | h
    · linarith [sep w hw _ (hB t.1.property) h]
    · linarith
  · intro w hw x hx ex
    exact characterize hb hd hu hD w (hS _ hw) (fun b h => sep b (hB h) w hw)
      (fun b h => sep w hw b (hB h)) x hx ex

end MathEconLib.RevealedPreference
