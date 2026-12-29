/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.RevealedPreference.WGARP.Counterfactual
public import MathEconLib.RevealedPreference.WGARP.IncomePattern
import Mathlib.Analysis.Convex.Radon

/-!
# Nonempty WGARP demand with two goods

Parametrize the budget line by the quantity of good zero. Each affordable
observation imposes an interval constraint, possibly open at one end.
WGARP makes any two constraints compatible. One-dimensional Helly then
gives a purchase passing all tests, including ties at the new income.
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.RevealedPreference

variable {T : Type*}

namespace TwoGoods

private def cost (D : Dataset 2 T) (w : ℝ) (t : T) (z : ℝ) :=
  D.price t 0 * z + D.price t 1 * (w - z)

private def test (D : Dataset 2 T) (w : ℝ) (t : T) : Set ℝ :=
  {z | z ∈ Set.Icc 0 w ∧ expenditure D t (D.choice t) ≤ cost D w t z ∧
    (∑ i, D.choice t i < w → expenditure D t (D.choice t) < cost D w t z)}

private theorem convex_test (D : Dataset 2 T) (w : ℝ) (t : T) :
    Convex ℝ (test D w t) := by
  rintro x ⟨hx, lx, sx⟩ y ⟨hy, ly, sy⟩ a b ha hb hab
  have e : cost D w t (a • x + b • y) = a * cost D w t x + b * cost D w t y := by
    simp only [cost, smul_eq_mul]
    linear_combination -D.price t 1 * w * hab
  refine ⟨convex_Icc _ _ hx hy ha hb hab, ?_, ?_⟩
  · rw [e]
    exact (convex_Ici (𝕜 := ℝ) (expenditure D t (D.choice t))
      (x := cost D w t x) (y := cost D w t y) lx ly ha hb hab)
  · intro h
    rw [e]
    exact (convex_Ioi (𝕜 := ℝ) (expenditure D t (D.choice t))
      (x := cost D w t x) (y := cost D w t y) (sx h) (sy h) ha hb hab)

/-- Spend the slack of purchase s on good one. If t values s at least as
highly as its own purchase, this works unless only t is strictly affordable on
the new budget and the expenditures at t tie. -/
private theorem topUp (D : Dataset 2 T) (w : ℝ) (s t : T)
    (hs : ∑ i, D.choice s i ≤ w)
    (h : expenditure D t (D.choice t) ≤ expenditure D t (D.choice s))
    (he : expenditure D t (D.choice t) = expenditure D t (D.choice s) →
      ∑ i, D.choice t i < w → ∑ i, D.choice s i < w) :
    D.choice s 0 ∈ test D w t := by
  have e : cost D w t (D.choice s 0) = expenditure D t (D.choice s) +
      D.price t 1 * (w - ∑ i, D.choice s i) := by
    simp only [cost, expenditure, dot, dotProduct, Fin.sum_univ_two]
    ring
  have hl := mul_nonneg (D.price_pos t 1).le (sub_nonneg.mpr hs)
  refine ⟨⟨D.choice_nonneg s 0, ?_⟩, ?_, ?_⟩
  · rw [Fin.sum_univ_two] at hs
    exact (le_add_of_nonneg_right (D.choice_nonneg s 1)).trans hs
  · rw [e]
    exact h.trans (le_add_of_nonneg_right hl)
  · intro ht
    rw [e]
    rcases h.eq_or_lt with tie | strict
    · exact tie.trans_lt (lt_add_of_pos_right _ (mul_pos (D.price_pos t 1)
        (sub_pos.mpr (he tie ht))))
    · exact strict.trans_le (le_add_of_nonneg_right hl)

private theorem pair (D : Dataset 2 T) (hD : WGARP D) (w : ℝ) (s t : T)
    (hs : ∑ i, D.choice s i ≤ w) (ht : ∑ i, D.choice t i ≤ w) :
    ∃ z, z ∈ test D w s ∧ z ∈ test D w t := by
  have own (i : T) (hi : ∑ j, D.choice i j ≤ w) :=
    topUp D w i i hi le_rfl (fun _ => id)
  rcases lt_or_ge (expenditure D t (D.choice t)) (expenditure D t (D.choice s)) with h | h
  · exact ⟨_, own s hs, topUp D w s t hs h.le (fun e => (h.ne e).elim)⟩
  have k := hD s t
  rw [expenditureGap_eq, expenditureGap_eq, sub_nonneg, sub_nonpos] at k
  rcases (k h).lt_or_eq with l | l
  · exact ⟨_, topUp D w t s ht l.le (fun e => (l.ne e).elim), own t ht⟩
  have r := hD t s
  rw [expenditureGap_eq, expenditureGap_eq, sub_nonneg, sub_nonpos] at r
  by_cases a : ∑ i, D.choice s i < w
  · exact ⟨_, own s hs, topUp D w s t hs (r l.ge) (fun _ _ => a)⟩
  · exact ⟨_, topUp D w t s ht l.le (fun _ b => (a b).elim), own t ht⟩

private theorem feasible [Finite T] (D : Dataset 2 T) (hD : WGARP D) (w : ℝ) (hw : 0 ≤ w) :
    ∃ z ∈ Set.Icc 0 w, ∀ t, ∑ i, D.choice t i ≤ w → z ∈ test D w t := by
  classical
  let _ := Fintype.ofFinite T
  let A := Finset.univ.filter fun t => ∑ i, D.choice t i ≤ w
  have mem (t : T) : t ∈ A ↔ ∑ i, D.choice t i ≤ w := by simp [A]
  by_cases hA : A.Nonempty
  · have H : (⋂ t ∈ A, test D w t).Nonempty := by
      apply Convex.helly_theorem' (𝕜 := ℝ) (fun t _ => convex_test D w t)
      intro I sub card
      simp only [Module.finrank_self] at card
      have h (t : T) (ht : t ∈ I) := (mem t).mp (sub ht)
      rcases show I.card = 0 ∨ I.card = 1 ∨ I.card = 2 by omega with e | e | e
      · simp [Finset.card_eq_zero.mp e]
      · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp e
        exact ⟨D.choice s 0, Set.mem_iInter₂.mpr (by
          intro t ht
          obtain rfl := Finset.mem_singleton.mp ht
          exact topUp D w t t (h t ht) le_rfl (fun _ => id))⟩
      · obtain ⟨s, t, _, rfl⟩ := Finset.card_eq_two.mp e
        obtain ⟨z, hz, hz'⟩ := pair D hD w s t (h s (by simp)) (h t (by simp))
        exact ⟨z, by simp [hz, hz']⟩
    obtain ⟨z, hz⟩ := H
    obtain ⟨s, hs⟩ := hA
    have all := Set.mem_iInter₂.mp hz
    exact ⟨z, (all s hs).1, fun t ht => all t ((mem t).mpr ht)⟩
  · exact ⟨0, ⟨le_rfl, hw⟩, fun t ht => (hA ⟨t, (mem t).mpr ht⟩).elim⟩

end TwoGoods

private theorem extend {n : ℕ} (D : Dataset n T) (hD : WGARP D)
    (x : Bundle n) (hx : Nonnegative x) (w : ℝ) (e : ∑ i, x i = w)
    (H : ∀ t, ∑ i, D.choice t i ≤ w → expenditure D t (D.choice t) ≤ expenditure D t x ∧
      (∑ i, D.choice t i < w → expenditure D t (D.choice t) < expenditure D t x)) :
    WGARP (D.withUnitPurchase x hx) := by
  change WGARP (D.withPurchase 1 (fun _ ↦ zero_lt_one) x hx)
  rw [wgarp_withPurchase_iff D hD]
  simpa only [dot, dotProduct, Pi.one_apply, one_mul, e] using H

/-- With two goods every nonnegative income admits a WGARP extension of
a finite WGARP history at unit prices. No genericity assumption is needed. -/
theorem exists_wgarp_withUnitPurchase_two [Finite T] (D : Dataset 2 T) (hD : WGARP D)
    (w : ℝ) (hw : 0 ≤ w) :
    ∃ (x : Bundle 2) (hx : Nonnegative x), ∑ i, x i = w ∧ WGARP (D.withUnitPurchase x hx) := by
  obtain ⟨z, hz, H⟩ := TwoGoods.feasible D hD w hw
  let x : Bundle 2 := ![z, w - z]
  have hx : Nonnegative x := by
    intro i
    fin_cases i
    · exact hz.1
    · exact sub_nonneg.mpr hz.2
  have e : ∑ i, x i = w := by simp [Fin.sum_univ_two, x]
  refine ⟨x, hx, e, extend D hD x hx w e ?_⟩
  intro t ht
  have eq : expenditure D t x = TwoGoods.cost D w t z := by
    simp [expenditure, dot, dotProduct, Fin.sum_univ_two, x, TwoGoods.cost]
  rw [eq]
  exact (H t ht).2

/-- With one good the unique boundary purchase works even for infinite histories. -/
theorem exists_wgarp_withUnitPurchase_one (D : Dataset 1 T) (hD : WGARP D)
    (w : ℝ) (hw : 0 ≤ w) :
    ∃ (x : Bundle 1) (hx : Nonnegative x), ∑ i, x i = w ∧ WGARP (D.withUnitPurchase x hx) := by
  let x : Bundle 1 := fun _ => w
  have hx : Nonnegative x := fun _ => hw
  have e : ∑ i, x i = w := by simp [x]
  refine ⟨x, hx, e, extend D hD x hx w e ?_⟩
  intro t ht
  simp only [Fin.sum_univ_one, expenditure, dot, dotProduct, x] at ht ⊢
  exact ⟨mul_le_mul_of_nonneg_left ht (D.price_pos t 0).le,
    fun h => mul_lt_mul_of_pos_left h (D.price_pos t 0)⟩

/-- Three is the least positive number of goods realizing every finite
full/empty pattern. The lower bound allows any finite number of observations,
arbitrary positive historical prices and affordability ties. -/
theorem isLeast_wgarp_income_pattern :
    IsLeast {n : ℕ | 0 < n ∧ ∀ S B : Finset ℝ, (∀ w ∈ S, 0 < w) → B ⊆ S →
      ∃ (I : Type) (_ : Finite I) (D : Dataset n I), WGARP D ∧
        ∀ w ∈ S, ∀ (x : Bundle n) (hx : Nonnegative x), ∑ j, x j = w →
          (WGARP (D.withUnitPurchase x hx) ↔ w ∉ B)} 3 := by
  constructor
  · refine ⟨by decide, ?_⟩
    intro S B hS hB
    obtain ⟨D, hD, _, _, H⟩ := exists_wgarp_income_pattern S B hS hB 1 zero_lt_one
    exact ⟨↥B × Fin 3, inferInstance, D, hD, H⟩
  · rintro n ⟨hn, H⟩
    by_contra! h
    obtain ⟨I, hI, D, hD, bad⟩ := H {1} {1} (by simp) (by simp)
    have ex : ∃ (x : Bundle n) (hx : Nonnegative x), ∑ i, x i = 1 ∧
        WGARP (D.withUnitPurchase x hx) := by
      rcases show n = 1 ∨ n = 2 by omega with rfl | rfl
      · exact exists_wgarp_withUnitPurchase_one D hD 1 zero_le_one
      · exact exists_wgarp_withUnitPurchase_two D hD 1 zero_le_one
    obtain ⟨x, hx, e, ok⟩ := ex
    exact (bad 1 (by simp) x hx e).mp ok (by simp)

end MathEconLib.RevealedPreference
