/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.RevealedPreference.WGARP.Basic
import Mathlib.Analysis.Convex.Radon
import Mathlib.Data.Finset.Option

/-!
# Sharp observation bound for failures of counterfactual demand under WGARP

When a new budget strictly affords every old purchase, a bundle on its boundary
passes WGARP exactly when it lies strictly outside every old budget. In a finite
history it suffices to solve these strict inequalities on each subhistory of
at most as many observations as goods. The prediction may vary by subhistory. For each
`n ≥ 3` we construct a WGARP history of `n` observations in `n` goods where no
bundle passes, yet removing any one observation restores a feasible prediction.

Victor H. Aguiar, Per Hjertstrand, Roberto Serrano and Özgür Evren (2026),
[A Rationalization of the Weak Axiom of Revealed Preference](https://arxiv.org/abs/1906.00296),
study empty W-demand. Here the focus is the size of a minimal obstruction.
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.RevealedPreference

variable {n : ℕ} {T : Type*}

/-- Add a purchase at positive prices, using `none` for the new observation. -/
def Dataset.withPurchase (D : Dataset n T) (p : Bundle n) (hp : ∀ i, 0 < p i)
    (x : Bundle n) (hx : Nonnegative x) :
    Dataset n (Option T) where
  price := fun t ↦ t.elim p D.price
  choice := fun t ↦ t.elim x D.choice
  price_pos := by
    rintro (_ | t) i
    · exact hp i
    · exact D.price_pos t i
  choice_nonneg := by
    rintro (_ | t) i
    · exact hx i
    · exact D.choice_nonneg t i

/-- Add a purchase at unit prices, using `none` for the new observation. -/
def Dataset.withUnitPurchase (D : Dataset n T) (x : Bundle n) (hx : Nonnegative x) :
    Dataset n (Option T) :=
  D.withPurchase 1 (fun _ ↦ zero_lt_one) x hx

/-- A new purchase preserves WGARP exactly when, at the prices of each affordable old
purchase, its expenditure is at least that of the old purchase. The comparison is strict
when the old purchase is strictly affordable at the new prices. -/
theorem wgarp_withPurchase_iff (D : Dataset n T) (hD : WGARP D)
    (p : Bundle n) (hp : ∀ i, 0 < p i) (x : Bundle n) (hx : Nonnegative x) :
    WGARP (D.withPurchase p hp x hx) ↔
      ∀ t, dot p (D.choice t) ≤ dot p x →
        expenditure D t (D.choice t) ≤ expenditure D t x ∧
          (dot p (D.choice t) < dot p x →
            expenditure D t (D.choice t) < expenditure D t x) := by
  let E := D.withPurchase p hp x hx
  have newGap (t : T) : expenditureGap E none (some t) = dot p x - dot p (D.choice t) :=
    expenditureGap_eq E _ _
  have oldGap (t : T) : expenditureGap E (some t) none =
      expenditure D t (D.choice t) - expenditure D t x :=
    expenditureGap_eq E _ _
  change WGARP E ↔ _
  constructor
  · intro H t hle
    have hn : 0 ≤ expenditureGap E none (some t) := by
      rw [newGap]
      exact sub_nonneg.mpr hle
    have ho := H (some t) none hn
    rw [oldGap] at ho
    refine ⟨sub_nonpos.mp ho, ?_⟩
    intro hlt
    by_contra! hge
    have hg : 0 ≤ expenditureGap E (some t) none := by
      rw [oldGap]
      exact sub_nonneg.mpr hge
    have hn' := H none (some t) hg
    rw [newGap] at hn'
    exact hlt.not_ge (sub_nonpos.mp hn')
  · rintro H (_ | s) (_ | t) h
    · simp
    · rw [oldGap] at h
      rw [newGap]
      apply sub_nonpos.mpr
      by_contra! hlt
      exact ((H t hlt.le).2 hlt).not_ge (sub_nonneg.mp h)
    · rw [newGap] at h
      rw [oldGap]
      exact sub_nonpos.mpr (H s (sub_nonneg.mp h)).1
    · exact hD s t h

/-- With all old purchases strictly affordable, only the old-budget tests remain. -/
theorem wgarp_withUnitPurchase_iff (D : Dataset n T) (hD : WGARP D)
    (x : Bundle n) (hx : Nonnegative x)
    (h : ∀ t, ∑ i, D.choice t i < ∑ i, x i) :
    WGARP (D.withUnitPurchase x hx) ↔
      ∀ t, expenditure D t (D.choice t) < expenditure D t x := by
  rw [Dataset.withUnitPurchase, wgarp_withPurchase_iff D hD]
  simp only [dot, dotProduct, Pi.one_apply, one_mul]
  exact ⟨fun H t ↦ (H t (h t).le).2 (h t), fun H t _ ↦ ⟨(H t).le, fun _ ↦ H t⟩⟩

/-- In a finite WGARP history strictly affordable at the proposed unit-price budget,
it suffices to find a possibly different prediction for every set of at most `n`
observations. Helly's extra slot is used by the budget simplex. -/
theorem exists_wgarp_withUnitPurchase_iff [Finite T] [NeZero n]
    (D : Dataset n T) (hD : WGARP D) (w : ℝ) (h : ∀ t, ∑ i, D.choice t i < w) :
    (∃ (x : Bundle n) (hx : Nonnegative x), ∑ i, x i = w ∧ WGARP (D.withUnitPurchase x hx)) ↔
      ∀ I : Finset T, I.card ≤ n → ∃ x : Bundle n, Nonnegative x ∧ ∑ i, x i = w ∧
        ∀ t ∈ I, expenditure D t (D.choice t) < expenditure D t x := by
  classical
  let := Fintype.ofFinite T
  constructor
  · rintro ⟨x, hx, hw, H⟩ I _
    rw [wgarp_withUnitPurchase_iff D hD x hx (by rw [hw]; exact h)] at H
    exact ⟨x, hx, hw, fun t _ => H t⟩
  intro localTest
  let F : Option T → Set (Bundle n)
    | none => {x | Nonnegative x ∧ ∑ i, x i = w}
    | some t => {x | expenditure D t (D.choice t) < expenditure D t x}
  have hc : ∀ i ∈ Finset.univ, Convex ℝ (F i) := by
    rintro (_ | t) _
    · rintro x ⟨hx, ex⟩ y ⟨hy, ey⟩ a b ha hb hab
      refine ⟨add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, ex, ey, ← add_mul, hab, one_mul]
    · apply convex_halfSpace_gt (f := expenditure D t)
      exact ⟨fun x y => dotProduct_add (D.price t) x y, fun a x => dotProduct_smul a (D.price t) x⟩
  have hall : (⋂ i ∈ Finset.univ, F i).Nonempty := by
    apply Convex.helly_theorem' hc
    intro I _ hI
    by_cases e : none ∈ I
    · have hcard : I.eraseNone.card ≤ n := by
        rw [Finset.card_eraseNone_of_mem e]
        simp [Bundle] at hI
        omega
      obtain ⟨x, hx, hw, H⟩ := localTest _ hcard
      refine ⟨x, Set.mem_iInter₂.mpr ?_⟩
      rintro (_ | t) ht
      · exact ⟨hx, hw⟩
      · exact H t (Finset.mem_eraseNone.mpr ht)
    · refine ⟨fun _ => w, Set.mem_iInter₂.mpr ?_⟩
      rintro (_ | t) ht
      · exact (e ht).elim
      · change expenditure D t (D.choice t) < expenditure D t (fun _ => w)
        unfold expenditure dot dotProduct
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro i _
        apply mul_lt_mul_of_pos_left _ (D.price_pos t i)
        exact lt_of_le_of_lt (Finset.single_le_sum (f := D.choice t)
          (fun j _ => D.choice_nonneg t j) (Finset.mem_univ i)) (h t)
  obtain ⟨x, hx⟩ := hall
  have hx' : Nonnegative x ∧ ∑ i, x i = w := Set.mem_iInter₂.mp hx none (Finset.mem_univ _)
  refine ⟨x, hx'.1, hx'.2, ?_⟩
  rw [wgarp_withUnitPurchase_iff D hD x hx'.1 (by rw [hx'.2]; exact h)]
  exact fun t => Set.mem_iInter₂.mp hx (some t) (Finset.mem_univ _)

namespace Counterfactual

private def nextGood (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

private theorem step (i : Fin n) : (nextGood i).val = i.val + 1 ∨
    ((nextGood i).val = 0 ∧ i.val + 1 = n) := by
  unfold nextGood
  split
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, by omega⟩

private theorem distinct (hn : 3 ≤ n) (i : Fin n) : nextGood i ≠ i := by
  have := step i
  omega

private theorem noReturn (hn : 3 ≤ n) (i : Fin n) : nextGood (nextGood i) ≠ i := by
  have h := step i
  have h' := step (nextGood i)
  omega

private theorem injective (i j : Fin n) (h : nextGood i = nextGood j) : i = j := by
  have hi := step i
  have hj := step j
  omega

-- Row i buys the next good. Only good i is cheap, so a strict comparison
-- between distinct observations can only follow the cycle in one direction.
private def history (hn : 3 ≤ n) : Dataset n (Fin n) where
  price i j := if j = i then 1 else if j = nextGood i then 2 * n - 1 else 2 * n
  choice i := Pi.single (nextGood i) (4 * (n : ℝ))
  price_pos := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    intro i j
    split_ifs <;> linarith
  choice_nonneg := by
    intro i j
    simp only [Pi.single_apply]
    split <;> positivity

private theorem cost (hn : 3 ≤ n) (i j : Fin n) :
    expenditure (history hn) i ((history hn).choice j) =
      (history hn).price i (nextGood j) * (4 * n) := by
  simp [expenditure, dot, dotProduct, history, Pi.single_apply]

private theorem own (hn : 3 ≤ n) (i : Fin n) :
    expenditure (history hn) i ((history hn).choice i) = (2 * n - 1 : ℝ) * (4 * n) := by
  rw [cost]
  simp [history, distinct hn]

private theorem consistent (hn : 3 ≤ n) : WGARP (history hn) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have expensive (i j : Fin n) (hne : i ≠ j) (h : nextGood j ≠ i) :
      expenditureGap (history hn) i j < 0 := by
    rw [expenditureGap_eq, own, cost]
    have h' : nextGood j ≠ nextGood i := fun e => hne (injective _ _ e).symm
    simp only [history, ite_eq_right h, ite_eq_right h']
    linarith
  intro s t h
  by_cases e : s = t
  · subst t
    simp
  have he : nextGood s = t := by_contra fun ne => (expensive t s (Ne.symm e) ne).not_ge h
  subst t
  exact (expensive s _ e (noReturn hn s)).le

private theorem blocked (hn : 3 ≤ n) (x : Bundle n) (hx : Nonnegative x)
    (hw : ∑ i, x i = 4 * (n : ℝ) + 1) :
    ¬ ∀ i, expenditure (history hn) i ((history hn).choice i) <
      expenditure (history hn) i x := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  -- One coordinate reaches four units. The corresponding discount alone
  -- puts this prediction inside that old budget.
  obtain ⟨i, hi⟩ : ∃ i, 4 ≤ x i := by
    by_contra! h
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (h j).le)
    rw [hw] at hh
    simp at hh
    linarith
  have bound : expenditure (history hn) i x ≤
      ∑ j, (2 * (n : ℝ) * x j - if j = i then (2 * n - 1) * x i else 0) := by
    unfold expenditure dot dotProduct
    apply Finset.sum_le_sum
    intro j _
    change (history hn).price i j * x j ≤ _
    by_cases e : j = i
    · subst j
      simp [history]
      linarith
    · simp only [history, ite_eq_right e, sub_zero]
      apply mul_le_mul_of_nonneg_right _ (hx j)
      split <;> linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw] at bound
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at bound
  intro h
  specialize h i
  rw [own] at h
  nlinarith [mul_nonneg (show 0 ≤ 2 * (n : ℝ) - 1 by linarith) (sub_nonneg.mpr hi)]

end Counterfactual

open Counterfactual

/-- Every old budget can be indispensable to an empty W-demand set. The final
witness works simultaneously for all observations except the one removed. -/
theorem exists_minimal_empty_unit_demand (hn : 3 ≤ n) :
    ∃ (D : Dataset n (Fin n)) (w : ℝ), WGARP D ∧
      (∀ i, ∑ j, D.choice i j < w) ∧
      (∀ (x : Bundle n) (hx : Nonnegative x), ∑ j, x j = w →
        ¬ WGARP (D.withUnitPurchase x hx)) ∧
      ∀ k, ∃ x : Bundle n, Nonnegative x ∧ ∑ j, x j = w ∧
        ∀ i, i ≠ k → expenditure D i (D.choice i) < expenditure D i x := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have cheap (i : Fin n) : ∑ j, (history hn).choice i j < 4 * (n : ℝ) + 1 := by
    simp [history, Pi.single_apply]
  refine ⟨history hn, 4 * (n : ℝ) + 1, consistent hn, cheap, ?_, ?_⟩
  · intro x hx hw
    rw [wgarp_withUnitPurchase_iff _ (consistent hn) _ _ (by rw [hw]; exact cheap)]
    exact blocked hn x hx hw
  · intro k
    refine ⟨Pi.single k (4 * (n : ℝ) + 1), ?_, ?_, ?_⟩
    · intro j
      change 0 ≤ (Pi.single k (4 * (n : ℝ) + 1) : Bundle n) j
      simp only [Pi.single_apply]
      split <;> positivity
    · simp [Pi.single_apply]
    · intro i hi
      rw [own]
      simp [expenditure, dot, dotProduct, Pi.single_apply, history, Ne.symm hi]
      split <;> linarith

end MathEconLib.RevealedPreference
