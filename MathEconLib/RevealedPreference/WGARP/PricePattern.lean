/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.RevealedPreference.WGARP.TwoGoods

/-!
# Full and empty WGARP demand at arbitrary positive prices

Fix a positive price vector. In one or two dimensions, measuring quantities
in units of expenditure reduces nonemptiness to the unit-price result.
In higher dimensions, group spending into three accounts. Historical
purchases use one representative per account, while predictions may use
any goods. All cross-expenditures are preserved, including those involving
the proposed observation. Each prediction is tested separately.
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.RevealedPreference

variable {n m : ℕ} {T : Type*}

namespace PricePattern

private theorem congrWGARP (D : Dataset n T) (E : Dataset m T)
    (h : ∀ s t, expenditure D s (D.choice t) = expenditure E s (E.choice t)) :
    WGARP D ↔ WGARP E := by
  unfold WGARP
  simp only [expenditureGap_eq, h]

private theorem transport (D : Dataset n T) (E : Dataset m T)
    (p : Bundle n) (hp : ∀ i, 0 < p i) (x : Bundle n) (hx : Nonnegative x)
    (y : Bundle m) (hy : Nonnegative y)
    (old : ∀ s t, expenditure D s (D.choice t) = expenditure E s (E.choice t))
    (val : ∀ t, dot p (D.choice t) = ∑ i, E.choice t i)
    (price : ∀ s, expenditure D s x = expenditure E s y)
    (budget : dot p x = ∑ i, y i) :
    WGARP (D.withPurchase p hp x hx) ↔ WGARP (E.withUnitPurchase y hy) := by
  apply congrWGARP
  rintro (_ | s) (_ | t)
  · simpa [expenditure, Dataset.withPurchase, Dataset.withUnitPurchase, dot, dotProduct]
      using budget
  · simpa [expenditure, Dataset.withPurchase, Dataset.withUnitPurchase, dot, dotProduct]
      using val t
  · exact price s
  · exact old s t

private noncomputable def normalize (D : Dataset n T) (p : Bundle n) (hp : ∀ i, 0 < p i) :
    Dataset n T where
  price := fun t i => D.price t i / p i
  choice := fun t i => p i * D.choice t i
  price_pos := fun t i => div_pos (D.price_pos t i) (hp i)
  choice_nonneg := fun t i => mul_nonneg (hp i).le (D.choice_nonneg t i)

end PricePattern

open PricePattern

/-- With one or two goods any nonnegative income admits a prediction at
any positive prices, including when old purchases exhaust the new budget. -/
theorem exists_wgarp_withPurchase_of_le_two [Finite T] (hn : 0 < n) (hn' : n ≤ 2)
    (D : Dataset n T) (hD : WGARP D) (p : Bundle n) (hp : ∀ i, 0 < p i)
    (w : ℝ) (hw : 0 ≤ w) :
    ∃ (x : Bundle n) (hx : Nonnegative x), dot p x = w ∧ WGARP (D.withPurchase p hp x hx) := by
  let E := normalize D p hp
  have old (s t : T) : expenditure D s (D.choice t) = expenditure E s (E.choice t) := by
    unfold expenditure dot dotProduct
    apply Finset.sum_congr rfl
    intro i _
    change D.price s i * D.choice t i = D.price s i / p i * (p i * D.choice t i)
    rw [← mul_assoc, div_mul_cancel₀ _ (hp i).ne']
  have hE := (congrWGARP D E old).mp hD
  have ex : ∃ (y : Bundle n) (hy : Nonnegative y), ∑ i, y i = w ∧
      WGARP (E.withUnitPurchase y hy) := by
    rcases show n = 1 ∨ n = 2 by omega with rfl | rfl
    · exact exists_wgarp_withUnitPurchase_one E hE w hw
    · exact exists_wgarp_withUnitPurchase_two E hE w hw
  obtain ⟨y, hy, ey, ok⟩ := ex
  let x : Bundle n := fun i => y i / p i
  have hx : Nonnegative x := fun i => div_nonneg (hy i) (hp i).le
  have budget : dot p x = ∑ i, y i := by
    apply Finset.sum_congr rfl
    intro i _
    exact mul_div_cancel₀ _ (hp i).ne'
  refine ⟨x, hx, budget.trans ey, (transport D E p hp x hx y hy old
    (fun _ => rfl) ?_ budget).mpr ok⟩
  intro s
  unfold expenditure dot dotProduct
  apply Finset.sum_congr rfl
  intro i _
  change D.price s i * (y i / p i) = D.price s i / p i * y i
  ring

namespace PricePattern

variable (p : Bundle n) (f : Fin n → Fin 3) (g : Fin 3 → Fin n)

/-- Total expenditure in each group, including all nonrepresentative goods. -/
private def groupSpend (x : Bundle n) : Bundle 3 :=
  fun j => ∑ i, if f i = j then p i * x i else 0

private theorem grouped (q : Bundle 3) (x : Bundle n) :
    dot (fun i => q (f i) * p i) x = dot q (groupSpend p f x) := by
  simp only [dot, dotProduct, groupSpend, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  simp [mul_ite, mul_assoc]

private theorem total (x : Bundle n) : dot p x = ∑ j, groupSpend p f x j := by
  simpa [dot, dotProduct] using grouped p f (fun _ => 1) x

private noncomputable def splitGoods (hp : ∀ i, 0 < p i) (E : Dataset 3 T) : Dataset n T where
  price := fun t i => E.price t (f i) * p i
  choice := fun t i => ∑ j, if g j = i then E.choice t j / p i else 0
  price_pos := fun t i => mul_pos (E.price_pos t (f i)) (hp i)
  choice_nonneg := by
    intro t i
    apply Finset.sum_nonneg
    intro j _
    split
    · exact div_nonneg (E.choice_nonneg t j) (hp i).le
    · exact le_rfl

private theorem recover (hp : ∀ i, 0 < p i) (hfg : Function.LeftInverse f g)
    (E : Dataset 3 T) (t : T) :
    groupSpend p f ((splitGoods p f g hp E).choice t) = E.choice t := by
  funext k
  let q : Bundle 3 := fun j => if j = k then 1 else 0
  have h := (grouped p f q ((splitGoods p f g hp E).choice t)).symm
  have left (z : Bundle 3) : dot q z = z k := by simp [dot, dotProduct, q, ite_mul]
  rw [left] at h
  refine h.trans ?_
  simp only [dot, dotProduct, splitGoods, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite, hfg _, mul_div_cancel₀ _ (hp _).ne', q, ite_mul]

end PricePattern

/-- At any fixed positive prices, three observations per forbidden income
suffice in every dimension at least three. Relative historical prices may
be arbitrarily close to one, with no ties at any of the tested incomes. -/
theorem exists_wgarp_income_pattern_at_prices (hn : 3 ≤ n)
    (p : Bundle n) (hp : ∀ i, 0 < p i) (S B : Finset ℝ) (hS : ∀ w ∈ S, 0 < w)
    (hB : B ⊆ S) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Dataset n (↥B × Fin 3), WGARP D ∧
      (∀ t i, |D.price t i / p i - 1| < ε) ∧
      (∀ w ∈ S, ∀ t, dot p (D.choice t) ≠ w) ∧
      ∀ w ∈ S, ∀ (x : Bundle n) (hx : Nonnegative x), dot p x = w →
        (WGARP (D.withPurchase p hp x hx) ↔ w ∉ B) := by
  obtain ⟨E, hE, near, ties, pattern⟩ := exists_wgarp_income_pattern S B hS hB ε hε
  let g : Fin 3 → Fin n := Fin.castLE hn
  have inj : Function.Injective g := by
    intro i j h
    exact Fin.ext (congrArg (fun a : Fin n => a.val) h)
  let f := Function.invFun g
  have hfg : Function.LeftInverse f g := Function.leftInverse_invFun inj
  let D := splitGoods p f g hp E
  have old (s t : ↥B × Fin 3) :
      expenditure D s (D.choice t) = expenditure E s (E.choice t) := by
    exact (grouped p f (E.price s) (D.choice t)).trans
      (congrArg (dot (E.price s)) (recover p f g hp hfg E t))
  have val (t : ↥B × Fin 3) : dot p (D.choice t) = ∑ j, E.choice t j := by
    rw [total p f]
    exact congrArg (fun y : Bundle 3 => ∑ j, y j) (recover p f g hp hfg E t)
  refine ⟨D, (congrWGARP D E old).mpr hE, ?_, ?_, ?_⟩
  · intro t i
    change |E.price t (f i) * p i / p i - 1| < ε
    rw [mul_div_cancel_right₀ _ (hp i).ne']
    exact near t (f i)
  · intro w hw t
    rw [val]
    exact ties w hw t
  · intro w hw x hx ex
    have hy : Nonnegative (groupSpend p f x) := by
      intro j
      apply Finset.sum_nonneg
      intro i _
      split
      · exact mul_nonneg (hp i).le (hx i)
      · exact le_rfl
    exact (transport D E p hp x hx _ hy old val
      (fun s => grouped p f (E.price s) x) (total p f x)).trans
        (pattern w hw _ hy ((total p f x).symm.trans ex))

/-- For any given positive price vector, all finite full/empty patterns are
realizable by finite WGARP histories exactly when there are at least three goods. -/
theorem wgarp_income_patterns_iff (hn : 0 < n) (p : Bundle n) (hp : ∀ i, 0 < p i) :
    (∀ S B : Finset ℝ, (∀ w ∈ S, 0 < w) → B ⊆ S →
      ∃ (I : Type) (_ : Finite I) (D : Dataset n I), WGARP D ∧
        ∀ w ∈ S, ∀ (x : Bundle n) (hx : Nonnegative x), dot p x = w →
          (WGARP (D.withPurchase p hp x hx) ↔ w ∉ B)) ↔ 3 ≤ n := by
  constructor
  · intro H
    by_contra! h
    obtain ⟨I, hI, D, hD, bad⟩ := H {1} {1} (by simp) (by simp)
    obtain ⟨x, hx, e, ok⟩ := exists_wgarp_withPurchase_of_le_two hn (by omega) D hD p hp 1
      zero_le_one
    exact (bad 1 (by simp) x hx e).mp ok (by simp)
  · intro h S B hS hB
    obtain ⟨D, hD, _, _, H⟩ := exists_wgarp_income_pattern_at_prices h p hp S B hS hB 1
      zero_lt_one
    exact ⟨↥B × Fin 3, inferInstance, D, hD, H⟩

end MathEconLib.RevealedPreference
