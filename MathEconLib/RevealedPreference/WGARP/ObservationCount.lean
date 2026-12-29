/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.RevealedPreference.WGARP.PricePattern

/-!
# Sharp observation cost of full and empty WGARP demand

At fixed prices, a move from full to empty demand requires three historical
purchases whose costs lie in the intervening half-open interval. Earlier
purchases cannot obstruct any prediction after a full budget, and any two
newly affordable purchases admit a common prediction. Alternating budgets
force these triples to be disjoint. The construction in `PricePattern`
attains the resulting worst-case bound in every dimension at least three.
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.RevealedPreference

variable {n : ℕ} {T : Type*}

namespace ObservationCount

variable (D : Dataset n T) (p : Bundle n) (w : ℝ)

private def passes (t : T) (x : Bundle n) : Prop :=
  expenditure D t (D.choice t) ≤ expenditure D t x ∧
    (dot p (D.choice t) < w → expenditure D t (D.choice t) < expenditure D t x)

private theorem tests (hD : WGARP D) (hp : ∀ i, 0 < p i)
    (x : Bundle n) (hx : Nonnegative x) (e : dot p x = w) :
    WGARP (D.withPurchase p hp x hx) ↔
      ∀ t, dot p (D.choice t) ≤ w → passes D p w t x := by
  simpa only [passes, e] using wgarp_withPurchase_iff D hD p hp x hx

/-- Spend the slack of any affordable purchase on a single good. -/
private theorem fill (hn : 0 < n) (hp : ∀ i, 0 < p i)
    (y : Bundle n) (hy : Nonnegative y) (h : dot p y ≤ w) :
    ∃ x : Bundle n, Nonnegative x ∧ dot p x = w ∧ y ≤ x ∧ (dot p y < w → y < x) := by
  let i : Fin n := ⟨0, hn⟩
  let z : Bundle n := Pi.single i ((w - dot p y) / p i)
  have hz : Nonnegative z := by
    intro j
    simp only [z, Pi.single_apply, Pi.zero_apply]
    split
    · exact div_nonneg (sub_nonneg.mpr h) (hp i).le
    · exact le_rfl
  have e : dot p (y + z) = w := by
    rw [dot, dotProduct_add]
    have ez : dot p z = w - dot p y := by
      simp [z, dot, dotProduct, Pi.single_apply, mul_ite, mul_div_cancel₀ _ (hp i).ne']
    change dot p y + dot p z = w
    rw [ez, add_sub_cancel]
  have l : y ≤ y + z := le_add_of_nonneg_right hz
  refine ⟨y + z, hy.trans l, e, l, fun lt => l.lt_of_ne ?_⟩
  intro eq
  exact lt.ne ((congrArg (dot p) eq).trans e)

private theorem pair (hn : 0 < n) (hp : ∀ i, 0 < p i) (hD : WGARP D)
    (s t : T) (hs : dot p (D.choice s) ≤ w) (ht : dot p (D.choice t) ≤ w) :
    ∃ x : Bundle n, Nonnegative x ∧ dot p x = w ∧ passes D p w s x ∧ passes D p w t x := by
  have win (a b : T) (ha : dot p (D.choice a) ≤ w)
      (h : expenditure D b (D.choice b) ≤ expenditure D b (D.choice a))
      (tie : expenditure D b (D.choice b) = expenditure D b (D.choice a) →
        dot p (D.choice b) < w → dot p (D.choice a) < w) :
      ∃ x : Bundle n, Nonnegative x ∧ dot p x = w ∧ passes D p w a x ∧ passes D p w b x := by
    obtain ⟨x, hx, e, l, r⟩ := fill p w hn hp _ (D.choice_nonneg a) ha
    have le (i : T) : expenditure D i (D.choice a) ≤ expenditure D i x := by
      rcases l.eq_or_lt with eq | lt
      · rw [eq]
      · exact (expenditure_strictlyIncreasing D i lt).le
    refine ⟨x, hx, e, ⟨le a, fun lt => expenditure_strictlyIncreasing D a (r lt)⟩,
      h.trans (le b), ?_⟩
    intro lt
    rcases h.lt_or_eq with strict | eq
    · exact strict.trans_le (le b)
    · exact eq.trans_lt (expenditure_strictlyIncreasing D b (r (tie eq lt)))
  have rev (h : expenditure D s (D.choice s) ≤ expenditure D s (D.choice t))
      (tie : expenditure D s (D.choice s) = expenditure D s (D.choice t) →
        dot p (D.choice s) < w → dot p (D.choice t) < w) := win t s ht h tie
  rcases lt_or_ge (expenditure D t (D.choice t)) (expenditure D t (D.choice s)) with h | h
  · exact win s t hs h.le (fun e => (h.ne e).elim)
  have k := hD s t
  rw [expenditureGap_eq, expenditureGap_eq, sub_nonneg, sub_nonpos] at k
  by_cases a : dot p (D.choice s) < w
  · rcases (k h).lt_or_eq with l | l
    · obtain ⟨x, hx, e, u, v⟩ := rev l.le (fun eq => (l.ne eq).elim)
      exact ⟨x, hx, e, v, u⟩
    · have r := hD t s
      rw [expenditureGap_eq, expenditureGap_eq, sub_nonneg, sub_nonpos] at r
      exact win s t hs (r l.ge) (fun _ _ => a)
  · obtain ⟨x, hx, e, u, v⟩ := rev (k h) (fun _ lt => (a lt).elim)
    exact ⟨x, hx, e, v, u⟩

private theorem small (hn : 0 < n) (hp : ∀ i, 0 < p i) (hD : WGARP D)
    (hw : 0 ≤ w) (A : Finset T) (ha : ∀ t ∈ A, dot p (D.choice t) ≤ w) (hc : A.card ≤ 2) :
    ∃ x : Bundle n, Nonnegative x ∧ dot p x = w ∧ ∀ t ∈ A, passes D p w t x := by
  classical
  rcases show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 by omega with e | e | e
  · obtain ⟨x, hx, eq, _⟩ := fill p w hn hp 0 le_rfl (by simpa using hw)
    exact ⟨x, hx, eq, by simp [Finset.card_eq_zero.mp e]⟩
  · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp e
    obtain ⟨x, hx, eq, h, _⟩ := pair D p w hn hp hD s s (ha s (by simp)) (ha s (by simp))
    exact ⟨x, hx, eq, by simpa using h⟩
  · obtain ⟨s, t, _, rfl⟩ := Finset.card_eq_two.mp e
    obtain ⟨x, hx, eq, h, k⟩ := pair D p w hn hp hD s t (ha s (by simp)) (ha t (by simp))
    exact ⟨x, hx, eq, by simp [h, k]⟩

/-- Scale a prediction down to the full budget. Scaling back up gives
strict slack even for observations exactly on that earlier budget. -/
private theorem earlier (hp : ∀ i, 0 < p i) (hD : WGARP D)
    (u : ℝ) (hu : 0 ≤ u) (huw : u < w)
    (full : ∀ y (hy : Nonnegative y), dot p y = u → WGARP (D.withPurchase p hp y hy))
    (x : Bundle n) (hx : Nonnegative x) (e : dot p x = w)
    (t : T) (ht : dot p (D.choice t) ≤ u) : passes D p w t x := by
  have hw := hu.trans_lt huw
  let y := (u / w) • x
  have hy : Nonnegative y := smul_nonneg (div_nonneg hu hw.le) hx
  have ey : dot p y = u := by
    change dotProduct p ((u / w) • x) = u
    rw [dotProduct_smul, smul_eq_mul, show dotProduct p x = w from e, div_mul_cancel₀ _ hw.ne']
  have l : y ≤ x := by
    intro i
    exact mul_le_of_le_one_left (hx i) ((div_le_one hw).mpr huw.le)
  have lt := l.lt_of_ne (fun eq => huw.ne (ey.symm.trans ((congrArg (dot p) eq).trans e)))
  have h := (tests D p u hD hp y hy ey).mp (full y hy ey) t ht
  have k := h.1.trans_lt (expenditure_strictlyIncreasing D t lt)
  exact ⟨k.le, fun _ => k⟩

end ObservationCount

open ObservationCount

/-- Each full-to-empty transition requires at least three purchases
strictly above the full budget and weakly below the empty one. -/
theorem three_le_card_of_full_empty [Fintype T] (hn : 0 < n)
    (D : Dataset n T) (hD : WGARP D) (p : Bundle n) (hp : ∀ i, 0 < p i)
    (u w : ℝ) (hu : 0 ≤ u) (huw : u < w)
    (full : ∀ x (hx : Nonnegative x), dot p x = u → WGARP (D.withPurchase p hp x hx))
    (empty : ∀ x (hx : Nonnegative x), dot p x = w → ¬ WGARP (D.withPurchase p hp x hx)) :
    3 ≤ (Finset.univ.filter fun t => u < dot p (D.choice t) ∧ dot p (D.choice t) ≤ w).card := by
  by_contra! h
  obtain ⟨x, hx, e, ok⟩ := small D p w hn hp hD (hu.trans huw.le) _
    (fun _ ht => (Finset.mem_filter.mp ht).2.2) (Nat.le_of_lt_succ h)
  apply empty x hx e
  apply (tests D p w hD hp x hx e).mpr
  intro t ht
  rcases le_or_gt (dot p (D.choice t)) u with l | l
  · exact earlier D p w hp hD u hu huw full x hx e t l
  · exact ok t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, ht⟩)

/-- At fixed positive prices, the least observation budget sufficient for
every finite pattern with exactly `k` forbidden incomes is `3 * k`. Histories
in the lower bound may have arbitrary positive prices and affordability ties. -/
theorem isLeast_wgarp_observation_count (hn : 3 ≤ n) (p : Bundle n)
    (hp : ∀ i, 0 < p i) (k : ℕ) :
    IsLeast {m : ℕ | ∀ S B : Finset ℝ, (∀ w ∈ S, 0 < w) → B ⊆ S → B.card = k →
      ∃ (I : Type) (_ : Fintype I) (D : Dataset n I), Fintype.card I ≤ m ∧ WGARP D ∧
        ∀ w ∈ S, ∀ (x : Bundle n) (hx : Nonnegative x), dot p x = w →
          (WGARP (D.withPurchase p hp x hx) ↔ w ∉ B)} (3 * k) := by
  classical
  constructor
  · intro S B hS hB hk
    obtain ⟨D, hD, _, _, H⟩ := exists_wgarp_income_pattern_at_prices hn p hp S B hS hB 1
      zero_lt_one
    exact ⟨↥B × Fin 3, inferInstance, D, by simp [hk, Nat.mul_comm], hD, H⟩
  intro m H
  let u (i : ℕ) : ℝ := i + 1 / 2
  let w (i : ℕ) : ℝ := i + 1
  have gap (i : ℕ) : u i < w i := by unfold u w; linarith
  have sep {i j : ℕ} (h : i < j) : w i < u j := by
    have e : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    unfold w u
    linarith
  let R := Finset.range k
  let B := R.image w
  let S := R.image u ∪ B
  have hB : B.card = k := by
    have inj : Function.Injective w := by
      intro i j h
      exact_mod_cast add_right_cancel (show (i : ℝ) + 1 = j + 1 from h)
    rw [show B = R.image w from rfl, Finset.card_image_of_injective _ inj, Finset.card_range]
  have hS : ∀ a ∈ S, 0 < a := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      unfold u
      positivity
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      unfold w
      positivity
  have sub : B ⊆ S := Finset.subset_union_right
  obtain ⟨I, hI, D, size, hD, pattern⟩ := H S B hS sub hB
  let A (i : ℕ) := Finset.univ.filter fun t : I =>
    u i < dot p (D.choice t) ∧ dot p (D.choice t) ≤ w i
  have many (i : ℕ) (hi : i ∈ R) : 3 ≤ (A i).card := by
    have hu : u i ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem u hi)
    have hw : w i ∈ B := Finset.mem_image_of_mem w hi
    have ok : u i ∉ B := by
      intro h
      obtain ⟨j, _, e⟩ := Finset.mem_image.mp h
      rcases lt_trichotomy j i with l | rfl | l
      · exact (sep l).ne e
      · exact (gap j).ne' e
      · exact ((gap i).trans ((sep l).trans (gap j))).ne' e
    apply three_le_card_of_full_empty (by omega) D hD p hp (u i) (w i) (hS _ hu).le (gap i)
    · exact fun x hx e => (pattern _ hu x hx e).mpr ok
    · exact fun x hx e good => (pattern _ (sub hw) x hx e).mp good hw
  have disj : (R : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro t hi hj
    obtain ⟨li, ri⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨lj, rj⟩ := (Finset.mem_filter.mp hj).2
    rcases lt_or_gt_of_ne hij with h | h
    · exact (ri.trans_lt (sep h)).not_ge lj.le
    · exact (rj.trans_lt (sep h)).not_ge li.le
  calc
    3 * k = ∑ _i ∈ R, 3 := by simp [R, Nat.mul_comm]
    _ ≤ ∑ i ∈ R, (A i).card := Finset.sum_le_sum many
    _ = (R.biUnion A).card := (Finset.card_biUnion disj).symm
    _ ≤ Fintype.card I := Finset.card_le_univ _
    _ ≤ m := size

end MathEconLib.RevealedPreference
