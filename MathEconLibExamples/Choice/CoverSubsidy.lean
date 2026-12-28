/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.FractionalCover
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Financing indivisible service projects

Each beneficiary needs one service. Payments are pooled. Any coalition can
leave and buy its own cover at the posted charges, without the public grant.
The minimum grant equals the additive gap between whole and fractional costs.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.PortfolioCover

open Finset

variable {J W : Type*} {hits : J → W → Prop} {f : J → ℝ} {v : W → ℝ} {s : Finset J}

/-- No group pays more than any portfolio serving all its members. -/
def StablePayments (hits : J → W → Prop) (f : J → ℝ) (v : W → ℝ) : Prop :=
  (∀ w, 0 ≤ v w) ∧ ∀ U t, CoversAll U hits t → (∑ w ∈ U, v w) ≤ bill f t

variable [Fintype W]

/-- The grant is a budget cap. Unspent funds can be returned. -/
def Fundable (hits : J → W → Prop) (f : J → ℝ) (B : ℝ) : Prop :=
  ∃ s v, CoversAll univ hits s ∧ StablePayments hits f v ∧ bill f s ≤ (∑ w, v w) + B

variable [∀ j w, Decidable (hits j w)]

/-- The single-project deviations suffice, even when groups can buy many projects. -/
theorem stable_iff_priced : StablePayments hits f v ↔ Priced hits f v := by
  constructor
  · intro h
    refine ⟨h.1, fun j => ?_⟩
    have hj := h.2 (univ.filter (hits j)) {j}
      (fun w hw => ⟨j, mem_singleton_self _, (mem_filter.mp hw).2⟩)
    simpa [bill] using hj
  · intro h
    refine ⟨h.1, fun U t ht => value_le_bill ht f v (fun w _ => h.1 w) ?_⟩
    intro j _
    rw [← sum_filter]
    apply le_trans _ (h.2 j)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ U))
      (fun w _ _ => h.1 w)

private theorem support [Fintype J] {x : J → ℝ} (hf : ∀ j, 0 ≤ f j)
    (hs : CoversAll univ hits s) (hx : Fractional hits x)
    (hxmin : ∀ y, Fractional hits y → dotProduct f x ≤ dotProduct f y) :
    ∃ v, Priced hits f v ∧ dotProduct f x = ∑ w, v w := by
  have hall : CoversAll univ hits univ := by
    intro w hw
    obtain ⟨j, _, hj⟩ := hs w hw
    exact ⟨j, mem_univ _, hj⟩
  obtain ⟨y, v, hy, hv, he⟩ := fractional_strong hf hall
  exact ⟨v, hv, le_antisymm ((hxmin y hy).trans he.le) (hv.le_fractional hx)⟩

/-- A budget test given optimal whole and fractional purchases. -/
theorem budget_iff [Fintype J] {x : J → ℝ} (hf : ∀ j, 0 ≤ f j)
    (hs : CoversAll univ hits s) (hsmin : ∀ t, CoversAll univ hits t → bill f s ≤ bill f t)
    (hx : Fractional hits x) (hxmin : ∀ y, Fractional hits y → dotProduct f x ≤ dotProduct f y)
    (B : ℝ) : Fundable hits f B ↔ bill f s - dotProduct f x ≤ B := by
  constructor
  · rintro ⟨t, v, ht, hv, hb⟩
    linarith [hsmin t ht, (stable_iff_priced.mp hv).le_fractional hx]
  · intro h
    obtain ⟨v, hv, he⟩ := support hf hs hx hxmin
    exact ⟨s, v, hs, stable_iff_priced.mpr hv, by linarith⟩

/-- All three optima are attained. The displayed grant pays the bill exactly,
and is the least feasible public budget. -/
theorem minimum_grant [Fintype J] (hf : ∀ j, 0 ≤ f j) (h : CoversAll univ hits univ) :
    ∃ s x v, CoversAll univ hits s ∧ Fractional hits x ∧ StablePayments hits f v ∧
      (∀ t, CoversAll univ hits t → bill f s ≤ bill f t) ∧
      (∀ y, Fractional hits y → dotProduct f x ≤ dotProduct f y) ∧
      dotProduct f x = (∑ w, v w) ∧ 0 ≤ bill f s - dotProduct f x ∧
      ∀ B, Fundable hits f B ↔ bill f s - dotProduct f x ≤ B := by
  classical
  let S := univ.filter (CoversAll univ hits)
  obtain ⟨s, hs, hmin⟩ := S.exists_min_image (bill f)
    ⟨univ, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have hc := (mem_filter.mp hs).2
  have hm : ∀ t, CoversAll univ hits t → bill f s ≤ bill f t :=
    fun t ht => hmin t (mem_filter.mpr ⟨mem_univ _, ht⟩)
  obtain ⟨x, v, hx, hv, he⟩ := fractional_strong hf h
  have hl : ∀ y, Fractional hits y → dotProduct f x ≤ dotProduct f y :=
    fun y hy => he.le.trans (hv.le_fractional hy)
  exact ⟨s, x, v, hc, hx, stable_iff_priced.mpr hv, hm, hl, he,
    sub_nonneg.mpr (he.le.trans (hv.le_whole hc)), budget_iff hf hc hm hx hl⟩

/-- Full recovery is equivalent to equality of the two optimal costs. -/
theorem recovery_iff [Fintype J] {x : J → ℝ} (hf : ∀ j, 0 ≤ f j)
    (hs : CoversAll univ hits s) (hsmin : ∀ t, CoversAll univ hits t → bill f s ≤ bill f t)
    (hx : Fractional hits x) (hxmin : ∀ y, Fractional hits y → dotProduct f x ≤ dotProduct f y) :
    Fundable hits f 0 ↔ bill f s = dotProduct f x := by
  rw [budget_iff hf hs hsmin hx hxmin, sub_nonpos]
  obtain ⟨v, hv, he⟩ := support hf hs hx hxmin
  exact ⟨fun h => le_antisymm h (he.le.trans (hv.le_whole hs)), Eq.le⟩

/-- Local test for exact recovery with a proposed cover and stable payments.
Every selected project exhausts its charge and each paying beneficiary is
served exactly once. Beneficiaries paying zero may be served repeatedly. -/
theorem balanced_iff (hs : CoversAll univ hits s) (hv : StablePayments hits f v) :
    (∑ w, v w) = bill f s ↔
      (∀ j ∈ s, (∑ w with hits j w, v w) = f j) ∧
      ∀ w, 0 < v w → (s.filter fun j => hits j w).card = 1 := by
  let n := fun w => (s.filter fun j => hits j w).card
  have once : ∀ w, 1 ≤ n w := by
    intro w
    obtain ⟨j, hj, he⟩ := hs w (mem_univ _)
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, he⟩⟩
  have lo : ∀ w ∈ univ, v w ≤ (n w : ℝ) * v w :=
    fun w _ => le_mul_of_one_le_left (hv.1 w) (by exact_mod_cast once w)
  have hi : ∀ j ∈ s, (∑ w with hits j w, v w) ≤ f j :=
    fun j _ => (stable_iff_priced.mp hv).2 j
  have count : (∑ w, (n w : ℝ) * v w) = ∑ j ∈ s, ∑ w with hits j w, v w := by
    simp only [sum_filter]
    rw [sum_comm (s := s)]
    apply sum_congr rfl
    intro w _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  constructor
  · intro he
    unfold bill at he
    have eq := le_antisymm (sum_le_sum lo)
      (count.le.trans ((sum_le_sum hi).trans he.ge))
    refine ⟨(sum_eq_sum_iff_of_le hi).mp (count.symm.trans (eq.symm.trans he)), fun w hw => ?_⟩
    have hw' := (sum_eq_sum_iff_of_le lo).mp eq w (mem_univ _)
    have hn : (n w : ℝ) = 1 := mul_right_cancel₀ hw.ne' (hw'.symm.trans (one_mul _).symm)
    exact_mod_cast hn
  · rintro ⟨ht, hu⟩
    refine Eq.trans ?_ (count.trans (sum_congr rfl ht))
    apply sum_congr rfl
    intro w _
    rcases (hv.1 w).eq_or_lt with hw | hw
    · simp [← hw]
    · simp [n, hu w hw]

/-- In the complete family of #1652 the minimum grant is (m - 1)(k - 1).
Either a single block or a single provider per obligation permits full recovery. -/
theorem Complete.grant_iff {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (B : ℝ) :
    Fundable (Complete.serves (m := m) (k := k)) (fun _ => 1) B ↔
      ((m : ℝ) - 1) * ((k : ℝ) - 1) ≤ B := by
  obtain ⟨s, hs, hb, hsmin⟩ := Complete.whole hm hk
  obtain ⟨hx, he, hl⟩ := Complete.divisible (m := m) hk
  have hxmin : ∀ y : Fin m × Fin k → ℝ, Fractional Complete.serves y →
      dotProduct (fun _ => 1) (fun _ : Fin m × Fin k => (1 : ℝ) / k) ≤
        dotProduct (fun _ => 1) y := by
    intro y hy
    simpa only [dotProduct, one_mul, he] using hl y hy
  rw [budget_iff (fun _ => zero_le_one) hs hsmin hx hxmin, hb]
  simp only [dotProduct, one_mul, he, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub (Nat.le_mul_of_pos_left k hm), Nat.cast_mul]
  constructor <;> intro h <;> linarith

end MathEconLib.Examples.PortfolioCover
