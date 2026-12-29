/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Contingent purchase rebates for complementary reports

Two zero-cost suppliers post nonnegative prices. The buyer values each
report at zero and the pair at v. A public schedule pays a or b on a
singleton purchase, z on a pair and zero otherwise. Thus gross values
including transfers are a, b and c = v + z. The budget covers the largest
possible payout. On the equilibrium path the target payout is only z.

Ties favor both reports, then A, then B, then neither. Approximate
equilibrium allows each supplier to forgo up to e in profit.

For the complementary inputs background see Cournot (1838), Researches
into the Mathematical Principles of the Theory of Wealth, chapter IX.
-/

@[expose] public section

namespace MathEconLib.Mechanism.ForecastRepair
/-- Purchase both reports at fees p and q. -/
def Both (a b c p q : ℝ) : Prop :=
  p ≤ c - b ∧ q ≤ c - a ∧ p + q ≤ c

/-- A supplier sells in the joint bundle or as the best single report.
Priority breaks ties between the two singleton choices. -/
def Sold (priority : Bool) (a b c p q : ℝ) : Prop :=
  Both a b c p q ∨
    (0 ≤ a - p ∧ (if priority then b - q ≤ a - p else b - q < a - p) ∧
      c - p - q ≤ a - p)

/-- Supplier revenue. -/
noncomputable def revenue (priority : Bool) (a b c p q : ℝ) : ℝ := by
  classical
  exact if Sold priority a b c p q then p else 0

/-- Gain from access to the first supplier given the rival fee. -/
noncomputable def cap (a b c q : ℝ) : ℝ := max a (c - q) - max 0 (b - q)

/-- No deviation earns more than the current revenue plus the tolerance. -/
def Stable (t : Bool) (a b c e p q : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → revenue t a b c r q ≤ revenue t a b c p q + e

/-- Pure approximate price equilibrium. -/
def Equilibrium (a b c e p q : ℝ) : Prop :=
  0 ≤ p ∧ 0 ≤ q ∧ Stable true a b c e p q ∧ Stable false b a c e q p

/-- No approximate equilibrium loses either report. -/
def Reliable (a b c e : ℝ) : Prop :=
  ∀ p q, Equilibrium a b c e p q → Both a b c p q

variable {a b c p q e v z B : ℝ} {t : Bool}
theorem both_iff : Both a b c p q ↔
    0 ≤ c - p - q ∧ a - p ≤ c - p - q ∧ b - q ≤ c - p - q := by
  unfold Both
  constructor <;> rintro ⟨h, i, j⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private theorem swap (h : Both a b c p q) : Both b a c q p :=
  ⟨h.2.1, h.1, by rw [add_comm]; exact h.2.2⟩

theorem sold_le (h : Sold t a b c p q) : p ≤ cap a b c q := by
  unfold cap
  rw [le_sub_iff_add_le, add_max, max_le_iff]
  rcases h with h | ⟨h, i, _⟩
  · obtain ⟨hu, _, hv⟩ := both_iff.mp h
    exact ⟨by linarith [le_max_right a (c - q)], by linarith [le_max_right a (c - q)]⟩
  · have hi : b - q ≤ a - p := by split at i <;> linarith
    exact ⟨by linarith [le_max_left a (c - q)], by linarith [le_max_left a (c - q)]⟩

theorem below_cap (h : p < cap a b c q) : Sold t a b c p q := by
  unfold cap at h
  have hl := le_max_left (0 : ℝ) (b - q)
  have hr := le_max_right (0 : ℝ) (b - q)
  rcases le_total a (c - q) with he | he
  · rw [max_eq_right he] at h
    exact Or.inl ⟨by linarith, by linarith, by linarith⟩
  · rw [max_eq_left he] at h
    exact Or.inr ⟨by linarith, by split <;> linarith, by linarith⟩

private theorem collected (h : Sold t a b c p q) : revenue t a b c p q = p := by
  simp [revenue, h]

private theorem nonneg (hp : 0 ≤ p) : 0 ≤ revenue t a b c p q := by
  unfold revenue
  split <;> simp [hp]

/-- Strict undercuts certify the deviation bound even at a lost tie. -/
theorem stable_iff (hp : 0 ≤ p) (he : 0 ≤ e) :
    Stable t a b c e p q ↔ cap a b c q ≤ revenue t a b c p q + e := by
  have hn := add_nonneg (nonneg (t := t) (a := a) (b := b) (c := c) (q := q) hp) he
  constructor
  · intro h
    by_contra! hl
    let r := (revenue t a b c p q + e + cap a b c q) / 2
    have hr : r < cap a b c q := by unfold r; linarith
    have hd := h r (by unfold r; linarith)
    rw [collected (below_cap hr)] at hd
    unfold r at hd
    linarith
  · intro h r _
    unfold revenue at *
    split
    · next hs => exact (sold_le hs).trans h
    · exact hn

private theorem high (ha : 0 ≤ a) (hb : b ≤ c) (hu : 0 ≤ c)
    (he : 0 ≤ e) (hl : a ≤ e) : Stable t a b c e (c + 1) (c + 1) := by
  rw [stable_iff (by linarith) he, cap, max_eq_left (by linarith), max_eq_left (by linarith)]
  linarith [nonneg (t := t) (a := a) (b := b) (c := c) (q := c + 1)
    (show 0 ≤ c + 1 by linarith)]

private theorem partial_sale (ha : e < a) (hb : b ≤ c) (hc : a ≤ c) (he : 0 ≤ e)
    (h : c - a ≤ e) (hl : b ≤ 2 * e) :
    Stable t a b c e (a - e) (c + 1) ∧ Stable (!t) b a c e (c + 1) (a - e) := by
  have hs : Sold t a b c (a - e) (c + 1) :=
    Or.inr ⟨by linarith, by split <;> linarith, by linarith⟩
  constructor
  · rw [stable_iff (by linarith) he, collected hs, cap, max_eq_left (by linarith),
      max_eq_left (by linarith)]
    linarith
  · rw [stable_iff (by linarith) he, cap, sub_le_iff_le_add]
    have hn := nonneg (t := !t) (a := b) (b := a) (c := c) (q := a - e)
      (show 0 ≤ c + 1 by linarith)
    have hm := le_max_right (0 : ℝ) (a - (a - e))
    exact max_le (by linarith) (by linarith)

/-- Too little standalone support leaves the high-price equilibrium intact. -/
theorem necessary (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbc : b ≤ c)
    (he : 0 ≤ e) (hr : Reliable a b c e) : e < max a b ∧ 2 * e < c := by
  have hu := ha.trans hac
  have ht : e < max a b := by
    by_contra! hn
    have hd := hr (c + 1) (c + 1) ⟨by linarith, by linarith,
      high ha hbc hu he (le_trans (le_max_left _ _) hn),
      high hb hac hu he (le_trans (le_max_right _ _) hn)⟩
    linarith [hd.2.2]
  refine ⟨ht, ?_⟩
  by_contra! hl
  rcases lt_max_iff.mp ht with h | h
  · have hd := hr (a - e) (c + 1) ⟨by linarith, by linarith,
      partial_sale (t := true) h hbc hac he (by linarith) (by linarith)⟩
    linarith [hd.2.2]
  · obtain ⟨h1, h2⟩ := partial_sale (t := false) h hac hbc he (by linarith) (by linarith)
    have hd := hr (c + 1) (b - e) ⟨by linarith, by linarith, h2, h1⟩
    linarith [hd.2.2]

private theorem must_sell (he : 0 ≤ e) (hp : 0 ≤ p) (h : Stable t a b c e p q)
    (ha : e < a) (hc : e < c - b) : Sold t a b c p q := by
  by_contra hn
  have hr := (stable_iff hp he).mp h
  have hz : revenue t a b c p q = 0 := by simp [revenue, hn]
  rw [hz, cap, sub_le_iff_le_add] at hr
  rcases le_total 0 (b - q) with hi | hi
  · rw [max_eq_right hi] at hr
    linarith [le_max_right a (c - q)]
  · rw [max_eq_left hi] at hr
    linarith [le_max_left a (c - q)]

private theorem joint_sale (he : 0 ≤ e) (hq : 0 ≤ q) (h : Stable (!t) b a c e q p)
    (hs : Sold t a b c p q) (hc : e < c - a) : Both a b c p q := by
  rcases hs with hs | ⟨hu, hv, _⟩
  · exact hs
  by_contra hn
  have hm : ¬ Sold (!t) b a c q p := by
    rintro (hh | ⟨_, hw, _⟩)
    · exact hn (swap hh)
    · cases t <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at hv hw <;> linarith
  have hr := (stable_iff hq he).mp h
  have hz : revenue (!t) b a c q p = 0 := by simp [revenue, hm]
  rw [hz, cap, max_eq_right hu] at hr
  linarith [le_max_right b (c - p)]

/-- Sharp interval for a voucher paid only when the buyer takes A alone. -/
theorem one_sided (ha : 0 ≤ a) (hac : a ≤ c) (he : 0 ≤ e) :
    Reliable a 0 c e ↔ e < a ∧ a < c - e := by
  constructor
  · intro h
    have ht := (necessary ha le_rfl hac (ha.trans hac) he h).1
    rw [max_eq_left ha] at ht
    refine ⟨ht, ?_⟩
    by_contra! hn
    have hd := h (a - e) (c + 1) ⟨by linarith, by linarith,
      partial_sale (t := true) ht (ha.trans hac) hac he (by linarith) (by linarith)⟩
    linarith [hd.2.2]
  · rintro ⟨h1, h2⟩ p q ⟨hp, hq, hA, hB⟩
    exact joint_sale (t := true) he hq hB
      (must_sell he hp hA h1 (by linarith)) (by linarith)

/-- A trading equilibrium exists even at zero tolerance. -/
theorem witness (ha : 0 ≤ a) (hac : a ≤ c) (he : 0 ≤ e) :
    Equilibrium a 0 c e a (c - a) ∧ Both a 0 c a (c - a) := by
  have h : Both a 0 c a (c - a) := ⟨by linarith, le_rfl, by linarith⟩
  have hq : 0 ≤ c - a := by linarith
  refine ⟨⟨ha, hq, ?_, ?_⟩, h⟩
  · rw [stable_iff ha he, collected (show Sold true a 0 c a (c - a) from Or.inl h),
      cap, max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · rw [stable_iff hq he, collected (show Sold false 0 a c (c - a) a from Or.inl (swap h)),
      cap, max_eq_right hq, sub_self, max_self]
    linarith

/-- B covers every contingency. The joint payment z is the realized
outlay at every approximate equilibrium. No singleton is subsidized
above the total value of the subsidized pair. -/
def Implements (v e B z : ℝ) : Prop :=
  0 ≤ z ∧ z ≤ B ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ≤ B ∧ b ≤ B ∧
    a ≤ v + z ∧ b ≤ v + z ∧ Reliable a b (v + z) e ∧
      ∃ p q, Equilibrium a b (v + z) 0 p q

/-- The exact feasible region for promised budget and realized payment.
The necessity allows two standalone rebates. One suffices for attainment. -/
theorem implements_iff (he : 0 ≤ e) :
    Implements v e B z ↔ 0 ≤ z ∧ z ≤ B ∧ e < B ∧ 2 * e < v + z := by
  constructor
  · rintro ⟨hz, hB, a, b, ha, hb, h1, h2, h3, h4, hr, _⟩
    obtain ⟨ht, hu⟩ := necessary ha hb h3 h4 he hr
    exact ⟨hz, hB, ht.trans_le (max_le h1 h2), hu⟩
  · rintro ⟨hz, hB, ht, hu⟩
    let a := min B ((v + z) / 2)
    have hl : e < a := lt_min ht (by linarith)
    have hh : a ≤ (v + z) / 2 := min_le_right _ _
    have ha := he.trans hl.le
    have hac : a ≤ v + z := by linarith
    exact ⟨hz, hB, a, 0, ha, le_rfl, min_le_left _ _, he.trans ht.le, hac,
      ha.trans hac, (one_sided ha hac he).mpr ⟨hl, by linarith⟩,
      a, v + z - a, (witness ha hac le_rfl).1⟩

/-- Zero realized spending is feasible precisely above both strict hurdles. -/
theorem zero_iff (he : 0 ≤ e) :
    Implements v e B 0 ↔ e < B ∧ 2 * e < v := by
  rw [implements_iff he, add_zero]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨le_rfl, he.trans h.1.le, h⟩⟩

/-- When the value is too low for zero spending, every successful
positive payment can be reduced while retaining implementation. -/
theorem smaller (he : 0 ≤ e) (h : Implements v e B z) (hz : 0 < z) :
    ∃ y, y < z ∧ Implements v e B y := by
  obtain ⟨_, hb, ht, hu⟩ := (implements_iff he).mp h
  let y := (max 0 (2 * e - v) + z) / 2
  have hy : y < z := by
    have hmax : max 0 (2 * e - v) < z := max_lt hz (by linarith)
    unfold y
    linarith
  refine ⟨y, hy, (implements_iff he).mpr ⟨?_, hy.le.trans hb, ht, ?_⟩⟩
  · unfold y
    linarith [le_max_left (0 : ℝ) (2 * e - v)]
  · unfold y
    linarith [le_max_right (0 : ℝ) (2 * e - v)]

/-- Exact equilibrium requires some credible budget, however small,
and has minimum realized expenditure zero for a valuable pair. -/
theorem exact_repair (hv : 0 < v) : Implements v 0 B 0 ↔ 0 < B := by
  rw [zero_iff le_rfl, mul_zero, and_iff_left hv]

/-- The promised budget has a strict lower bound. At that bound no
schedule succeeds, regardless of how the three payments are allocated. -/
theorem budget_iff (he : 0 ≤ e) :
    (∃ z, Implements v e B z) ↔ max e (2 * e - v) < B := by
  rw [max_lt_iff]
  constructor
  · rintro ⟨z, h⟩
    obtain ⟨_, hz, hb, hc⟩ := (implements_iff he).mp h
    exact ⟨hb, by linarith⟩
  · rintro ⟨hb, hc⟩
    exact ⟨B, (implements_iff he).mpr ⟨he.trans hb.le, le_rfl, hb, by linarith⟩⟩

end MathEconLib.Mechanism.ForecastRepair
end
