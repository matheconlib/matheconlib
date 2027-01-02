/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanExchange
import Mathlib.Tactic.Linarith

/-!
# Strategic reserves with Markov disruptions and replenishment

The planner observes a supply regime and picks the next integer stock.
Withdrawals avoid disruption losses up to current need. Purchases are
limited by available supply. Inventory is carried without physical decay.
The exogenous regime follows the same Markov law after every action.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

namespace MathEconLibExamples.DynamicReserve

/-- Prices, flow limits and the law of next period's supply regime. -/
structure Market (R : Type*) [Fintype R] where
  /-- Unit loss avoided by serving current demand. -/
  loss : R → ℝ
  /-- Unit purchase cost. -/
  price : R → ℝ
  /-- No profitable immediate purchase and release. -/
  ordered : ∀ r, loss r ≤ price r
  /-- Cost per unit held to next period. -/
  carry : R → ℝ
  /-- Maximum units needed for disruption relief. -/
  need : R → ℕ
  /-- Maximum units that can be procured. -/
  supply : R → ℕ
  /-- Markov law conditional on the current regime. -/
  next : R → FinDist R

variable {R : Type*} [Fintype R] (m : Market R) {n : ℕ}

/-- Net operating payoff as a function of signed withdrawal. -/
def cash (r : R) (z : ℝ) := min (m.loss r * z) (m.price r * z)

/-- Moving a unit from the larger flow to the smaller improves total payoff. -/
private theorem balance (r : R) {z w : ℝ} (h : z + 1 ≤ w) :
    cash m r z + cash m r w ≤ cash m r (z + 1) + cash m r (w - 1) := by
  unfold cash
  have hz := min_le_left (m.loss r * z) (m.price r * z)
  have hw := min_le_left (m.loss r * w) (m.price r * w)
  have hz' := min_le_right (m.loss r * z) (m.price r * z)
  have hw' := min_le_right (m.loss r * w) (m.price r * w)
  have he := mul_nonneg (sub_nonneg.mpr (m.ordered r)) (sub_nonneg.mpr h)
  rw [min_def (_ * (z + 1)), min_def (_ * (w - 1))]
  split <;> split <;> linarith [m.ordered r]

variable [DecidableEq R]

/-- Capacity n permits all stocks from zero through n. Choosing the same
stock is always feasible, including in a complete supply interruption. -/
def model (n : ℕ) : Model (R × Fin (n + 1)) (Fin (n + 1)) where
  menu s := Finset.univ.filter fun j ↦
    s.2.val ≤ j.val + m.need s.1 ∧ j.val ≤ s.2.val + m.supply s.1
  available s := ⟨s.2, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩⟩
  reward s j := cash m s.1 ((s.2.val : ℝ) - j.val) - m.carry s.1 * j.val
  row s j := (m.next s.1).map fun r ↦ (r, j)

theorem feasible (r : R) (i j : Fin (n + 1)) :
    j ∈ (model m n).menu (r, i) ↔
      i.val ≤ j.val + m.need r ∧ j.val ≤ i.val + m.supply r := by
  simp [model]

private inductive Pair : (R × Fin (n + 1)) → (R × Fin (n + 1)) →
    (R × Fin (n + 1)) → (R × Fin (n + 1)) → Prop
  | same (r : R) (i j : Fin (n + 1)) : Pair (r, i) (r, j) (r, i) (r, j)
  | move (r : R) (i j u v : Fin (n + 1)) (h : i.val < j.val)
      (hu : i.val + 1 = u.val) (hv : v.val + 1 = j.val) :
      Pair (r, i) (r, j) (r, u) (r, v)

private theorem matched : Exchange (model m n) Pair R 0 := by
  intro x y u v h a ha b hb
  cases h with
  | same r i j =>
    exact ⟨a, ha, b, hb, by simp, m.next r, fun s ↦ (s, a), fun s ↦ (s, b),
      fun s ↦ (s, a), fun s ↦ (s, b), rfl, rfl, rfl, rfl, fun s ↦ .same s a b⟩
  | move r i j l k h hl hk =>
    rw [feasible] at ha hb
    have el : (i.val : ℝ) + 1 = l.val := by exact_mod_cast hl
    have ek : (k.val : ℝ) + 1 = j.val := by exact_mod_cast hk
    by_cases hab : a.val < b.val
    · let c : Fin (n + 1) := ⟨a.val + 1, by omega⟩
      let d : Fin (n + 1) := ⟨b.val - 1, by omega⟩
      have hc : a.val + 1 = c.val := rfl
      have hd : d.val + 1 = b.val := by dsimp only [d]; omega
      refine ⟨c, (feasible ..).mpr (by omega), d, (feasible ..).mpr (by omega), ?_,
        m.next r, fun s ↦ (s, a), fun s ↦ (s, b), fun s ↦ (s, c), fun s ↦ (s, d),
        rfl, rfl, rfl, rfl, fun s ↦ .move s a b c d hab hc hd⟩
      have ec : (a.val : ℝ) + 1 = c.val := by exact_mod_cast hc
      have ed : (d.val : ℝ) + 1 = b.val := by exact_mod_cast hd
      simp only [model, ← el, ek.symm, ← ec, ← ed, add_sub_add_right_eq_sub]
      linarith
    · refine ⟨a, (feasible ..).mpr (by omega), b, (feasible ..).mpr (by omega), ?_,
        m.next r, fun s ↦ (s, a), fun s ↦ (s, b), fun s ↦ (s, a), fun s ↦ (s, b),
        rfl, rfl, rfl, rfl, fun s ↦ .same s a b⟩
      have hij : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
      have hba : (b.val : ℝ) ≤ a.val := by exact_mod_cast le_of_not_gt hab
      have he := balance m r (show (i.val : ℝ) - a.val + 1 ≤ j.val - (b.val : ℝ) by
        linarith)
      rw [show (i.val : ℝ) - a.val + 1 = l.val - (a.val : ℝ) by linarith,
        show (j.val : ℝ) - b.val - 1 = k.val - (b.val : ℝ) by linarith] at he
      simp only [model]
      linarith

variable (β : ℝ≥0) (hβ : β < 1)

/-- The discounted value of one more unit falls with current inventory. -/
theorem diminishing (r : R) (i j u v : Fin (n + 1)) (h : i.val < j.val)
    (hu : i.val + 1 = u.val) (hv : v.val + 1 = j.val) :
    let V := valueFunction (model m n) β hβ
    V (r, j) - V (r, v) ≤ V (r, u) - V (r, i) := by
  intro V
  have he := (matched (n := n) m).discounted β hβ (.move r i j u v h hu hv)
  change V (r, i) + V (r, j) ≤ V (r, u) + V (r, v) + 0 / (1 - (β : ℝ)) at he
  rw [zero_div] at he
  linarith

/-- Value of ending this period with j units, net of the carrying charge. -/
def continuation (r : R) (j : Fin (n + 1)) : ℝ :=
  (β : ℝ) * (m.next r).expect (fun s ↦ valueFunction (model m n) β hβ (s, j)) -
    m.carry r * j.val

/-- Total return as a function of the chosen next stock. -/
def payoff (r : R) (i j : Fin (n + 1)) : ℝ :=
  cash m r ((i.val : ℝ) - j.val) + continuation m β hβ r j

theorem payoff_eq (r : R) (i j : Fin (n + 1)) :
    payoff m β hβ r i j = score (model m n) β (valueFunction (model m n) β hβ) (r, i) j := by
  unfold payoff continuation score
  simp only [model, FinDist.expect_map, Function.comp_def]
  linarith

theorem payoff_concave (r : R) (s i j u v : Fin (n + 1)) (h : i.val < j.val)
    (hu : i.val + 1 = u.val) (hv : v.val + 1 = j.val) :
    let f := payoff m β hβ r s
    f i + f j ≤ f u + f v := by
  let V := valueFunction (model m n) β hβ
  let W := fun a : Fin (n + 1) ↦ fun z ↦ V (z, a)
  have hm := (m.next r).expect_mono (W j - W v) (W u - W i) (fun z ↦
    diminishing m β hβ z i j u v h hu hv)
  change (m.next r).expect (fun z ↦ W j z - W v z) ≤
    (m.next r).expect (fun z ↦ W u z - W i z) at hm
  rw [FinDist.expect_sub, FinDist.expect_sub] at hm
  have hi : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
  have he : (i.val : ℝ) + 1 = u.val := by exact_mod_cast hu
  have hf : (v.val : ℝ) + 1 = j.val := by exact_mod_cast hv
  have hc := balance m r (show (s.val : ℝ) - j.val + 1 ≤ s.val - (i.val : ℝ) by linarith)
  rw [show (s.val : ℝ) - j.val + 1 = s.val - (v.val : ℝ) by linarith,
    show (s.val : ℝ) - i.val - 1 = s.val - (u.val : ℝ) by linarith] at hc
  dsimp only [payoff, continuation, W, V] at hm ⊢
  linarith only [hc, mul_le_mul_of_nonneg_left hm β.coe_nonneg,
    congrArg (fun z : ℝ ↦ m.carry r * z) he, congrArg (fun z : ℝ ↦ m.carry r * z) hf]

/-- A feasible target attains the Bellman value exactly when neither
feasible neighboring target improves on it. -/
theorem optimal_iff (r : R) (s t : Fin (n + 1)) (ht : t ∈ (model m n).menu (r, s)) :
    payoff m β hβ r s t = valueFunction (model m n) β hβ (r, s) ↔
      ∀ j ∈ (model m n).menu (r, s), j.val + 1 = t.val ∨ t.val + 1 = j.val →
        payoff m β hβ r s j ≤ payoff m β hβ r s t := by
  let f := payoff m β hβ r s
  let V := valueFunction (model m n) β hβ
  have le (j) (hj : j ∈ (model m n).menu (r, s)) : f j ≤ V (r, s) := by
    change payoff m β hβ r s j ≤ V (r, s)
    rw [payoff_eq]
    exact (score_le_bellman _ β V _ hj).trans_eq (congrFun (fixed _ β hβ) _)
  constructor
  · intro he j hj _
    exact (le j hj).trans_eq he.symm
  intro localMax
  obtain ⟨a, ha, he⟩ := attained (model m n) β V (r, s)
  let S := ((model m n).menu (r, s)).filter fun j ↦ f j = V (r, s)
  have hs : S.Nonempty := by
    refine ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩⟩
    exact (payoff_eq m β hβ r s a).trans (he.symm.trans (congrFun (fixed _ β hβ) _))
  let dist := fun j : Fin (n + 1) ↦ j.val - t.val + (t.val - j.val)
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image dist hs
  obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hj
  have ne (v : Fin (n + 1)) (hv : v ∈ (model m n).menu (r, s))
      (hd : dist v < dist j) (hg : f j ≤ f v) : False :=
    hd.not_ge (hmin v (Finset.mem_filter.mpr ⟨hv,
      le_antisymm (le v hv) (heq.symm.trans_le hg)⟩))
  rw [feasible] at ht hmem
  rcases lt_trichotomy j.val t.val with h | h | h
  · let u : Fin (n + 1) := ⟨j.val + 1, by omega⟩
    let v : Fin (n + 1) := ⟨t.val - 1, by omega⟩
    have hv : v.val + 1 = t.val := by dsimp only [v]; omega
    have hu : j.val + 1 = u.val := rfl
    have hm : f v ≤ f t := localMax v ((feasible ..).mpr (by omega)) (.inl hv)
    have hb : f j + f t ≤ f u + f v := payoff_concave m β hβ r s j t u v h hu hv
    exact (ne u ((feasible ..).mpr (by omega)) (by dsimp only [dist]; omega)
      (by linarith only [hm, hb])).elim
  · exact (congrArg f (Fin.ext h.symm)).trans heq
  · let u : Fin (n + 1) := ⟨t.val + 1, by omega⟩
    let v : Fin (n + 1) := ⟨j.val - 1, by omega⟩
    have hv : v.val + 1 = j.val := by dsimp only [v]; omega
    have hu : t.val + 1 = u.val := rfl
    have hm : f u ≤ f t := localMax u ((feasible ..).mpr (by omega)) (.inr hu)
    have hb : f t + f j ≤ f u + f v := payoff_concave m β hβ r s t j u v h hu hv
    exact (ne v ((feasible ..).mpr (by omega)) (by dsimp only [dist]; omega)
      (by linarith only [hm, hb])).elim

private theorem release_step (r : R) (s j : Fin (n + 1)) (h : j.val + 1 = s.val) :
    payoff m β hβ r s j - payoff m β hβ r s s =
      m.loss r - (continuation m β hβ r s - continuation m β hβ r j) := by
  have he : (j.val : ℝ) + 1 = s.val := by exact_mod_cast h
  unfold payoff cash
  rw [show (s.val : ℝ) - j.val = 1 by linarith, sub_self, mul_one, mul_one,
    min_eq_left (m.ordered r), mul_zero, mul_zero, min_self]
  linarith

private theorem refill_step (r : R) (s j : Fin (n + 1)) (h : s.val + 1 = j.val) :
    payoff m β hβ r s j - payoff m β hβ r s s =
      continuation m β hβ r j - continuation m β hβ r s - m.price r := by
  have he : (s.val : ℝ) + 1 = j.val := by exact_mod_cast h
  unfold payoff cash
  rw [show (s.val : ℝ) - j.val = -1 by linarith, sub_self, mul_neg_one, mul_neg_one,
    min_eq_right (neg_le_neg (m.ordered r)), mul_zero, mul_zero, min_self]
  linarith

/-- Hold exactly when a feasible release saves at most its lost continuation
and an available unit of supply costs at least its continuation gain. -/
theorem hold_iff (r : R) (s : Fin (n + 1)) :
    payoff m β hβ r s s = valueFunction (model m n) β hβ (r, s) ↔
      (∀ j ∈ (model m n).menu (r, s), j.val + 1 = s.val →
        m.loss r ≤ continuation m β hβ r s - continuation m β hβ r j) ∧
      (∀ j ∈ (model m n).menu (r, s), s.val + 1 = j.val →
        continuation m β hβ r j - continuation m β hβ r s ≤ m.price r) := by
  rw [optimal_iff m β hβ r s s ((feasible ..).mpr (by omega))]
  constructor
  · intro h
    constructor
    · intro j hj he
      linarith only [h j hj (.inl he), release_step m β hβ r s j he]
    · intro j hj he
      linarith only [h j hj (.inr he), refill_step m β hβ r s j he]
  · rintro ⟨hl, hu⟩ j hj (he | he)
    · linarith only [hl j hj he, release_step m β hβ r s j he]
    · linarith only [hu j hj he, refill_step m β hβ r s j he]

/-- A strict one-unit gain forces every optimal target in that direction.
This allows a larger response when more than one unit can be traded. -/
theorem direction (r : R) (s t : Fin (n + 1)) (ht : t ∈ (model m n).menu (r, s))
    (ho : payoff m β hβ r s t = valueFunction (model m n) β hβ (r, s)) :
    (∀ j ∈ (model m n).menu (r, s), j.val + 1 = s.val →
      continuation m β hβ r s - continuation m β hβ r j < m.loss r → t.val < s.val) ∧
    (∀ j ∈ (model m n).menu (r, s), s.val + 1 = j.val →
      m.price r < continuation m β hβ r j - continuation m β hβ r s → s.val < t.val) := by
  have hl := (optimal_iff m β hβ r s t ht).mp ho
  rw [feasible] at ht
  constructor
  · intro j hj he hg
    rw [feasible] at hj
    by_contra! hn
    let v : Fin (n + 1) := ⟨t.val - 1, by omega⟩
    have hv : v.val + 1 = t.val := by dsimp only [v]; omega
    have hm := hl v ((feasible ..).mpr (by omega)) (.inl hv)
    have hb := payoff_concave m β hβ r s j t s v (by omega) he hv
    dsimp only at hb
    linarith only [hm, hb, hg, release_step m β hβ r s j he]
  · intro j hj he hg
    rw [feasible] at hj
    by_contra! hn
    let u : Fin (n + 1) := ⟨t.val + 1, by omega⟩
    have hu : t.val + 1 = u.val := rfl
    have hm := hl u ((feasible ..).mpr (by omega)) (.inr hu)
    have hb := payoff_concave m β hβ r s t j u s (by omega) hu he
    dsimp only at hb
    linarith only [hm, hb, hg, refill_step m β hβ r s j he]

end MathEconLibExamples.DynamicReserve
