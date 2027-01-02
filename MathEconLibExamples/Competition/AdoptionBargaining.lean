/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.AdoptionInvestment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bargaining over AI adoption savings

The owner sinks the adoption cost before bargaining. A contract protects
a fraction q of gross operating savings for the owner. The worker group,
supplier and owner then maximize the symmetric Nash product of gains over
disagreement on the remaining transferable surplus. Investment is verifiable.

The product criterion follows Nash, *The Bargaining Problem* (1950).
The three-party example uses the unconstrained production model of
AdoptionInvestment. Organizational savings are excluded.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SparseIndustry.Substitution.Adoption.Bargaining

variable {a B c k q z G S u v w : ℝ}

/-- Residual gains in owner, worker, supplier order. -/
def Split (S u v w : ℝ) : Prop := 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = S

def Nash (S u v w : ℝ) : Prop :=
  Split S u v w ∧ ∀ x y t, Split S x y t → x * y * t ≤ u * v * w

private theorem gap (h : Split S u v w) :
    0 ≤ (S - 3 * w)^2 * (4 * S - 3 * w) ∧
    (S - 3 * w)^2 * (4 * S - 3 * w) ≤ 4 * S^3 - 108 * (u * v * w) := by
  obtain ⟨hu, hv, hw, rfl⟩ := h
  constructor
  · exact mul_nonneg (sq_nonneg _) (by linarith)
  · linarith [mul_nonneg hw (sq_nonneg (u - v))]

private theorem third (h : Split S u v w) (hm : S / 3 * (S / 3) * (S / 3) ≤ u * v * w) :
    w = S / 3 := by
  obtain ⟨_, hle⟩ := gap h
  obtain ⟨hu, hv, hw, he⟩ := h
  by_contra hn
  have hp : 0 < 4 * S - 3 * w := by
    by_contra! hl
    apply hn
    linarith
  have hpos := mul_pos (sq_pos_of_ne_zero (show S - 3 * w ≠ 0 by
    intro hz
    apply hn
    linarith)) hp
  linarith

/-- Unique product maximizer, including zero residual surplus. -/
theorem nash_iff (hS : 0 ≤ S) :
    Nash S u v w ↔ u = S / 3 ∧ v = S / 3 ∧ w = S / 3 := by
  have he : Split S (S / 3) (S / 3) (S / 3) :=
    ⟨by linarith, by linarith, by linarith, by ring⟩
  constructor
  · rintro ⟨h, hm⟩
    have hl := hm _ _ _ he
    have hw := third h hl
    obtain ⟨hu, hv, hn, hs⟩ := h
    have hh : Split S v w u := ⟨hv, hn, hu, by linarith⟩
    have hx := third hh (by linarith)
    exact ⟨hx, by linarith, hw⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨he, fun x y t ht ↦ ?_⟩
    linarith [(gap ht).1.trans (gap ht).2]

def share (q : ℝ) := (1 + 2 * q) / 3

/-- The protected amount is in the owner's disagreement payoff. -/
theorem allocation (hG : 0 ≤ G) (hq : q ≤ 1) :
    Nash ((1 - q) * G) (u - q * G) v w ↔
      u = share q * G ∧ v = (1 - q) * G / 3 ∧ w = (1 - q) * G / 3 := by
  rw [nash_iff (mul_nonneg (sub_nonneg.mpr hq) hG)]
  unfold share
  exact and_congr_left fun _ ↦ by constructor <;> intro h <;> linarith

/-- Gross savings relative to no adoption, before any transfers. -/
def gain (a B z : ℝ) := max 0 (1 - a * B) - max 0 (1 - (a + z) * B)

theorem gain_nonneg (hB : 0 < B) (hz : 0 ≤ z) : 0 ≤ gain a B z :=
  sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hz) hB.le) _))

def payoff (a B c k q z : ℝ) := share q * gain a B z - spend c k z

def response (a B c k q : ℝ) :=
  max 0 (min (1 / B - a) ((share q * B - c) / (2 * k)))

private theorem retained (hq : 0 ≤ q) : 0 < share q := by unfold share; linarith

private theorem scaled (hs : 0 < share q) (a B c k z : ℝ) :
    payoff a B c k q z =
      share q * (max 0 (1 - a * B) - total a B (c / share q) (k / share q) z) := by
  unfold payoff gain total spend
  field_simp
  ring

/-- Ex-ante best response to ex-post bargaining. The investor pays all
of the sunk expenditure but captures only the derived share of savings. -/
theorem response_iff (hB : 0 < B) (hc : 0 ≤ c) (hk : 0 < k) (hq : 0 ≤ q) :
    (0 ≤ z ∧ ∀ y, 0 ≤ y → payoff a B c k q y ≤ payoff a B c k q z) ↔
      z = response a B c k q := by
  have hs := retained hq
  have he : response a B c k q = choice a B (c / share q) (k / share q) 0 := by
    unfold response choice
    congr 2
    field_simp
  rw [he, ← optimal_iff hB (div_nonneg hc hs.le) (div_pos hk hs) le_rfl]
  refine and_congr_right fun _ ↦ forall_congr' fun y ↦ forall_congr' fun _ ↦ ?_
  rw [scaled hs, scaled hs, mul_le_mul_iff_right₀ hs, sub_le_sub_iff_left]

/-- Bargaining cannot raise investment above the joint optimum. -/
theorem no_overinvestment (hB : 0 < B) (hk : 0 < k) (hq : q ≤ 1) :
    response a B c k q ≤ choice a B c k 0 := by
  have hs : share q ≤ 1 := by unfold share; linarith
  exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub (mul_le_of_le_one_left hB.le hs) le_rfl) (by positivity)))

/-- Hold-up is strict exactly when retained marginal savings fall short
of marginal expenditure at a positive efficient investment. -/
theorem underinvest_iff (hk : 0 < k) :
    response a B c k q < choice a B c k 0 ↔
      0 < choice a B c k 0 ∧ share q * B < c + 2 * k * choice a B c k 0 := by
  let x := choice a B c k 0
  have hd : 0 < 2 * k := by positivity
  rw [response, max_lt_iff, min_lt_iff]
  refine and_congr_right fun hx ↦ ?_
  have he : x = min (1 / B - a) ((B - c) / (2 * k)) := by
    exact max_eq_right (le_of_not_gt fun hm ↦ hx.ne (max_eq_left hm.le).symm)
  have hl : x ≤ 1 / B - a := he.trans_le (min_le_left _ _)
  change (1 / B - a < x ∨ (share q * B - c) / (2 * k) < x) ↔ share q * B < c + 2 * k * x
  rw [or_iff_right hl.not_gt, div_lt_iff₀ hd]
  constructor <;> intro h <;> linarith

/-- Least fraction of gross savings reserved for the investor before
bargaining. Zero investment needs no protection. -/
def floorShare (a B c k : ℝ) :=
  let x := choice a B c k 0
  if 0 < x then max 0 ((3 * (c + 2 * k * x) - B) / (2 * B)) else 0

/-- All and only admissible contracts implementing the unique joint choice. -/
theorem efficient_iff (hB : 0 < B) (hk : 0 < k) (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    response a B c k q = choice a B c k 0 ↔ floorShare a B c k ≤ q := by
  have hl : response a B c k q ≤ choice a B c k 0 := no_overinvestment hB hk h₁
  have he : response a B c k q = choice a B c k 0 ↔ ¬ response a B c k q < choice a B c k 0 :=
    ⟨fun h ↦ h.not_lt, fun h ↦ le_antisymm hl (le_of_not_gt h)⟩
  rw [he, underinvest_iff hk]
  unfold floorShare
  dsimp only
  split
  next h =>
    rw [max_le_iff, and_iff_right h₀, div_le_iff₀ (by positivity : 0 < 2 * B),
      and_iff_right h, not_lt]
    unfold share
    constructor <;> intro hh <;> linarith
  next h => simp [h, h₀]

theorem least_protection (hB : 0 < B) (hk : 0 < k) (a c : ℝ) :
    IsLeast {q : ℝ | q ∈ Set.Icc 0 1 ∧ response a B c k q = choice a B c k 0}
      (floorShare a B c k) := by
  have h₀ : 0 ≤ floorShare a B c k := by
    unfold floorShare
    dsimp only
    split
    · exact le_max_left _ _
    · exact le_rfl
  have hone : response a B c k 1 = choice a B c k 0 := by
    have hs : share 1 = 1 := by unfold share; norm_num
    simp [response, choice, hs]
  have h₁ := (efficient_iff hB hk zero_le_one le_rfl).mp hone
  exact ⟨⟨⟨h₀, h₁⟩, (efficient_iff hB hk h₀ h₁).mpr le_rfl⟩,
    fun _ h ↦ (efficient_iff hB hk h.1.1 h.1.2).mp h.2⟩

/-- Minimum contingent payment above the existing bargain when
the efficient investment can be verified. -/
def premium (a B c k q : ℝ) :=
  payoff a B c k q (response a B c k q) - payoff a B c k q (choice a B c k 0)

/-- Nonnegative transfers only. The investor can choose any nonnegative
investment. Ties are permitted. -/
def Implements (a B c k q : ℝ) (T : ℝ → ℝ) : Prop :=
  (∀ y, 0 ≤ y → 0 ≤ T y) ∧ ∀ y, 0 ≤ y →
    payoff a B c k q y + T y ≤ payoff a B c k q (choice a B c k 0) + T (choice a B c k 0)

def bonus (x d y : ℝ) : ℝ := if y = x then d else 0

theorem bonus_iff (hB : 0 < B) (hc : 0 ≤ c) (hk : 0 < k) (hq : 0 ≤ q) (d : ℝ) :
    Implements a B c k q (bonus (choice a B c k 0) d) ↔ premium a B c k q ≤ d := by
  have h := (response_iff (a := a) hB hc hk hq).mpr rfl
  have hx : 0 ≤ choice a B c k 0 := le_max_left _ _
  unfold premium
  constructor
  · rintro ⟨hn, hm⟩
    have hl := hm _ h.1
    rw [show bonus (choice a B c k 0) d (choice a B c k 0) = d by simp [bonus]] at hl
    linarith [hn _ h.1]
  · intro hd
    have hpos : 0 ≤ d := by linarith [h.2 _ hx]
    constructor
    · intro y _
      unfold bonus
      split
      · exact hpos
      · exact le_rfl
    · intro y hy
      by_cases he : y = choice a B c k 0
      · rw [he]
      · simp only [bonus, ite_eq_right he, ↓reduceIte, add_zero]
        linarith [h.2 y hy]

/-- No nonnegative payment schedule can implement the target more cheaply. -/
theorem least_payment (hB : 0 < B) (hc : 0 ≤ c) (hk : 0 < k) (hq : 0 ≤ q) (a : ℝ) :
    IsLeast {d : ℝ | ∃ T, Implements a B c k q T ∧ T (choice a B c k 0) = d}
      (premium a B c k q) := by
  refine ⟨⟨_, (bonus_iff (a := a) hB hc hk hq _).mpr le_rfl, by simp [bonus]⟩, ?_⟩
  rintro d ⟨T, hT, rfl⟩
  have hy := ((response_iff (a := a) hB hc hk hq).mpr rfl).1
  unfold premium
  linarith [hT.1 _ hy, hT.2 _ hy]

/-- The two other parties can cover the minimum transfer out of their
combined gains at the efficient target. -/
theorem affordable (hB : 0 < B) (hc : 0 ≤ c) (hk : 0 < k) (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    premium a B c k q ≤ (1 - share q) * gain a B (choice a B c k 0) := by
  have hy := ((response_iff (a := a) hB hc hk h₀).mpr rfl).1
  have hs : share q ≤ 1 := by unfold share; linarith
  have hl := mul_nonneg (sub_nonneg.mpr hs) (gain_nonneg (a := a) hB hy)
  have he := ((optimal_iff (a := a) hB hc hk (le_refl 0)).mpr rfl).2 _ hy
  unfold premium payoff gain
  unfold gain at hl
  unfold total at he
  linarith

/-- Under strict hold-up the minimum pays just enough to tie the original
best response. Any larger target bonus makes the target strictly preferred. -/
theorem strict_bonus (hB : 0 < B) (hc : 0 ≤ c) (hk : 0 < k) (hq : 0 ≤ q)
    (hne : response a B c k q ≠ choice a B c k 0) (d : ℝ) :
    (∀ y, 0 ≤ y → y ≠ choice a B c k 0 →
      payoff a B c k q y < payoff a B c k q (choice a B c k 0) + d) ↔
      premium a B c k q < d := by
  have h := (response_iff (a := a) hB hc hk hq).mpr rfl
  unfold premium
  constructor
  · intro hh
    linarith [hh _ h.1 hne]
  · intro hd y hy _
    linarith [h.2 y hy]

/-- The split is applied to realized external savings in the production
model. The two efficient industries may have different active pools. -/
theorem realized {I : Type} [DecidableEq I] [Fintype I] {b : I → ℝ} {x y : Profile I}
    (ha : 0 < a) (hz : 0 ≤ z) (hb : ∀ i, 0 < b i) (hq : q ≤ 1)
    (hx : Optimal (menu I (1 / (a + 0))) b x)
    (hy : Optimal (menu I (1 / (a + z))) b y)
    (hn : Nash ((1 - q) * (x none - y none)) (u - q * (x none - y none)) v w) :
    u - spend c k z = payoff a (∑ i, b i) c k q z := by
  have he : x none - y none = gain a (∑ i, b i) z := by
    rw [cost (by positivity) hb hx, cost (by positivity) hb hy]
    simp [gain]
  rw [he] at hn
  have hB : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ ↦ (hb i).le
  have hg : 0 ≤ gain a (∑ i, b i) z :=
    sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hz) hB)))
  rw [((allocation hg hq).mp hn).1]
  rfl

/-- Complete hold-up with three equal bargainers and an interior social optimum. -/
theorem shutdown :
    response (1/4) 2 1 4 0 = 0 ∧ choice (1/4) 2 1 4 0 = 1/8 ∧
      floorShare (1/4) 2 1 4 = 1 ∧ premium (1/4) 2 1 4 0 = 5/48 := by
  norm_num [response, share, choice, floorShare, premium, payoff, gain, spend, max_def, min_def]

/-- Sharing need not reduce investment when self-sufficiency binds. -/
theorem saturation :
    response (3/8) 2 0 1 0 = 1/8 ∧ choice (3/8) 2 0 1 0 = 1/8 ∧
      floorShare (3/8) 2 0 1 = 0 := by
  norm_num [response, share, choice, floorShare, max_def, min_def]

end MathEconLibExamples.SparseIndustry.Substitution.Adoption.Bargaining
