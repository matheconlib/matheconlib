/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.AssetPricing.IntervalRounding
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sharp interval approximation with distinct prices

For small s, prices 0, 1, 1 + s, φ with interior masses φs and s force the
ratio to approach φ. The alternating report pays at most s(1 + s). Every
binary interval report loses at least s(φ - 26s) at one of two strikes.
-/
@[expose] public noncomputable section
namespace MathEconLib.Examples.CompressedCall.Golden
open MathEconLib.Probability Finset
open scoped goldenRatio

/-- The two middle prices are separated by s. -/
def price (s : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 1 + s else φ

/-- Pair the first and third prices, and the second and fourth. -/
def alternate (i : Fin 4) := decide (i = 1 ∨ i = 3)

variable {s : ℝ}

private theorem bounds : 3 / 2 < φ ∧ φ < 2 := by
  constructor
  · nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  exact Real.goldenRatio_lt_two

theorem ordered (h : s ∈ Set.Ioo (0 : ℝ) (1 / 100)) : StrictMono (price s) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [price] at * <;>
    linarith [h.1, h.2, bounds.1, Real.sqrt_nonneg (5 : ℝ)]

/-- Probability assigned to each endpoint. -/
def mass (s : ℝ) := (1 - (φ + 1) * s) / 2

private theorem heavy (h : s ∈ Set.Ioo (0 : ℝ) (1 / 100)) : 1 / 4 ≤ mass s := by
  unfold mass
  nlinarith [h.1, h.2, bounds.2]

/-- Equal endpoint masses and unequal positive interior masses. -/
def prior (h : s ∈ Set.Ioo (0 : ℝ) (1 / 100)) : FinDist (Fin 4) :=
  ⟨fun i => if i = 1 then φ * s else if i = 2 then s else mass s,
    by
      intro i
      dsimp only
      split_ifs
      · exact (mul_pos Real.goldenRatio_pos h.1).le
      · exact h.1.le
      · linarith [heavy h],
    by norm_num [Fin.sum_univ_four, mass]; ring⟩

private theorem off (u K : ℝ) : regret u K false = max 0 (u - K) := by simp [regret]
private theorem on' (u K : ℝ) : regret u K true = max 0 (K - u) := by
  simp only [regret, ite_true, max_def]
  split_ifs <;> linarith

set_option maxHeartbeats 1200000 in
-- Normalize the three possible exercise policies over four states.
theorem upper (h : s ∈ Set.Ioo (0 : ℝ) (1 / 100)) (K : ℝ) :
    call (price s) (prior h) K - compressed (price s) alternate (prior h) K ≤ s * (1 + s) := by
  have a := h.1
  have b := h.2
  have c := bounds.1
  have e := bounds.2
  have pay (d : Bool → Bool) : call (price s) (prior h) K -
      compressed (price s) alternate (prior h) K ≤
      ∑ i, (prior h).pmf i * regret (price s i) K (d (alternate i)) :=
    (loss_isLeast (price s) alternate (prior h) K).2 ⟨d, rfl⟩
  rcases le_or_gt K 0 with k | k
  · refine (pay (fun _ => true)).trans ?_
    simp [Fin.sum_univ_four, prior, price, on', max_eq_left (show K ≤ 0 from k),
      max_eq_left (show K - 1 ≤ 0 by linarith), max_eq_left (show K - (1 + s) ≤ 0 by linarith),
      max_eq_left (show K - φ ≤ 0 by linarith)]
    nlinarith
  rcases le_or_gt φ K with t | t
  · refine (pay (fun _ => false)).trans ?_
    simp [Fin.sum_univ_four, prior, price, off,
      max_eq_left (show -K ≤ 0 by linarith), max_eq_left (show 1 - K ≤ 0 by linarith),
      max_eq_left (show 1 + s - K ≤ 0 by linarith), max_eq_left (show φ - K ≤ 0 by linarith)]
    nlinarith
  refine (pay id).trans ?_
  simp only [Fin.sum_univ_four, prior, FinDist.pmf]
  suffices φ * s * max 0 (K - 1) + s * max 0 (1 + s - K) ≤ s * (1 + s) by
    simpa [price, alternate, off, on', max_eq_left (show -K ≤ 0 by linarith),
      max_eq_left (show K - φ ≤ 0 by linarith)] using this
  have z : φ ^ 2 * s = (φ + 1) * s := congrArg (fun y : ℝ => y * s) Real.goldenRatio_sq
  have m := mul_nonneg (mul_pos Real.goldenRatio_pos a).le (sub_pos.mpr t).le
  simp only [max_def]
  have aux := mul_pos Real.goldenRatio_pos a
  split_ifs <;> nlinarith [mul_le_mul_of_nonneg_right e.le (sq_nonneg s)]

private theorem nn (u K : ℝ) (e : Bool) : 0 ≤ regret u K e := by
  cases e <;> simp [off, on']

set_option maxHeartbeats 1200000 in
-- Compare the four state regrets at each of the two test strikes.
theorem lower (h : s ∈ Set.Ioo (0 : ℝ) (1 / 100)) (r : Fin 4 → Bool)
    (hr : IntervalReport (price s) r) :
    ∃ K, s * (φ - 26 * s) ≤ call (price s) (prior h) K - compressed (price s) r (prior h) K := by
  have a := h.1
  have b := h.2
  have c := bounds.1
  have e := bounds.2
  have m := heavy h
  have ms : 0 ≤ mass s := by linarith
  have fs := mul_pos Real.goldenRatio_pos a
  have top : s * (φ - 26 * s) ≤ mass s * (8 * s) := by nlinarith
  have lose (K : ℝ) : ∃ d : Bool → Bool,
      mass s * regret 0 K (d (r 0)) + φ * s * regret 1 K (d (r 1)) +
        s * regret (1 + s) K (d (r 2)) + mass s * regret φ K (d (r 3)) =
        call (price s) (prior h) K - compressed (price s) r (prior h) K := by
    obtain ⟨d, hd⟩ := (loss_isLeast (price s) r (prior h) K).1
    simp only [prior, FinDist.pmf, Fin.sum_univ_four] at hd
    exact ⟨d, by simpa [price, prior] using hd⟩
  by_cases l : r 0 = r 1
  · obtain ⟨d, hd⟩ := lose (8 * s)
    refine ⟨8 * s, ?_⟩
    rw [← hd, l]
    have z := mul_nonneg a.le (nn (1 + s) (8 * s) (d (r 2)))
    have w := mul_nonneg ms (nn φ (8 * s) (d (r 3)))
    cases d (r 1)
    · rw [off, off, max_eq_left (by linarith), max_eq_right (by linarith)]
      linarith [mul_le_mul_of_nonneg_right e.le (sq_nonneg s), sq_nonneg s]
    rw [on', on', max_eq_right (by linarith), max_eq_left (by linarith)]
    linarith
  have same (i : Fin 4) (hi : 1 ≤ i) : r i = r 1 := by
    have ne : r 0 ≠ r i := fun eq => l (hr 0 1 i ((ordered h).monotone (by decide))
      ((ordered h).monotone hi) eq)
    cases h0 : r 0 <;> cases h1 : r 1 <;> cases hi' : r i <;> grind
  obtain ⟨d, hd⟩ := lose (φ - 8 * s)
  refine ⟨φ - 8 * s, ?_⟩
  rw [← hd, same 2 (by decide), same 3 (by decide)]
  have z := mul_nonneg ms (nn 0 (φ - 8 * s) (d (r 0)))
  cases d (r 1)
  · rw [off, off, off, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_right (by linarith)]
    linarith
  rw [on', on', on', max_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_left (by linarith)]
  have eq : φ ^ 2 * s = (φ + 1) * s := congrArg (fun y : ℝ => y * s) Real.goldenRatio_sq
  linarith [mul_le_mul_of_nonneg_right e.le (sq_nonneg s), sq_nonneg s]

/-- Even the unrestricted binary optimum has a positive denominator on this family. -/
theorem positive_floor (h : s ∈ Set.Ioo (0 : ℝ) (1 / 100)) (r : Fin 4 → Bool)
    {ε : ℝ} (he : ∀ K, call (price s) (prior h) K - compressed (price s) r (prior h) K ≤ ε) :
    0 < s * (φ - 26 * s) ∧ s * (φ - 26 * s) ≤ φ * ε := by
  obtain ⟨q, hq, bound⟩ := rounding (price s) r (prior h) Real.one_lt_goldenRatio
    Real.goldenRatio_sq (fun _ _ e => congrArg r ((ordered h).injective e)) he
  obtain ⟨K, hk⟩ := lower h q hq
  exact ⟨mul_pos h.1 (by linarith [h.2, bounds.1]), hk.trans (bound K)⟩

/-- Every smaller factor fails on a strictly increasing four-price model. -/
theorem sharp (C : ℝ) (hc : C < φ) :
    ∃ (x : Fin 4 → ℝ) (p : FinDist (Fin 4)) (ε : ℝ), StrictMono x ∧ 0 < ε ∧
      (∀ K, call x p K - compressed x alternate p K ≤ ε) ∧
      ∀ q : Fin 4 → Bool, IntervalReport x q →
        ∃ K, C * ε < call x p K - compressed x q p K := by
  let t := min (1 / 200 : ℝ) ((φ - C) / 30)
  have ht : t ∈ Set.Ioo (0 : ℝ) (1 / 100) :=
    ⟨lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨price t, prior ht, t * (1 + t), ordered ht, mul_pos ht.1 (by linarith [ht.1]),
    upper ht, fun q hq => ?_⟩
  obtain ⟨K, hk⟩ := lower ht q hq
  have ht' : t ≤ (φ - C) / 30 := min_le_right _ _
  have e : C * (1 + t) < φ - 26 * t := by nlinarith [ht.1, bounds.2]
  exact ⟨K, lt_of_lt_of_le (by linarith only [mul_lt_mul_of_pos_left e ht.1]) hk⟩

/-- The sharp uniform factor for injective terminal prices, over all finite
laws, state spaces and report alphabets. -/
theorem least_factor :
    IsLeast {C : ℝ | ∀ {S B : Type} [Fintype S] [Fintype B] [DecidableEq B]
      (x : S → ℝ) (r : S → B) (p : FinDist S) (ε : ℝ), Function.Injective x →
      (∀ K, call x p K - compressed x r p K ≤ ε) →
        ∃ q : S → B, IntervalReport x q ∧
          ∀ K, call x p K - compressed x q p K ≤ C * ε} φ := by
  constructor
  · intro S B _ _ _ x r p ε hx hε
    exact rounding x r p Real.one_lt_goldenRatio Real.goldenRatio_sq
      (fun _ _ e => congrArg r (hx e)) hε
  intro C good
  by_contra! hc
  obtain ⟨x, p, ε, hx, -, hε, bad⟩ := sharp C hc
  obtain ⟨q, hq, bound⟩ := good x alternate p ε hx.injective hε
  obtain ⟨K, hk⟩ := bad q hq
  exact hk.not_ge (bound K)

end MathEconLib.Examples.CompressedCall.Golden
