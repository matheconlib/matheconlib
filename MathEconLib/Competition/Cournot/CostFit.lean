/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.Cournot.AggregateRegret
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Fitting a common marginal cost from aggregate Cournot output

Neither the division of output nor the nonnegative, time-invariant marginal cost
is observed. For a fixed number of firms the smallest compatible external regret
bound is obtained by equal sharing and one explicit cost. If production occurs,
that cost is unique at the minimum. If the market is always shut down, every
higher cost works as well.

Write `z` for equal-share quantities, `p` for observed prices before costs and
`m` for mean equal-share output. The unconstrained cost makes the best constant
deviation equal to `m`. Project it onto the nonnegative half-line. The proof
allows the best deviation itself to be zero. Demand intercepts and slopes may
vary across dates. With fixed inverse demand and a nonnegative implied cost,
the exact bound reduces to the slope times total squared output deviations
divided by the number of firms. As in `AggregateRegret`, gains are cumulative and signed.
-/

@[expose] public noncomputable section

namespace MathEconLib.Competition.Cournot

open Finset

variable {T : Type*} [Fintype T]

/-- The least nonnegative constant cost minimizing the best fixed deviation
gain for a firm with quantities `z`, prices `p` before cost and slopes `b`. -/
def fittedCost (p b z : T → ℝ) : ℝ :=
  let m := (∑ t, z t) / Fintype.card T
  max 0 (((∑ t, (p t + b t * z t)) - 2 * (∑ t, b t) * m) / Fintype.card T)

namespace CostFit

private def score (c x : ℝ) := (max x 0) ^ 2 - 2 * c * x

private theorem left (c x y : ℝ) (hc : 0 ≤ c) (hx : x ≤ c) (hy : y < x) :
    score c x ≤ score c y ∧ (score c y ≤ score c x ↔ c = 0) := by
  by_cases h : c = 0
  · subst c
    simp [score, max_eq_right hx, max_eq_right (hy.le.trans hx)]
  have hp := lt_of_le_of_ne hc (Ne.symm h)
  have hs : score c x < score c y := by
    unfold score
    rcases le_total x 0 with h0 | h0
    · rw [max_eq_right h0, max_eq_right (hy.le.trans h0)]
      linarith [mul_pos hp (sub_pos.mpr hy)]
    rw [max_eq_left h0]
    rcases le_total 0 y with h1 | h1
    · rw [max_eq_left h1]
      linarith [mul_pos (sub_pos.mpr hy) (show 0 < 2 * c - x - y by linarith)]
    · rw [max_eq_right h1]
      linarith [mul_nonneg h0 (sub_nonneg.mpr hx), mul_pos hp (sub_pos.mpr hy),
        mul_nonpos_of_nonneg_of_nonpos hc h1]
  exact ⟨hs.le, ⟨fun hle => (hs.not_ge hle).elim, fun he => (h he).elim⟩⟩

private theorem right (c y : ℝ) (hc : 0 ≤ c) (hy : c < y) : score c c < score c y := by
  unfold score
  rw [max_eq_left hc, max_eq_left (hc.trans hy.le)]
  linarith [sq_pos_of_pos (sub_pos.mpr hy)]

private theorem compare (A N c k : ℝ) (hN : 0 < N) (hc : 0 ≤ c) (hk : 0 ≤ k) :
    let u := max 0 ((A - c) / N)
    score c (A - N * u) ≤ score c (A - N * k) ∧
      (score c (A - N * k) ≤ score c (A - N * u) ↔ k = u ∨ c = 0 ∧ u ≤ k) := by
  let u := max 0 ((A - c) / N)
  have bound : A - N * u ≤ c := by
    have hh := (div_le_iff₀ hN).mp (le_max_right 0 ((A - c) / N))
    unfold u
    linarith
  change score c (A - N * u) ≤ score c (A - N * k) ∧
    (score c (A - N * k) ≤ score c (A - N * u) ↔ k = u ∨ c = 0 ∧ u ≤ k)
  rcases lt_trichotomy k u with h | h | h
  · have hpos : 0 < u := hk.trans_lt h
    have he : A - N * u = c := by
      have hdiv : 0 < (A - c) / N := (lt_max_iff.mp hpos).resolve_left (lt_irrefl _)
      dsimp [u]
      rw [max_eq_right hdiv.le, mul_div_cancel₀ _ hN.ne']
      ring
    rw [he]
    have hs := right c (A - N * k) hc (by linarith [mul_lt_mul_of_pos_left h hN])
    simp [hs.le, hs.not_ge, h.ne, h.not_ge]
  · rw [h]
    simp
  · have hs := left c (A - N * u) (A - N * k) hc bound
      (by linarith [mul_lt_mul_of_pos_left h hN])
    exact ⟨hs.1, by simp [hs.2, h.ne', h.le]⟩

private theorem identity (p b z : T → ℝ) (k : ℝ) (hB : 0 < ∑ t, b t)
    (hN : 0 < (Fintype.card T : ℝ)) :
    let N : ℝ := Fintype.card T
    let B := ∑ t, b t
    let A := ∑ t, (p t + b t * z t)
    let c := 2 * B * ((∑ t, z t) / N)
    4 * B * fixedGain (fun t => p t - k) b z =
      score c (A - N * k) + 2 * c * A - 4 * B * ∑ t, p t * z t := by
  have hA : (∑ t, (p t - k + b t * z t)) =
      (∑ t, (p t + b t * z t)) - (Fintype.card T : ℝ) * k := by
    simp only [sub_add_eq_add_sub, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hC : (∑ t, (p t - k) * z t) = (∑ t, p t * z t) - k * ∑ t, z t := by
    simp only [sub_mul, sum_sub_distrib, mul_sum]
  dsimp only [fixedGain, score]
  rw [hA, hC, mul_sub, mul_div_cancel₀ _ (by positivity : 4 * (∑ t, b t) ≠ 0)]
  have he := mul_div_cancel₀ (∑ t, z t) hN.ne'
  linear_combination -4 * (∑ t, b t) * k * he

end CostFit

/-- The fitted cost minimizes gain. The reverse inequality characterizes every
minimizer, including the flat region when the firm never produces. -/
theorem fixedGain_fittedCost [Nonempty T] (p b z : T → ℝ) (hb : 0 < ∑ t, b t)
    (hz : ∀ t, 0 ≤ z t) (k : ℝ) (hk : 0 ≤ k) :
    let u := fittedCost p b z
    let G := fun v => fixedGain (fun t => p t - v) b z
    G u ≤ G k ∧ (G k ≤ G u ↔ k = u ∨ (∑ t, z t) = 0 ∧ u ≤ k) := by
  have hN : 0 < (Fintype.card T : ℝ) := by positivity
  have hZ : 0 ≤ ∑ t, z t := sum_nonneg fun t _ => hz t
  have hpos : 0 < 4 * ∑ t, b t := by positivity
  have H := CostFit.compare (∑ t, (p t + b t * z t)) (Fintype.card T)
    (2 * (∑ t, b t) * ((∑ t, z t) / Fintype.card T)) k hN (by positivity) hk
  dsimp only [fittedCost]
  have scale (x y : ℝ) : x ≤ y ↔ 4 * (∑ t, b t) * x ≤ 4 * (∑ t, b t) * y :=
    ⟨fun e => mul_le_mul_of_nonneg_left e hpos.le, fun e => le_of_mul_le_mul_left e hpos⟩
  rw [scale (fixedGain _ _ _) (fixedGain _ _ _),
    scale (fixedGain (fun t => p t - k) b z) (fixedGain _ _ _)]
  simp only [CostFit.identity p b z _ hb hN, sub_le_sub_iff_right, add_le_add_iff_right]
  simpa [hb.ne', hN.ne', div_eq_zero_iff] using H

/-- Exact aggregate test when both firm shares and a common nonnegative
constant cost are missing. The right side contains only observables. -/
theorem exists_cost_allocation_regret_le_iff [Nonempty T] (n : ℕ) (hn : 0 < n)
    (a b Q : T → ℝ) (hb : 0 < ∑ t, b t) (hQ : ∀ t, 0 ≤ Q t) (ε : ℝ) :
    (∃ k : ℝ, 0 ≤ k ∧ ∃ q : T → Fin n → ℝ, Allocates Q q ∧
      ExternalRegretLE a b (fun _ => k) q ε) ↔
      let p := fun t => a t - b t * Q t
      let z := fun t => Q t / n
      fixedGain (fun t => p t - fittedCost p b z) b z ≤ ε := by
  let p := fun t => a t - b t * Q t
  let z := fun t => Q t / n
  constructor
  · rintro ⟨k, hk, H⟩
    have h := (exists_allocation_regret_le_iff n hn a b (fun _ => k) Q hb hQ ε).mp H
    have hz (t : T) : 0 ≤ z t := div_nonneg (hQ t) (by positivity)
    exact (fixedGain_fittedCost p b z hb hz k hk).1.trans h
  · intro H
    exact ⟨fittedCost p b z, le_max_left _ _,
      (exists_allocation_regret_le_iff n hn a b (fun _ => fittedCost p b z) Q hb hQ ε).mpr H⟩

/-- When at least one date has positive output, every allocation attaining
the smallest compatible regret bound identifies the same marginal cost. -/
theorem cost_eq_fittedCost_of_regret_le [Nonempty T] (n : ℕ) (hn : 0 < n)
    (a b Q : T → ℝ) (hb : 0 < ∑ t, b t) (hQ : ∀ t, 0 ≤ Q t)
    (hprod : ∃ t, 0 < Q t) (k : ℝ) (hk : 0 ≤ k)
    (q : T → Fin n → ℝ) (hq : Allocates Q q) :
    let p := fun t => a t - b t * Q t
    let z := fun t => Q t / n
    ExternalRegretLE a b (fun _ => k) q
      (fixedGain (fun t => p t - fittedCost p b z) b z) → k = fittedCost p b z := by
  intro p z H
  have hz (t : T) : 0 ≤ z t := div_nonneg (hQ t) (by positivity)
  obtain ⟨t, ht⟩ := hprod
  have hsum : 0 < ∑ s, z s :=
    lt_of_lt_of_le (div_pos ht (by positivity : 0 < (n : ℝ)))
      (single_le_sum (fun s _ => hz s) (mem_univ t))
  have h := (exists_allocation_regret_le_iff n hn a b (fun _ => k) Q hb hQ _).mp ⟨q, hq, H⟩
  exact ((fixedGain_fittedCost p b z hb hz k hk).2.mp h).resolve_right
    (fun e => hsum.ne' e.1)


/-- With fixed demand and a nonnegative implied marginal cost, the minimum
regret is proportional to aggregate output dispersion. Here `m` is average
output per firm per date. No individual output data enter the test. -/
theorem exists_cost_allocation_regret_le_iff_variance [Nonempty T] (n : ℕ) (hn : 0 < n)
    (a b : ℝ) (hb : 0 < b) (Q : T → ℝ) (hQ : ∀ t, 0 ≤ Q t)
    (m : ℝ) (hm : ∑ t, Q t = Fintype.card T * (n * m))
    (ha : b * (n + 1) * m ≤ a) (ε : ℝ) :
    (∃ k : ℝ, 0 ≤ k ∧ ∃ q : T → Fin n → ℝ, Allocates Q q ∧
      ExternalRegretLE (fun _ => a) (fun _ => b) (fun _ => k) q ε) ↔
      b / n * ∑ t, (Q t - n * m) ^ 2 ≤ ε := by
  let N : ℝ := Fintype.card T
  have hN : 0 < N := by unfold N; positivity
  have hnr : 0 < (n : ℝ) := by positivity
  have hB : (∑ _ : T, b) = N * b := by simp [N]
  have hp : 0 < ∑ _ : T, b := by rw [hB]; exact mul_pos hN hb
  let z (t : T) := Q t / n
  let p (t : T) := a - b * Q t
  let u := a - b * (n + 1) * m
  have hz : ∑ t, z t = N * m := by
    unfold z
    apply mul_left_cancel₀ hnr.ne'
    rw [mul_sum]
    simp only [mul_div_cancel₀ _ hnr.ne', hm]
    unfold N
    ring
  have hA : ∑ t, (p t + b * z t) = N * u + 2 * (N * b) * m := by
    unfold p
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hm, hz, sum_const,
      card_univ, nsmul_eq_mul]
    unfold u N
    ring
  have fit : fittedCost p (fun _ => b) z = u := by
    unfold fittedCost
    dsimp only
    rw [hA, hB, hz]
    change max 0 ((N * u + 2 * (N * b) * m - 2 * (N * b) * (N * m / N)) / N) = u
    rw [mul_div_cancel_left₀ _ hN.ne', add_sub_cancel_right, mul_div_cancel_left₀ _ hN.ne',
      max_eq_right (show 0 ≤ u from sub_nonneg.mpr ha)]
  have hm0 : 0 ≤ m := by
    apply le_of_mul_le_mul_left _ hN
    rw [mul_zero, ← hz]
    exact sum_nonneg fun t _ => div_nonneg (hQ t) hnr.le
  have hc : ∑ t, (p t - u + b * z t) = 2 * (N * b) * m := by
    simp only [sub_add_eq_add_sub, sum_sub_distrib, hA, sum_const, card_univ, nsmul_eq_mul]
    unfold N
    ring
  have hs : (2 * (N * b) * m) ^ 2 / (4 * (N * b)) = N * b * m ^ 2 := by
    apply (div_eq_iff (by positivity : 4 * (N * b) ≠ 0)).mpr
    ring
  have point (t : T) :
      b / n * (Q t - n * m) ^ 2 + (p t - u) * z t =
        b * m ^ 2 + b * m * (1 - (n : ℝ)) * (z t - m) := by
    have he : Q t = n * z t := (mul_div_cancel₀ (Q t) hnr.ne').symm
    unfold p u
    rw [he, ← mul_sub, mul_pow, ← mul_assoc, sq (n : ℝ), ← mul_assoc, div_mul_cancel₀ _ hnr.ne']
    ring
  have hzero : ∑ t, (z t - m) = 0 := by
    rw [sum_sub_distrib, hz, sum_const, card_univ, nsmul_eq_mul]
    exact sub_self _
  have eq := sum_congr (show (univ : Finset T) = univ from rfl) (fun t _ => point t)
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, ← mul_sum, hzero, mul_zero, add_zero] at eq
  rw [exists_cost_allocation_regret_le_iff n hn _ _ _ hp hQ]
  change fixedGain (fun t => p t - fittedCost p (fun _ => b) z) (fun _ => b) z ≤ ε ↔ _
  rw [fit]
  unfold fixedGain
  rw [hc, hB, max_eq_left (by positivity : 0 ≤ 2 * (N * b) * m), hs]
  unfold N
  constructor <;> intro h <;> linarith

end MathEconLib.Competition.Cournot
