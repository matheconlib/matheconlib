/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness and long-run meaning of average-reward solutions

`StochasticBellman.bias_exists` constructs a bias `w` and gain `g` with
`bellman M 1 w = w + g` under a cross-state row bound `RowBound M k`, `k < 1`.
This file shows what such a solution determines.

* `gain_unique`: any two average-reward solutions have the same gain. No mixing
  assumption is used, and the bias itself can fail to be unique.
* `eq_const_add_of_solutions`: under the row bound, two solutions differ by a
  constant bias shift. `existsUnique_normalized_bias` fixes the shift at a
  reference state.
* `iterate_bellman_bounds` and `tendsto_iterate_bellman_div`: the optimal total
  over `n` periods with zero terminal payoff stays within the bias range of `n * g`,
  so `g` is the optimal long-run average reward.
* `iterate_policyStep_le_of_greedy`: a stationary policy that attains the maximum
  in an average-reward solution is average optimal. Over every horizon it trails
  any feasible stationary policy by at most the bias range.

Point masses at distinct states have row distance one, so these results need the
row bound only where stated. `MathEconLibTest.DynamicProgramming.AverageReward`
shows that the bound with `k = 1` admits no solution in a two-trap model, and that
without it the bias can fail to be unique even though the gain is.

## References

* Martin L. Puterman (1994), *Markov Decision Processes: Discrete Stochastic
  Dynamic Programming*, §8.4 (optimality equations, uniqueness of the gain and of the
  bias up to a constant in unichain models) and §8.5 (span contraction in value
  iteration). <https://doi.org/10.1002/9780470316887>.
* Dimitri P. Bertsekas (2012), *Dynamic Programming and Optimal Control*, Vol. II,
  4th ed., §5.1–§5.3 (average cost per stage: Bellman's equation and the
  interpretation of the gain as the optimal long-run average).
  <http://www.athenasc.com/dpbook.html>.

These are textbook results. The contribution here is a finite-state formalization
that reuses the existing stochastic model, its span step and the existence theorem.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal Filter
open scoped Topology

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] (M : Model S A)

/-! ### Constant shifts and monotonicity -/

section Shifts

variable (β : ℝ≥0)

/-- Adding a constant to the continuation adds its discounted value to every score. -/
theorem score_const_add (c : ℝ) (v : S → ℝ) (s : S) (a : A) :
    score M β (fun i => c + v i) s a = (β : ℝ) * c + score M β v s a := by
  simp only [score, FinDist.expect_const_add]
  ring

/-- The optimal update commutes with constant shifts, scaled by the discount. -/
theorem bellman_const_add (c : ℝ) (v : S → ℝ) (s : S) :
    bellman M β (fun i => c + v i) s = (β : ℝ) * c + bellman M β v s := by
  obtain ⟨a, ha, he⟩ := attained M β (fun i => c + v i) s
  obtain ⟨b, hb, hf⟩ := attained M β v s
  have h₁ := score_le_bellman M β v s ha
  have h₂ := score_le_bellman M β (fun i => c + v i) s hb
  rw [score_const_add M β c v s a] at he
  rw [score_const_add M β c v s b] at h₂
  linarith only [he, hf, h₁, h₂]

theorem score_mono {v w : S → ℝ} (h : ∀ i, v i ≤ w i) (s : S) (a : A) :
    score M β v s a ≤ score M β w s a := by
  have hm := mul_le_mul_of_nonneg_left ((M.row s a).expect_mono v w h) β.coe_nonneg
  unfold score
  linarith only [hm]

/-- The optimal update is monotone in the continuation. -/
theorem bellman_mono {v w : S → ℝ} (h : ∀ i, v i ≤ w i) (s : S) :
    bellman M β v s ≤ bellman M β w s := by
  obtain ⟨a, ha, he⟩ := attained M β v s
  rw [he]
  exact (score_mono M β h s a).trans (score_le_bellman M β w s ha)

theorem policyStep_const_add (π : S → A) (c : ℝ) (v : S → ℝ) (s : S) :
    policyStep M β π (fun i => c + v i) s = (β : ℝ) * c + policyStep M β π v s :=
  score_const_add M β c v s (π s)

theorem policyStep_mono (π : S → A) {v w : S → ℝ} (h : ∀ i, v i ≤ w i) (s : S) :
    policyStep M β π v s ≤ policyStep M β π w s :=
  score_mono M β h s (π s)

theorem policyStep_le_bellman (π : S → A) (hπ : ∀ s, π s ∈ M.menu s) (v : S → ℝ)
    (s : S) :
    policyStep M β π v s ≤ bellman M β v s :=
  score_le_bellman M β v s (hπ s)

/-- Iterating a feasible stationary policy never beats iterating the optimal update. -/
theorem iterate_policyStep_le_iterate_bellman (π : S → A) (hπ : ∀ s, π s ∈ M.menu s)
    (v : S → ℝ) (n : ℕ) (s : S) :
    (policyStep M β π)^[n] v s ≤ (bellman M β)^[n] v s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (policyStep_le_bellman M β π hπ _ s).trans (bellman_mono M β ih s)

end Shifts

/-! ### Growth at the gain rate -/

omit [Fintype S] in
/-- A monotone update that adds `c` to a shifted input moves a solution of
`T w = w + g` by `n * g` after `n` steps. Monotonicity then sandwiches the
iterates from zero. -/
private theorem iterate_bounds (T : (S → ℝ) → S → ℝ)
    (hmono : ∀ v w : S → ℝ, (∀ i, v i ≤ w i) → ∀ s, T v s ≤ T w s)
    (hshift : ∀ (c : ℝ) (v : S → ℝ) (s : S), T (fun i => c + v i) s = c + T v s)
    (w : S → ℝ) (g : ℝ) (sol : ∀ i, T w i = w i + g) {l u : ℝ}
    (hl : ∀ i, l ≤ w i) (hu : ∀ i, w i ≤ u) (n : ℕ) (s : S) :
    w s - u + n * g ≤ T^[n] 0 s ∧ T^[n] 0 s ≤ w s - l + n * g := by
  have hiter (c : ℝ) (n : ℕ) : T^[n] (fun i => c + w i) = fun i => (c + n * g) + w i := by
    induction n with
    | zero =>
      funext i
      simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext i
      rw [hshift, sol]
      push_cast
      ring
  have hmonoN (n : ℕ) :
      ∀ v v' : S → ℝ, (∀ i, v i ≤ v' i) → ∀ s, T^[n] v s ≤ T^[n] v' s := by
    induction n with
    | zero => exact fun _ _ h s => h s
    | succ n ih =>
      intro v v' h s
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hmono _ _ (ih v v' h) s
  have h₁ := hmonoN n (fun i => -u + w i) 0
    (fun i => by simp only [Pi.zero_apply]; linarith only [hu i]) s
  have h₂ := hmonoN n 0 (fun i => -l + w i)
    (fun i => by simp only [Pi.zero_apply]; linarith only [hl i]) s
  simp only [hiter] at h₁ h₂
  constructor <;> linarith only [h₁, h₂]

/-- Optimal `n`-period totals with zero terminal payoff stay within the bias range
of `n * g`. No mixing assumption is needed. -/
theorem iterate_bellman_bounds (w : S → ℝ) (g : ℝ) (sol : ∀ i, bellman M 1 w i = w i + g)
    {l u : ℝ} (hl : ∀ i, l ≤ w i) (hu : ∀ i, w i ≤ u) (n : ℕ) (s : S) :
    w s - u + n * g ≤ (bellman M 1)^[n] 0 s ∧ (bellman M 1)^[n] 0 s ≤ w s - l + n * g :=
  iterate_bounds (bellman M 1) (fun _ _ h s => bellman_mono M 1 h s)
    (fun c v s => by rw [bellman_const_add, NNReal.coe_one, one_mul]) w g sol hl hu n s

/-- A stationary policy that attains an average-reward solution accumulates `n * g`
up to the bias range. -/
theorem iterate_policyStep_bounds (π : S → A) (w : S → ℝ) (g : ℝ)
    (opt : ∀ i, policyStep M 1 π w i = w i + g)
    {l u : ℝ} (hl : ∀ i, l ≤ w i) (hu : ∀ i, w i ≤ u) (n : ℕ) (s : S) :
    w s - u + n * g ≤ (policyStep M 1 π)^[n] 0 s ∧
      (policyStep M 1 π)^[n] 0 s ≤ w s - l + n * g :=
  iterate_bounds (policyStep M 1 π) (fun _ _ h s => policyStep_mono M 1 π h s)
    (fun c v s => by rw [policyStep_const_add, NNReal.coe_one, one_mul]) w g opt hl hu n s

/-- Bounded deviations from `n * g` force the per-period average to `g`. -/
private theorem tendsto_div_of_bounds (x : ℕ → ℝ) (g a b : ℝ)
    (h : ∀ n : ℕ, a + n * g ≤ x n ∧ x n ≤ b + n * g) :
    Tendsto (fun n : ℕ => x n / n) atTop (𝓝 g) := by
  have lim (c : ℝ) : Tendsto (fun n : ℕ => g + c / n) atTop (𝓝 g) := by
    have hc := (tendsto_const_div_atTop_nhds_zero_nat c).const_add g
    rwa [add_zero] at hc
  have form (c : ℝ) (n : ℕ) (hn : (0 : ℝ) < n) : g + c / n = (c + n * g) / n := by
    rw [add_div, mul_div_cancel_left₀ g hn.ne', add_comm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim a) (lim b) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [form a n hn']
    gcongr
    exact (h n).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [form b n hn']
    gcongr
    exact (h n).2

/-- The gain is the optimal long-run average reward from every initial state. -/
theorem tendsto_iterate_bellman_div (w : S → ℝ) (g : ℝ)
    (sol : ∀ i, bellman M 1 w i = w i + g) (s : S) :
    Tendsto (fun n : ℕ => (bellman M 1)^[n] 0 s / n) atTop (𝓝 g) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ w ⟨s, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ w ⟨s, Finset.mem_univ _⟩
  exact tendsto_div_of_bounds _ g (w s - w i) (w s - w j) fun n =>
    iterate_bellman_bounds M w g sol (fun x => hj x (Finset.mem_univ _))
      (fun x => hi x (Finset.mem_univ _)) n s

/-- A stationary policy that attains an average-reward solution earns the gain as its
long-run average reward from every initial state. -/
theorem tendsto_iterate_policyStep_div (π : S → A) (w : S → ℝ) (g : ℝ)
    (opt : ∀ i, policyStep M 1 π w i = w i + g) (s : S) :
    Tendsto (fun n : ℕ => (policyStep M 1 π)^[n] 0 s / n) atTop (𝓝 g) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ w ⟨s, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ w ⟨s, Finset.mem_univ _⟩
  exact tendsto_div_of_bounds _ g (w s - w i) (w s - w j) fun n =>
    iterate_policyStep_bounds M π w g opt (fun x => hj x (Finset.mem_univ _))
      (fun x => hi x (Finset.mem_univ _)) n s

/-- **Average optimality of a greedy policy.** If `π` attains the maximum in an
average-reward solution with bias in `[l, u]`, then over every horizon, with zero
terminal payoff, any feasible stationary policy beats `π` by at most `u - l`. -/
theorem iterate_policyStep_le_of_greedy (w : S → ℝ) (g : ℝ)
    (sol : ∀ i, bellman M 1 w i = w i + g) (π : S → A)
    (opt : ∀ i, policyStep M 1 π w i = w i + g)
    {l u : ℝ} (hl : ∀ i, l ≤ w i) (hu : ∀ i, w i ≤ u)
    (σ : S → A) (hσ : ∀ s, σ s ∈ M.menu s) (n : ℕ) (s : S) :
    (policyStep M 1 σ)^[n] 0 s ≤ (policyStep M 1 π)^[n] 0 s + (u - l) := by
  have h₁ := iterate_policyStep_le_iterate_bellman M 1 σ hσ 0 n s
  have h₂ := (iterate_bellman_bounds M w g sol hl hu n s).2
  have h₃ := (iterate_policyStep_bounds M π w g opt hl hu n s).1
  linarith only [h₁, h₂, h₃]

/-! ### Uniqueness -/

/-- **The gain is unique.** Two average-reward solutions have the same gain. No mixing
assumption is used: the bias can fail to be unique, but the gain cannot. -/
theorem gain_unique [Nonempty S] {w v : S → ℝ} {g t : ℝ}
    (hw : ∀ i, bellman M 1 w i = w i + g) (hv : ∀ i, bellman M 1 v i = v i + t) :
    t = g := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have le {w v : S → ℝ} {g t : ℝ}
      (hw : ∀ i, bellman M 1 w i = w i + g) (hv : ∀ i, bellman M 1 v i = v i + t) :
      g ≤ t := by
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ w ⟨s, Finset.mem_univ _⟩
    obtain ⟨i', -, hi'⟩ := Finset.exists_min_image Finset.univ w ⟨s, Finset.mem_univ _⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ v ⟨s, Finset.mem_univ _⟩
    obtain ⟨j', -, hj'⟩ := Finset.exists_min_image Finset.univ v ⟨s, Finset.mem_univ _⟩
    refine le_of_not_gt fun hlt => ?_
    have hpos : 0 < g - t := sub_pos.mpr hlt
    obtain ⟨n, hn⟩ := exists_nat_gt ((v s - v j' - (w s - w i)) / (g - t))
    have h₁ := (iterate_bellman_bounds M w g hw (fun x => hi' x (Finset.mem_univ _))
      (fun x => hi x (Finset.mem_univ _)) n s).1
    have h₂ := (iterate_bellman_bounds M v t hv (fun x => hj' x (Finset.mem_univ _))
      (fun x => hj x (Finset.mem_univ _)) n s).2
    have h₃ := (div_lt_iff₀ hpos).1 hn
    rw [mul_sub] at h₃
    linarith only [h₁, h₂, h₃]
  exact le_antisymm (le hv hw) (le hw hv)

/-- **Uniqueness of the bias up to a constant.** Under the cross-state row bound,
two average-reward solutions share the gain and differ by a constant bias shift. -/
theorem eq_const_add_of_solutions [Nonempty S] {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (mix : RowBound M k) {w v : S → ℝ} {g t : ℝ}
    (hw : ∀ i, bellman M 1 w i = w i + g) (hv : ∀ i, bellman M 1 v i = v i + t) :
    t = g ∧ ∃ c : ℝ, ∀ i, v i = c + w i := by
  refine ⟨gain_unique M hw hv, ?_⟩
  obtain ⟨o⟩ := ‹Nonempty S›
  let e := fun p : S × S => (v p.1 - w p.1) - (v p.2 - w p.2)
  obtain ⟨⟨i, j⟩, -, hm⟩ := Finset.exists_max_image Finset.univ e
    ⟨(o, o), Finset.mem_univ _⟩
  have hD : 0 ≤ e (i, j) := by
    simpa only [e, sub_self] using hm (i, i) (Finset.mem_univ _)
  have hs := span_step M hk mix v w hD (fun r s => hm (r, s) (Finset.mem_univ _)) i j
  rw [hv, hv, hw, hw] at hs
  have hs' : e (i, j) ≤ k * e (i, j) := by
    dsimp only [e] at hs ⊢
    linarith only [hs]
  have hz : e (i, j) ≤ 0 := by
    refine le_of_not_gt fun hpos => ?_
    have hlt := mul_lt_mul_of_pos_right hk1 hpos
    linarith only [hlt, hs']
  refine ⟨v o - w o, fun x => ?_⟩
  have h₁ := (hm (x, o) (Finset.mem_univ _)).trans hz
  have h₂ := (hm (o, x) (Finset.mem_univ _)).trans hz
  dsimp only [e] at h₁ h₂
  linarith only [h₁, h₂]

/-- Fixing the bias at a reference state selects exactly one gain and bias. -/
theorem existsUnique_normalized_bias (o : S) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1)
    (mix : RowBound M k) :
    ∃! z : (S → ℝ) × ℝ, z.1 o = 0 ∧ ∀ i, bellman M 1 z.1 i = z.1 i + z.2 := by
  have : Nonempty S := ⟨o⟩
  obtain ⟨w, g, hw⟩ := bias_exists M o hk hk1 mix
  have hw' : ∀ i, bellman M 1 (fun x => -w o + w x) i = (-w o + w i) + g := by
    intro i
    rw [bellman_const_add, hw, NNReal.coe_one, one_mul]
    ring
  refine ⟨(fun x => -w o + w x, g), ⟨by simp, hw'⟩, ?_⟩
  rintro ⟨v, t⟩ ⟨hvo, hv⟩
  dsimp only at hvo hv
  obtain ⟨htg, c, hc⟩ := eq_const_add_of_solutions M hk hk1 mix hw' hv
  have hc0 : c = 0 := by
    have h := hc o
    simp only [neg_add_cancel] at h
    linarith only [h, hvo]
  refine Prod.ext (funext fun x => ?_) htg
  dsimp only
  rw [hc x, hc0, zero_add]

end MathEconLib.DynamicProgramming.StochasticBellman
