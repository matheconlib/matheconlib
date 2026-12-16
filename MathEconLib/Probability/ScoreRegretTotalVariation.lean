/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.WelfareScoring
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Score regret controls total variation: Brier dimension, log Pinsker, discounted loss

General recovery API: if a scoring rule's regret dominates a constant times
squared total variation, `c * TV(p,q)^2 ≤ regret p q`, then total variation
is recovered as `TV(p,q) ≤ sqrt(regret / c)`, bounded payoffs are recovered
with error at most that quantity, and a per-period coupling mismatch `η`
costs at most `η / ((1-γ)(1-γ+γη))` in discounted value.

The two classical instances, with opposite dimension behavior:

* **Brier (quadratic) regret** `∑ a, (p a - q a)^2` satisfies
  `(4/n) * TV^2 ≤ brierRegret` on `n` outcomes, by Cauchy–Schwarz. The
  constant `4/n` **worsens with dimension**. Binary case is sharp with
  equality: `brierRegret = 2 * TV^2` on `Fin 2`, i.e.
  `TV = sqrt(brierRegret / 2) = sqrt(Δ) / 2` for the signed-forecast
  normalization `Δ = 2 * brierRegret` (squared error of the `±1` forecast
  `2p - 1`). Normalization is disclosed because the constant depends on it.
* **Log regret** (Kullback–Leibler) satisfies Pinsker's inequality
  `2 * TV^2 ≤ logRegret`, with constant `2` **independent of dimension**.
  Proof here: binary reduction to the event `{p ≥ q}` (log-sum/Jensen),
  then the one-variable binary Pinsker inequality by derivative sign.

Discounted loss: if per-period payoff differences are bounded by the
coupling-failure probability `1 - (1-η)^(t+1)` (payoffs in `[0,1]`, fresh
mismatch chance `η` each period), total discounted loss is at most
`η / ((1-γ)(1-γ+γη))`, strictly sharper than the crude `η / (1-γ)^2`.
The coupling hypothesis is explicit: this file does not derive a coupling
from a garbling kernel, it prices a given per-period TV mismatch `η`,
however obtained — e.g. `η = sqrt(Δ)/2` from a binary Brier garbling gap.

Exact label: classical inequalities (Brier 1950; Pinsker 1964; Cauchy–Schwarz;
geometric coupling sum), assembled into a recovery API; candidate-novel as a
formalized composition, not claimed as new mathematics. Novelty audit:
score-regret/TV recovery and Pinsker are textbook; the discounted coupling
denominator is elementary series algebra. The contribution is the exact,
dimension-aware, machine-checked chain regret → TV → payoff → discounted
value in one API. Upstream held for Bo Cowgill's steer.

## References

* Glenn W. Brier, "Verification of Forecasts Expressed in Terms of
  Probability", *Monthly Weather Review* 78(1) (1950), 1–3.
* Mark S. Pinsker, *Information and Information Stability of Random
  Variables and Processes* (1964).
* Tilmann Gneiting and Adrian E. Raftery, "Strictly Proper Scoring Rules,
  Prediction, and Estimation", *JASA* 102(477) (2007), 359–378.

## Tags

score regret, total variation, Brier score, garbling, Pinsker inequality,
Kullback Leibler, log score, bounded payoff recovery, discounted value loss,
coupling, dimension dependence
-/

@[expose] public section

open Finset
open scoped Topology

namespace MathEconLib.Probability

variable {α : Type*} [Fintype α]

/-- Total variation distance between finite distributions:
half the `L¹` distance of the pmfs. -/
noncomputable def tvDist (p q : FinDist α) : ℝ :=
  (1 / 2) * ∑ a, |p.pmf a - q.pmf a|

/-- Brier (quadratic) regret of report `q` under belief `p`: squared `L²`
distance of the pmfs. Equals `expectedBrier p p - expectedBrier p q`
(`brierRegret_eq_expectedBrier_sub`). -/
noncomputable def brierRegret (p q : FinDist α) : ℝ :=
  ∑ a, (p.pmf a - q.pmf a) ^ 2

/-- Log-score regret of report `q` under belief `p`: Kullback–Leibler
divergence `∑ a, p a * log (p a / q a)`, with the convention `0 * log 0 = 0`.
Meaningful when `q` is everywhere positive, as in Pinsker's inequality here. -/
noncomputable def logRegret (p q : FinDist α) : ℝ :=
  ∑ a, p.pmf a * Real.log (p.pmf a / q.pmf a)

/-- Expected payoff of a bounded payoff function under a finite distribution. -/
noncomputable def expectedPayoff (p : FinDist α) (u : α → ℝ) : ℝ :=
  ∑ a, p.pmf a * u a

theorem tvDist_nonneg (p q : FinDist α) : 0 ≤ tvDist p q := by
  unfold tvDist
  positivity

theorem brierRegret_nonneg (p q : FinDist α) : 0 ≤ brierRegret p q :=
  Finset.sum_nonneg fun _a _ => sq_nonneg _

/-- Brier regret is exactly the expected Brier reward lost by reporting `q`
instead of the belief `p`. -/
theorem brierRegret_eq_expectedBrier_sub (p q : FinDist α) :
    brierRegret p q =
      WelfareScoring.expectedBrier p p - WelfareScoring.expectedBrier p q := by
  rw [WelfareScoring.expectedBrier_eq p p, WelfareScoring.expectedBrier_eq p q]
  simp [brierRegret]

/-! ## General recovery API: regret ≥ c·TV² -/

/-- **TV recovery from score regret.** If `c * TV(p,q)^2 ≤ regret` with
`c > 0`, then `TV(p,q) ≤ sqrt(regret / c)`. This is the abstract form of
both Brier recovery (`c = 4/n`, dimension-dependent) and log/Pinsker
recovery (`c = 2`, dimension-free). -/
theorem tvDist_le_sqrt_of_regret_bound {c regret : ℝ} {p q : FinDist α}
    (hc : 0 < c) (h : c * (tvDist p q) ^ 2 ≤ regret) :
    tvDist p q ≤ Real.sqrt (regret / c) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ hc]
  calc (tvDist p q) ^ 2 * c = c * (tvDist p q) ^ 2 := by ring
    _ ≤ regret := h

/-- **Bounded payoff recovery.** Payoffs in `[0,1]` have expectations under
`p` and `q` differing by at most total variation. Proof: center the payoff
at `1/2`; the constant part cancels since both pmfs sum to one. -/
theorem abs_expectedPayoff_sub_le_tvDist (p q : FinDist α) {u : α → ℝ}
    (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1) :
    |expectedPayoff p u - expectedPayoff q u| ≤ tvDist p q := by
  have hcenter : expectedPayoff p u - expectedPayoff q u =
      ∑ a, (p.pmf a - q.pmf a) * (u a - 1 / 2) := by
    unfold expectedPayoff
    rw [← Finset.sum_sub_distrib]
    have hsum : ∑ a, (p.pmf a - q.pmf a) = 0 := by
      rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
    calc ∑ a, (p.pmf a * u a - q.pmf a * u a)
        = ∑ a, ((p.pmf a - q.pmf a) * (u a - 1 / 2) +
            (p.pmf a - q.pmf a) * (1 / 2)) :=
          Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a, (p.pmf a - q.pmf a) * (u a - 1 / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, zero_mul,
            add_zero]
  rw [hcenter]
  calc |∑ a, (p.pmf a - q.pmf a) * (u a - 1 / 2)|
      ≤ ∑ a, |(p.pmf a - q.pmf a) * (u a - 1 / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, (1 / 2) * |p.pmf a - q.pmf a| := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul]
        have h1 : |u a - 1 / 2| ≤ 1 / 2 := by
          rw [abs_le]
          constructor <;> linarith [(hu a).1, (hu a).2]
        calc |p.pmf a - q.pmf a| * |u a - 1 / 2|
            ≤ |p.pmf a - q.pmf a| * (1 / 2) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = (1 / 2) * |p.pmf a - q.pmf a| := by ring
    _ = tvDist p q := by
        unfold tvDist
        rw [Finset.mul_sum]

/-- **Score regret → bounded payoff recovery, composed.** If
`c * TV(p,q)^2 ≤ regret`, every `[0,1]` payoff has expectation error at
most `sqrt(regret / c)`. -/
theorem abs_expectedPayoff_sub_le_sqrt_of_regret_bound {c regret : ℝ}
    {p q : FinDist α} (hc : 0 < c) (h : c * (tvDist p q) ^ 2 ≤ regret)
    {u : α → ℝ} (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1) :
    |expectedPayoff p u - expectedPayoff q u| ≤ Real.sqrt (regret / c) :=
  (abs_expectedPayoff_sub_le_tvDist p q hu).trans
    (tvDist_le_sqrt_of_regret_bound hc h)

/-! ## Brier regret: dimension worsens, binary sharp -/

/-- **Brier regret controls TV, with dimension-dependent constant.**
On `n = Fintype.card α` outcomes, `TV(p,q)^2 ≤ (n/4) * brierRegret p q`,
equivalently `(4/n) * TV^2 ≤ brierRegret`. Cauchy–Schwarz:
`(∑ |d_a|)^2 ≤ n * ∑ d_a^2`. The recovery constant `sqrt(n/4)` worsens
with dimension — contrast Pinsker's dimension-free log score. -/
theorem tvDist_sq_le_card_div_four_mul_brierRegret (p q : FinDist α) :
    (tvDist p q) ^ 2 ≤ (Fintype.card α / 4) * brierRegret p q := by
  have hCS : (∑ a, |p.pmf a - q.pmf a|) ^ 2 ≤
      (Fintype.card α : ℝ) * ∑ a, (p.pmf a - q.pmf a) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : α => (1 : ℝ)) (fun a => |p.pmf a - q.pmf a|)
    simp only [one_mul, sq_abs] at h
    calc (∑ a, |p.pmf a - q.pmf a|) ^ 2
        ≤ (∑ _a : α, (1 : ℝ) ^ 2) * ∑ a, (p.pmf a - q.pmf a) ^ 2 := h
      _ = (Fintype.card α : ℝ) * ∑ a, (p.pmf a - q.pmf a) ^ 2 := by
          simp
  unfold tvDist brierRegret
  have hcard : (0 : ℝ) ≤ Fintype.card α := by positivity
  nlinarith [hCS, sq_nonneg (∑ a, |p.pmf a - q.pmf a|)]

/-- Brier recovery in `c * TV^2 ≤ regret` form, `c = 4 / n`. -/
theorem four_div_card_mul_tvDist_sq_le_brierRegret
    (hn : 0 < Fintype.card α) (p q : FinDist α) :
    (4 / Fintype.card α) * (tvDist p q) ^ 2 ≤ brierRegret p q := by
  have h := tvDist_sq_le_card_div_four_mul_brierRegret p q
  have hn' : (0 : ℝ) < Fintype.card α := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, div_le_iff₀ hn']
  nlinarith [h, brierRegret_nonneg p q]

/-- **Binary Brier is sharp, with equality.** On `Fin 2`,
`brierRegret p q = 2 * TV(p,q)^2` for every pair of distributions: the
dimension constant `4/n = 2` is attained, not merely an upper bound. -/
theorem brierRegret_eq_two_mul_tvDist_sq_binary (p q : FinDist (Fin 2)) :
    brierRegret p q = 2 * (tvDist p q) ^ 2 := by
  have hp := p.sum_pmf_two
  have hq := q.sum_pmf_two
  unfold brierRegret tvDist
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have hd : p.pmf 1 - q.pmf 1 = -(p.pmf 0 - q.pmf 0) := by linarith
  rw [hd, abs_neg]
  have hsq : (1 / 2 * (|p.pmf 0 - q.pmf 0| + |p.pmf 0 - q.pmf 0|)) ^ 2 =
      (p.pmf 0 - q.pmf 0) ^ 2 := by
    rw [show (1 / 2 : ℝ) * (|p.pmf 0 - q.pmf 0| + |p.pmf 0 - q.pmf 0|) =
        |p.pmf 0 - q.pmf 0| by ring, sq_abs]
  rw [hsq]
  ring

/-- **Binary garbling chain, first link.** Binary TV is recovered exactly
from Brier regret: `TV = sqrt(brierRegret / 2)`, equivalently
`TV = sqrt(Δ) / 2` for the signed-forecast Brier gap `Δ = 2 * brierRegret`. -/
theorem tvDist_eq_sqrt_brierRegret_div_two_binary (p q : FinDist (Fin 2)) :
    tvDist p q = Real.sqrt (brierRegret p q / 2) ∧
    tvDist p q = Real.sqrt (2 * brierRegret p q) / 2 := by
  have h := brierRegret_eq_two_mul_tvDist_sq_binary p q
  constructor
  · rw [h]
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact (Real.sqrt_sq (tvDist_nonneg p q)).symm
  · rw [h, show 2 * (2 * (tvDist p q) ^ 2) = (2 * tvDist p q) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg (by norm_num) (tvDist_nonneg p q))]
    ring

/-! ## Log regret: Pinsker, dimension-free -/

/-- Tangent-line inequality for `φ(t) = t log t` at `s > 0`:
`φ(t) ≥ φ(s) + (log s + 1) (t - s)` for `t ≥ 0`. This is the log-sum
inequality in pointwise form. -/
private theorem mul_log_ge_tangent {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    s * Real.log s + (Real.log s + 1) * (t - s) ≤ t * Real.log t := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
    nlinarith [hs]
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos htpos hs)
    rw [Real.log_div htpos.ne' hs.ne'] at h
    have hinv : (t / s)⁻¹ = s / t := by rw [inv_div]
    rw [hinv] at h
    have h2 : t * (1 - s / t) ≤ t * (Real.log t - Real.log s) :=
      mul_le_mul_of_nonneg_left h htpos.le
    rw [mul_sub, mul_div_cancel₀ s htpos.ne'] at h2
    nlinarith [h2]

/-- Log-sum inequality on a finset: `∑ i in A, p i * log (p i / q i) ≥
a * log (a / b)` where `a = ∑ i in A, p i`, `b = ∑ i in A, q i`, for
`q` everywhere positive and `b > 0`. -/
private theorem log_sum_ge {A : Finset α} {p q : FinDist α}
    (hq : ∀ a, 0 < q.pmf a) (hb : 0 < ∑ a ∈ A, q.pmf a) :
    (∑ a ∈ A, p.pmf a) * Real.log ((∑ a ∈ A, p.pmf a) / (∑ a ∈ A, q.pmf a)) ≤
      ∑ a ∈ A, p.pmf a * Real.log (p.pmf a / q.pmf a) := by
  set a := ∑ x ∈ A, p.pmf x with ha
  set b := ∑ x ∈ A, q.pmf x with hbdef
  by_cases ha0 : a = 0
  · rw [ha0]
    simp only [zero_mul, zero_div, Real.log_zero]
    refine Finset.sum_nonneg fun x hx => ?_
    have hpx : p.pmf x = 0 := by
      have hsum := (Finset.sum_eq_zero_iff_of_nonneg
        (fun y _ => p.nonneg y)).mp ha0
      exact hsum x hx
    rw [hpx]
    simp
  · have ha_pos : 0 < a :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ => p.nonneg x) (Ne.symm ha0)
    -- Tangent line at `s = a / b`, weighted by `q x`, summed over `A`.
    have hterm : ∀ x ∈ A, q.pmf x * ((a / b) * Real.log (a / b) +
        (Real.log (a / b) + 1) * (p.pmf x / q.pmf x - a / b)) ≤
        p.pmf x * Real.log (p.pmf x / q.pmf x) := by
      intro x _
      have hqx := hq x
      have ht := mul_log_ge_tangent (div_pos ha_pos hb)
        (div_nonneg (p.nonneg x) hqx.le)
      have hmul := mul_le_mul_of_nonneg_left ht hqx.le
      have heq : q.pmf x * ((p.pmf x / q.pmf x) *
          Real.log (p.pmf x / q.pmf x)) =
          p.pmf x * Real.log (p.pmf x / q.pmf x) := by
        field_simp
      rwa [heq] at hmul
    have hsum := Finset.sum_le_sum hterm
    have hLHS : ∑ x ∈ A, q.pmf x * ((a / b) * Real.log (a / b) +
        (Real.log (a / b) + 1) * (p.pmf x / q.pmf x - a / b)) =
        a * Real.log (a / b) := by
      have hb0 : b ≠ 0 := ne_of_gt hb
      rw [Finset.sum_congr rfl (g := fun x =>
        q.pmf x * ((a / b) * Real.log (a / b)) +
          (Real.log (a / b) + 1) * (p.pmf x - q.pmf x * (a / b)))
        (fun x _ => by
          have hqx : q.pmf x ≠ 0 := ne_of_gt (hq x)
          field_simp)]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hbdef]
      have h1 : ∑ x ∈ A, (Real.log (a / b) + 1) *
          (p.pmf x - q.pmf x * (a / b)) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← ha,
          ← Finset.sum_mul, ← hbdef,
          show a - b * (a / b) = 0 by field_simp; ring]
        simp
      rw [h1, add_zero]
      calc b * (a / b * Real.log (a / b)) =
            (b * (a / b)) * Real.log (a / b) := by ring
        _ = a * Real.log (a / b) := by rw [mul_div_cancel₀ a hb0]
    rwa [hLHS] at hsum

/-- Derivative of the binary Pinsker gap function
`F(t) = t log(t/b) + (1-t) log((1-t)/(1-b)) - 2(t-b)^2` on `(0,1)`. -/
private theorem hasDerivAt_binaryPinskerGap {b t : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => t * Real.log (t / b) +
        (1 - t) * Real.log ((1 - t) / (1 - b)) - 2 * (t - b) ^ 2)
      (Real.log t - Real.log (1 - t) - 4 * t -
        (Real.log b - Real.log (1 - b) - 4 * b)) t := by
  have ht0 : t ≠ 0 := ne_of_gt ht.1
  have h1t : (1 - t) ≠ 0 := ne_of_gt (by linarith [ht.2] : (0 : ℝ) < 1 - t)
  have hb0 : b ≠ 0 := ne_of_gt hb.1
  have h1b : (1 - b) ≠ 0 := ne_of_gt (by linarith [hb.2] : (0 : ℝ) < 1 - b)
  have heq : (fun t => t * Real.log (t / b) +
        (1 - t) * Real.log ((1 - t) / (1 - b)) - 2 * (t - b) ^ 2) =
      (fun t => t * Real.log t - t * Real.log b +
        (1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - b) -
        2 * (t - b) ^ 2) := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hx1 : x = 1
      · simp [hx1]
      · rw [Real.log_div hx hb0, Real.log_div (by
          intro h; apply hx1; linarith [sub_eq_zero.mp h]) h1b]
        ring
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log t + 1) t := by
    have h := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
    simpa [Pi.mul_def, ht0] using h
  have h2 : HasDerivAt (fun t : ℝ => t * Real.log b) (Real.log b) t := by
    simpa using (hasDerivAt_id t).mul_const (Real.log b)
  have h3 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      (-(Real.log (1 - t) + 1)) t := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1:ℝ)
    have h := hsub.mul ((Real.hasDerivAt_log h1t).comp t hsub)
    rw [Pi.mul_def] at h
    refine h.congr_deriv ?_
    simp [h1t]
    ring
  have h4 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - b))
      (-(Real.log (1 - b))) t := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1:ℝ)
    simpa using hsub.mul_const (Real.log (1 - b))
  have h5 : HasDerivAt (fun t : ℝ => 2 * (t - b) ^ 2) (4 * (t - b)) t := by
    have h := ((hasDerivAt_id t).sub_const b).pow 2
    have h' := h.const_mul (2:ℝ)
    refine h'.congr_deriv ?_
    simp
    ring
  have hsum := (((h1.sub h2).add h3).sub h4).sub h5
  convert hsum using 1
  ring

/-- The log-odds function `h(t) = log t - log(1-t) - 4t` is monotone on
`(0,1)`: its derivative `(1-2t)^2 / (t(1-t))` is nonnegative. This is the
analytic heart of binary Pinsker. -/
private theorem monotoneOn_logOdds_sub_four :
    MonotoneOn (fun t : ℝ => Real.log t - Real.log (1 - t) - 4 * t)
      (Set.Ioo 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
  · apply ContinuousOn.sub
    · apply ContinuousOn.sub
      · exact Real.continuousOn_log.mono fun x hx =>
          ne_of_gt hx.1
      · exact (Real.continuousOn_log.comp
          (continuousOn_const.sub continuousOn_id) fun x hx =>
          ne_of_gt (by linarith [hx.2] : (0 : ℝ) < 1 - x))
    · exact continuousOn_const.mul continuousOn_id
  · intro x hx
    rw [interior_Ioo] at hx
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.sub
    · apply DifferentiableAt.sub
      · exact Real.differentiableAt_log (ne_of_gt hx.1)
      · exact (Real.differentiableAt_log
          (ne_of_gt (by linarith [hx.2] : (0 : ℝ) < 1 - x))).comp x
          ((differentiableAt_const 1).sub differentiableAt_id)
    · fun_prop
  · intro x hx
    rw [interior_Ioo] at hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have h1x : (1 - x) ≠ 0 :=
      ne_of_gt (by linarith [hx.2] : (0 : ℝ) < 1 - x)
    have hderiv : deriv (fun t : ℝ => Real.log t - Real.log (1 - t) - 4 * t) x =
        1 / x + 1 / (1 - x) - 4 := by
      have h1 : HasDerivAt (fun t : ℝ => Real.log t) x⁻¹ x :=
        Real.hasDerivAt_log hx0
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1:ℝ)
      have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t))
          (-(1 - x)⁻¹) x := by
        have h := (Real.hasDerivAt_log h1x).comp x hsub
        have hfun : (fun t : ℝ => Real.log (1 - t)) =
            Real.log ∘ (fun t : ℝ => 1 - t) := rfl
        rw [hfun]
        refine h.congr_deriv ?_
        ring
      have h3 : HasDerivAt (fun t : ℝ => 4 * t) 4 x := by
        simpa using (hasDerivAt_id x).const_mul (4:ℝ)
      have hsum := (h1.sub h2).sub h3
      have hfun : (fun t : ℝ => Real.log t - Real.log (1 - t) - 4 * t) =
          (fun t => Real.log t) - (fun t => Real.log (1 - t)) -
            (fun t => 4 * t) := by
        funext t
        simp [Pi.sub_def]
      rw [hfun, hsum.deriv]
      field_simp
      ring
    rw [hderiv]
    have hpos : (0 : ℝ) < x * (1 - x) :=
      mul_pos hx.1 (by linarith [hx.2])
    rw [show (1:ℝ) / x + 1 / (1 - x) - 4 =
        (1 - 2 * x) ^ 2 / (x * (1 - x)) by field_simp; ring]
    positivity

/-- **Binary Pinsker inequality.** For `a ∈ [0,1]`, `b ∈ (0,1)`:
`2 (a-b)^2 ≤ a log(a/b) + (1-a) log((1-a)/(1-b))`. Interior by derivative
sign of the gap function; endpoints by the Padé bound
`Real.le_log_one_add_of_nonneg`. -/
theorem two_mul_sq_sub_le_binary_logRegret {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    2 * (a - b) ^ 2 ≤
      a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  set F : ℝ → ℝ := fun t => t * Real.log (t / b) +
    (1 - t) * Real.log ((1 - t) / (1 - b)) - 2 * (t - b) ^ 2 with hF
  have hFb : F b = 0 := by
    simp [hF, div_self (ne_of_gt hb.1),
      div_self (ne_of_gt (by linarith [hb.2] : (0 : ℝ) < 1 - b))]
  suffices h : 0 ≤ F a by
    unfold F at h
    linarith
  have hb0 : b ≠ 0 := ne_of_gt hb.1
  have h1b : (1 - b) ≠ 0 := ne_of_gt (by linarith [hb.2] : (0 : ℝ) < 1 - b)
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · -- a = 0: Padé bound `-log(1-b) ≥ 2b/(2-b) ≥ 2b^2`.
    have hpadé := Real.le_log_one_add_of_nonneg
      (show (0 : ℝ) ≤ b / (1 - b) from div_nonneg hb.1.le (by linarith [hb.2]))
    have hlog : Real.log (1 / (1 - b)) = Real.log (1 + b / (1 - b)) := by
      congr 1
      field_simp
      ring
    have hF0 : F 0 = Real.log (1 / (1 - b)) - 2 * b ^ 2 := by
      simp [hF]
    rw [hF0]
    have h1 : 2 * b / (2 - b) ≤ Real.log (1 / (1 - b)) := by
      rw [hlog]
      refine hpadé.trans_eq' ?_
      field_simp
      ring
    have h2 : 2 * b ^ 2 ≤ 2 * b / (2 - b) := by
      rw [le_div_iff₀ (by linarith [hb.2] : (0 : ℝ) < 2 - b)]
      nlinarith [hb.1, hb.2, sq_nonneg (b - 1)]
    linarith [h1, h2]
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · -- a = 1: Padé bound `log(1/b) ≥ 2(1-b)/(1+b) ≥ 2(1-b)^2`.
    have hpadé := Real.le_log_one_add_of_nonneg
      (show (0 : ℝ) ≤ (1 - b) / b from div_nonneg (by linarith [hb.2]) hb.1.le)
    have hlog : Real.log (1 / b) = Real.log (1 + (1 - b) / b) := by
      congr 1
      field_simp
      ring
    have hF1 : F 1 = Real.log (1 / b) - 2 * (1 - b) ^ 2 := by
      simp [hF]
    rw [hF1]
    have h1 : 2 * (1 - b) / (1 + b) ≤ Real.log (1 / b) := by
      rw [hlog]
      refine hpadé.trans_eq' ?_
      field_simp
      ring
    have h2 : 2 * (1 - b) ^ 2 ≤ 2 * (1 - b) / (1 + b) := by
      rw [le_div_iff₀ (by linarith [hb.1] : (0 : ℝ) < 1 + b)]
      nlinarith [hb.1, hb.2, sq_nonneg b]
    linarith [h1, h2]
  · -- Interior: gap function minimized at `t = b` by derivative sign.
    have haIoo : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0, ha1⟩
    have hcont : ∀ s t : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 →
        ContinuousOn F (Set.Icc s t) := by
      intro s t hs ht
      apply ContinuousOn.sub
      · apply ContinuousOn.add
        · apply ContinuousOn.mul continuousOn_id
          exact Real.continuousOn_log.comp
            (continuousOn_id.div_const b) fun x hx =>
            div_ne_zero (ne_of_gt (lt_of_lt_of_le hs.1 hx.1))
              (ne_of_gt hb.1)
        · apply ContinuousOn.mul (continuousOn_const.sub continuousOn_id)
          exact Real.continuousOn_log.comp
            ((continuousOn_const.sub continuousOn_id).div_const (1 - b))
            fun x hx => div_ne_zero
              (ne_of_gt (by
                have hx2 : x ≤ t := hx.2
                linarith [ht.2] : (0 : ℝ) < 1 - x))
              (ne_of_gt (by linarith [hb.2] : (0 : ℝ) < 1 - b))
      · exact ((continuousOn_id.sub continuousOn_const).pow 2).const_mul 2
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        deriv F t = (Real.log t - Real.log (1 - t) - 4 * t) -
          (Real.log b - Real.log (1 - b) - 4 * b) :=
      fun t ht => (hasDerivAt_binaryPinskerGap hb ht).deriv
    rcases le_total b a with hba | hab
    · have hmono : MonotoneOn F (Set.Icc b a) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc b a)
          (hcont b a hb haIoo) ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          exact (hasDerivAt_binaryPinskerGap hb
            ⟨lt_of_lt_of_le hb.1 hx.1.le,
              lt_of_le_of_lt hx.2.le ha1⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_lt_of_le hb.1 hx.1.le, lt_of_le_of_lt hx.2.le ha1⟩
          rw [hderiv x hxIoo]
          have hle := monotoneOn_logOdds_sub_four hb hxIoo hx.1.le
          linarith
      have := hmono (Set.left_mem_Icc.mpr hba) (Set.right_mem_Icc.mpr hba) hba
      rw [hFb] at this
      exact this
    · have hanti : AntitoneOn F (Set.Icc a b) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
          (hcont a b haIoo hb) ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          exact (hasDerivAt_binaryPinskerGap hb
            ⟨lt_of_lt_of_le ha0 hx.1.le,
              lt_of_le_of_lt hx.2.le hb.2⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_lt_of_le ha0 hx.1.le, lt_of_le_of_lt hx.2.le hb.2⟩
          rw [hderiv x hxIoo]
          have hle := monotoneOn_logOdds_sub_four hxIoo hb hx.2.le
          linarith
      have := hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
      rw [hFb] at this
      exact this

/-- **Pinsker's inequality, finite form.** For everywhere-positive `q`,
`2 * TV(p,q)^2 ≤ logRegret p q`, with constant `2` independent of the
number of outcomes — contrast Brier's `4/n`. Binary reduction to the event
`{a | q a ≤ p a}` via log-sum, then binary Pinsker. -/
theorem two_mul_tvDist_sq_le_logRegret (p q : FinDist α)
    (hq : ∀ a, 0 < q.pmf a) :
    2 * (tvDist p q) ^ 2 ≤ logRegret p q := by
  classical
  by_cases hpq : p = q
  · subst hpq
    unfold tvDist logRegret
    simp
  · set A : Finset α := Finset.univ.filter (fun a => q.pmf a ≤ p.pmf a) with hA
    have hAne : A.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hlt : ∀ a, p.pmf a < q.pmf a := by
        intro a
        by_contra hle
        push Not at hle
        have : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hle⟩
        rw [h] at this
        exact Finset.notMem_empty a this
      have hsum : ∑ a, p.pmf a < ∑ a, q.pmf a := by
        apply Finset.sum_lt_sum
        · intro a _; exact (hlt a).le
        · obtain ⟨a⟩ : Nonempty α := by
            by_contra hα
            rw [not_nonempty_iff] at hα
            have : p = q := by
              apply FinDist.ext
              intro a
              exact (hα.false a).elim
            exact hpq this
          exact ⟨a, Finset.mem_univ a, hlt a⟩
      rw [p.sum_one, q.sum_one] at hsum
      exact lt_irrefl 1 hsum
    have hAne_univ : A ≠ Finset.univ := by
      intro h
      apply hpq
      apply FinDist.ext
      intro a
      have hge : q.pmf a ≤ p.pmf a := by
        have : a ∈ A := h.symm ▸ Finset.mem_univ a
        exact (Finset.mem_filter.mp this).2
      by_contra hne
      have hlt : q.pmf a < p.pmf a := lt_of_le_of_ne hge (Ne.symm hne)
      have hsum : ∑ x, q.pmf x < ∑ x, p.pmf x := by
        apply Finset.sum_lt_sum
        · intro x _
          have hx : x ∈ A := h.symm ▸ Finset.mem_univ x
          exact (Finset.mem_filter.mp hx).2
        · exact ⟨a, Finset.mem_univ a, hlt⟩
      rw [p.sum_one, q.sum_one] at hsum
      exact lt_irrefl 1 hsum
    set a := ∑ x ∈ A, p.pmf x with ha
    set b := ∑ x ∈ A, q.pmf x with hbdef
    have hb_pos : 0 < b :=
      Finset.sum_pos (fun x _ => hq x) hAne
    have hb_lt : b < 1 := by
      have hcompl : ∑ x ∈ Aᶜ, q.pmf x = 1 - b := by
        have h := Finset.sum_add_sum_compl A (fun x => q.pmf x)
        rw [q.sum_one] at h
        linarith
      have hpos : 0 < ∑ x ∈ Aᶜ, q.pmf x := by
        apply Finset.sum_pos (fun x _ => hq x)
        by_contra hcon
        rw [Finset.not_nonempty_iff_eq_empty] at hcon
        apply hAne_univ
        ext x
        by_cases hx : x ∈ A
        · simp [hx]
        · have hx' : x ∈ Aᶜ := Finset.mem_compl.mpr hx
          rw [hcon] at hx'
          exact absurd hx' (Finset.notMem_empty x)
      linarith
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact Finset.sum_nonneg fun x _ => p.nonneg x
      · have hcompl : ∑ x ∈ Aᶜ, p.pmf x = 1 - a := by
          have h := Finset.sum_add_sum_compl A (fun x => p.pmf x)
          rw [p.sum_one] at h
          linarith
        have hnonneg : 0 ≤ ∑ x ∈ Aᶜ, p.pmf x :=
          Finset.sum_nonneg fun x _ => p.nonneg x
        linarith
    -- TV is the mass gap on `A`.
    have htv : tvDist p q = a - b := by
      have hsum_d : ∑ x, (p.pmf x - q.pmf x) = 0 := by
        rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
      have hsplit : ∑ x, |p.pmf x - q.pmf x| =
          (∑ x ∈ A, (p.pmf x - q.pmf x)) -
            ∑ x ∈ Aᶜ, (p.pmf x - q.pmf x) := by
        rw [← Finset.sum_add_sum_compl A (fun x => |p.pmf x - q.pmf x|)]
        congr 1
        · exact Finset.sum_congr rfl fun x hx =>
            abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
        · rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun x hx =>
            abs_of_neg (sub_neg.mpr (by
              have hxA : x ∉ A := Finset.mem_compl.mp hx
              simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and,
                not_le] at hxA
              exact hxA))
      have hA_sum : ∑ x ∈ A, (p.pmf x - q.pmf x) = a - b := by
        rw [Finset.sum_sub_distrib]
      have hcompl_sum : ∑ x ∈ Aᶜ, (p.pmf x - q.pmf x) = -(a - b) := by
        have h := Finset.sum_add_sum_compl A (fun x => p.pmf x - q.pmf x)
        rw [hsum_d, hA_sum] at h
        linarith
      unfold tvDist
      rw [hsplit, hA_sum, hcompl_sum]
      ring
    -- Log regret dominates binary log regret on `A` and on `Aᶜ`.
    have hlogA := log_sum_ge (A := A) (p := p) (q := q) hq hb_pos
    have hbcompl_pos : 0 < ∑ x ∈ Aᶜ, q.pmf x := by
      apply Finset.sum_pos (fun x _ => hq x)
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      apply hAne_univ
      ext x
      by_cases hx : x ∈ A
      · simp [hx]
      · have hx' : x ∈ Aᶜ := Finset.mem_compl.mpr hx
        rw [hcon] at hx'
        exact absurd hx' (Finset.notMem_empty x)
    have hlogAc := log_sum_ge (A := Aᶜ) (p := p) (q := q) hq hbcompl_pos
    have ha_compl : ∑ x ∈ Aᶜ, p.pmf x = 1 - a := by
      have h := Finset.sum_add_sum_compl A (fun x => p.pmf x)
      rw [p.sum_one] at h
      linarith
    have hb_compl : ∑ x ∈ Aᶜ, q.pmf x = 1 - b := by
      have h := Finset.sum_add_sum_compl A (fun x => q.pmf x)
      rw [q.sum_one] at h
      linarith
    rw [ha_compl, hb_compl] at hlogAc
    have hlog_split : logRegret p q =
        (∑ x ∈ A, p.pmf x * Real.log (p.pmf x / q.pmf x)) +
          ∑ x ∈ Aᶜ, p.pmf x * Real.log (p.pmf x / q.pmf x) := by
      unfold logRegret
      exact (Finset.sum_add_sum_compl A _).symm
    have hbinary := two_mul_sq_sub_le_binary_logRegret ha_mem
      ⟨hb_pos, hb_lt⟩
    rw [htv]
    nlinarith [hlogA, hlogAc, hbinary, hlog_split]

/-- **Log-score recovery, dimension-free.** `TV(p,q) ≤ sqrt(logRegret / 2)`
for everywhere-positive `q`, on any finite outcome space. -/
theorem tvDist_le_sqrt_logRegret_div_two (p q : FinDist α)
    (hq : ∀ a, 0 < q.pmf a) :
    tvDist p q ≤ Real.sqrt (logRegret p q / 2) :=
  tvDist_le_sqrt_of_regret_bound (by norm_num)
    (two_mul_tvDist_sq_le_logRegret p q hq)

/-! ## Discounted value loss from per-period TV mismatch -/

/-- Discounted coupling loss bound: per-period mismatch probability `η`,
discount `γ`. Equals `∑' t, γ^t * (1 - (1-η)^(t+1))`. -/
noncomputable def discountedValueLossBound (η γ : ℝ) : ℝ :=
  η / ((1 - γ) * (1 - γ + γ * η))

/-- The coupling series identity:
`∑' t, γ^t (1 - (1-η)^(t+1)) = η / ((1-γ)(1-γ+γη))` for `γ ∈ [0,1)`,
`η ∈ [0,1]`. Sharper than `η / (1-γ)^2` since `1-γ+γη ≥ 1-γ`. -/
theorem tsum_discounted_coupling_loss {η γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    ∑' t : ℕ, γ ^ t * (1 - (1 - η) ^ (t + 1)) =
      discountedValueLossBound η γ := by
  have hγabs : |γ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hγ.1, hγ.2]
  have hr : |(γ * (1 - η))| < 1 := by
    rw [abs_mul]
    have h1 : |γ| < 1 := hγabs
    have h2 : |1 - η| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hη.1, hη.2]
    calc |γ| * |1 - η| ≤ |γ| * 1 :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg γ)
      _ = |γ| := mul_one _
      _ < 1 := h1
  have hsumm1 : Summable fun t : ℕ => γ ^ t :=
    summable_geometric_of_lt_one hγ.1 hγ.2
  have hsumm2 : Summable fun t : ℕ => γ ^ t * (1 - η) ^ (t + 1) := by
    have h : Summable fun t : ℕ => (γ * (1 - η)) ^ t :=
      summable_geometric_of_lt_one (mul_nonneg hγ.1 (by linarith [hη.2]))
        (abs_lt.mp hr).2
    have heq : (fun t : ℕ => γ ^ t * (1 - η) ^ (t + 1)) =
        fun t => (1 - η) * (γ * (1 - η)) ^ t := by
      funext t
      rw [pow_succ, mul_pow]
      ring
    rw [heq]
    exact h.mul_left _
  have htsum1 : ∑' t : ℕ, γ ^ t = (1 - γ)⁻¹ :=
    tsum_geometric_of_lt_one hγ.1 hγ.2
  have htsum2 : ∑' t : ℕ, γ ^ t * (1 - η) ^ (t + 1) =
      (1 - η) / (1 - γ * (1 - η)) := by
    have heq : (fun t : ℕ => γ ^ t * (1 - η) ^ (t + 1)) =
        fun t => (1 - η) * (γ * (1 - η)) ^ t := by
      funext t
      rw [pow_succ, mul_pow]
      ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one
      (mul_nonneg hγ.1 (by linarith [hη.2])) (abs_lt.mp hr).2]
    rw [div_eq_mul_inv]
  have heq : (fun t : ℕ => γ ^ t * (1 - (1 - η) ^ (t + 1))) =
      fun t => γ ^ t - γ ^ t * (1 - η) ^ (t + 1) := by
    funext t
    ring
  rw [heq, (hsumm1.hasSum.sub hsumm2.hasSum).tsum_eq, htsum1, htsum2]
  unfold discountedValueLossBound
  have h1γ : (1 - γ) ≠ 0 := by linarith [hγ.2]
  have h2 : (1 - γ * (1 - η)) ≠ 0 := by
    have hlt : γ * (1 - η) < 1 := (abs_lt.mp hr).2
    linarith
  have h3 : (1 - γ + γ * η) ≠ 0 := by
    have : 1 - γ + γ * η = 1 - γ * (1 - η) := by ring
    rw [this]
    exact h2
  field_simp
  ring

/-- **Discounted value loss from coupling mismatch.** If payoffs lie in
`[0,1]` and per-period payoff differences are bounded by the
coupling-failure probability `1 - (1-η)^(t+1)` (fresh TV mismatch `η`
each period), then discounted values differ by at most
`η / ((1-γ)(1-γ+γη))`. -/
theorem abs_discountedValue_sub_le {η γ : ℝ} {u v : ℕ → ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ t, u t ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ t, v t ∈ Set.Icc (0 : ℝ) 1)
    (hper : ∀ t, |u t - v t| ≤ 1 - (1 - η) ^ (t + 1)) :
    |∑' t : ℕ, γ ^ t * u t - ∑' t : ℕ, γ ^ t * v t| ≤
      discountedValueLossBound η γ := by
  have hsumm_geo : Summable fun t : ℕ => γ ^ t :=
    summable_geometric_of_lt_one hγ.1 hγ.2
  have hsumm_u : Summable fun t : ℕ => γ ^ t * u t := by
    refine Summable.of_nonneg_of_le
      (fun t => mul_nonneg (pow_nonneg hγ.1 t) (hu t).1) (fun t => ?_)
      hsumm_geo
    calc γ ^ t * u t ≤ γ ^ t * 1 :=
          mul_le_mul_of_nonneg_left (hu t).2 (pow_nonneg hγ.1 t)
      _ = γ ^ t := mul_one _
  have hsumm_v : Summable fun t : ℕ => γ ^ t * v t := by
    refine Summable.of_nonneg_of_le
      (fun t => mul_nonneg (pow_nonneg hγ.1 t) (hv t).1) (fun t => ?_)
      hsumm_geo
    calc γ ^ t * v t ≤ γ ^ t * 1 :=
          mul_le_mul_of_nonneg_left (hv t).2 (pow_nonneg hγ.1 t)
      _ = γ ^ t := mul_one _
  have hsumm_bound : Summable fun t : ℕ =>
      γ ^ t * (1 - (1 - η) ^ (t + 1)) := by
    refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_) hsumm_geo
    · apply mul_nonneg (pow_nonneg hγ.1 t)
      have hle : (1 - η) ^ (t + 1) ≤ 1 :=
        pow_le_one₀ (by linarith [hη.2]) (by linarith [hη.1])
      linarith
    · calc γ ^ t * (1 - (1 - η) ^ (t + 1)) ≤ γ ^ t * 1 := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hγ.1 t)
            have hnn : (0 : ℝ) ≤ (1 - η) ^ (t + 1) := pow_nonneg (by linarith [hη.2]) _
            linarith
        _ = γ ^ t := mul_one _
  have hdiff : (∑' t : ℕ, γ ^ t * u t) - ∑' t : ℕ, γ ^ t * v t =
      ∑' t : ℕ, γ ^ t * (u t - v t) := by
    rw [← (hsumm_u.hasSum.sub hsumm_v.hasSum).tsum_eq]
    exact tsum_congr fun t => by ring
  rw [hdiff, ← tsum_discounted_coupling_loss hγ hη]
  calc |∑' t : ℕ, γ ^ t * (u t - v t)|
      ≤ ∑' t : ℕ, |γ ^ t * (u t - v t)| := by
        have h := norm_tsum_le_tsum_norm (f := fun t : ℕ => γ ^ t * (u t - v t)) (by
          refine Summable.of_nonneg_of_le (fun t => norm_nonneg _)
            (fun t => ?_) hsumm_bound
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ.1 t)]
          exact mul_le_mul_of_nonneg_left (hper t) (pow_nonneg hγ.1 t))
        simpa [Real.norm_eq_abs] using h
    _ ≤ ∑' t : ℕ, γ ^ t * (1 - (1 - η) ^ (t + 1)) := by
        have hsumm_abs : Summable fun t : ℕ => |γ ^ t * (u t - v t)| := by
          refine Summable.of_nonneg_of_le (fun t => abs_nonneg _)
            (fun t => ?_) hsumm_bound
          rw [abs_mul, abs_of_nonneg (pow_nonneg hγ.1 t)]
          exact mul_le_mul_of_nonneg_left (hper t) (pow_nonneg hγ.1 t)
        refine hsumm_abs.tsum_le_tsum (fun t => ?_) hsumm_bound
        rw [abs_mul, abs_of_nonneg (pow_nonneg hγ.1 t)]
        exact mul_le_mul_of_nonneg_left (hper t) (pow_nonneg hγ.1 t)

/-- **Garbling chain, composed.** Binary Brier gap `Δ = 2 * brierRegret`
gives per-period TV mismatch `η = sqrt(Δ)/2` exactly
(`tvDist_eq_sqrt_brierRegret_div_two_binary`); feeding that `η` into the
coupling bound prices the discounted value loss. Here the chain is stated
for a general mismatch bound `η` obtained from any score regret:
the loss bound is monotone in `η`, so a regret-derived upper bound on TV
may be substituted. -/
theorem discountedValueLossBound_mono {η η' γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hη' : η' ∈ Set.Icc (0 : ℝ) 1) (h : η ≤ η') :
    discountedValueLossBound η γ ≤ discountedValueLossBound η' γ := by
  unfold discountedValueLossBound
  have h1 : (0 : ℝ) < 1 - γ := by linarith [hγ.2]
  have h2 : (0 : ℝ) < 1 - γ + γ * η := by
    have : (0 : ℝ) ≤ γ * η := mul_nonneg hγ.1 hη.1
    linarith
  have h3 : (0 : ℝ) < 1 - γ + γ * η' := by
    have : (0 : ℝ) ≤ γ * η' := mul_nonneg hγ.1 hη'.1
    linarith
  rw [div_le_div_iff₀ (mul_pos h1 h2) (mul_pos h1 h3)]
  nlinarith [h, hγ.1, hγ.2, hη.1, hη'.1,
    mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (1 - γ))]

end MathEconLib.Probability
