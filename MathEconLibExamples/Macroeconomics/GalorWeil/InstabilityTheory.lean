/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.LocalTheory
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local instability of the resource map

Finite escape from a repelling neighborhood. The conclusions impose no
condition on the trajectory after its first exit.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

namespace MathEconLibExamples.Macroeconomics.GalorWeil
open Set Function

/-- Uniform local expansion forces every noncentral orbit to leave the neighborhood. -/
theorem expansion_forces_exit {f : ℝ → ℝ} {x ε r y : ℝ}
    (hr : 1 < r)
    (hexp : ∀ z, 0 < |z - x| → |z - x| < ε → r * |z - x| < |f z - x|)
    (hy : 0 < |y - x|) : ∃ n : ℕ, ε ≤ |f^[n] y - x| := by
  by_contra hn
  have hstay : ∀ n : ℕ, |f^[n] y - x| < ε :=
    fun n => lt_of_not_ge (fun h => hn ⟨n, h⟩)
  have hr0 : 0 < r := lt_trans (by norm_num) hr
  have hbound : ∀ n : ℕ, r ^ n * |y - x| ≤ |f^[n] y - x| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hp : 0 < |f^[n] y - x| := lt_of_lt_of_le (mul_pos (pow_pos hr0 _) hy) ih
      rw [Function.iterate_succ_apply']
      calc
        r ^ (n + 1) * |y - x| = r * (r ^ n * |y - x|) := by rw [pow_succ]; ring
        _ ≤ r * |f^[n] y - x| := mul_le_mul_of_nonneg_left ih hr0.le
        _ ≤ |f (f^[n] y) - x| := (hexp _ hp (hstay n)).le
  obtain ⟨n, hpow⟩ := pow_unbounded_of_one_lt (ε / |y - x|) hr
  have hbig : ε < r ^ n * |y - x| := (div_lt_iff₀ hy).mp hpow
  exact (not_lt_of_ge (hbound n)) (lt_trans (hstay n) hbig)

/-- Instability with perturbations restricted to any prescribed open set containing x. -/
theorem expansion_instability_in_open {f : ℝ → ℝ} {x ε r : ℝ}
    (hε : 0 < ε) (hr : 1 < r)
    (hexp : ∀ z, 0 < |z - x| → |z - x| < ε → r * |z - x| < |f z - x|)
    {U : Set ℝ} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ η > 0, ∀ δ > 0, ∃ y ∈ U,
      0 < |y - x| ∧ |y - x| < δ ∧ ∃ n : ℕ, η ≤ |f^[n] y - x| := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  refine ⟨ε, hε, ?_⟩
  intro δ hδ
  let t : ℝ := min δ ρ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : t < δ := by have := min_le_left δ ρ; dsimp [t]; linarith
  have htρ : t < ρ := by have := min_le_right δ ρ; dsimp [t]; linarith
  have hdist : |(x + t) - x| = t := by rw [add_sub_cancel_left, abs_of_pos ht]
  refine ⟨x + t, hball ?_, ?_, ?_, ?_⟩
  · simpa only [Metric.mem_ball, Real.dist_eq, hdist] using htρ
  · simpa only [hdist] using ht
  · simpa only [hdist] using htδ
  · exact expansion_forces_exit hr hexp (by simpa only [hdist] using ht)

/-- The usual epsilon-delta formulation of Lyapunov instability. -/
theorem expansion_instability {f : ℝ → ℝ} {x ε r : ℝ}
    (hε : 0 < ε) (hr : 1 < r)
    (hexp : ∀ z, 0 < |z - x| → |z - x| < ε → r * |z - x| < |f z - x|) :
    ∃ η > 0, ∀ δ > 0, ∃ y,
      0 < |y - x| ∧ |y - x| < δ ∧ ∃ n : ℕ, η ≤ |f^[n] y - x| := by
  obtain ⟨η, hη, h⟩ := expansion_instability_in_open hε hr hexp isOpen_univ (mem_univ x)
  refine ⟨η, hη, ?_⟩
  intro δ hδ
  obtain ⟨y, _, hy⟩ := h δ hδ
  exact ⟨y, hy⟩

/-- The low-subsistence stationary resource point is Lyapunov unstable below the critical cost. -/
theorem resource_lyapunov_unstable {K p c γ d x : ℝ}
    (hK : 0 < K) (hx : 0 < x) (hp : 0 < p)
    (hd : 0 < d) (hγ : γ < 1) (hl : d < γ) (he : 1 - c / (K * x ^ p) = d)
    (hcrit : d < p / (2 + p)) :
    ∃ ε > 0, ∀ δ > 0, ∃ y,
      0 < |y - x| ∧ |y - x| < δ ∧ ∃ n : ℕ, ε ≤ |(resource K p c γ d)^[n] y - x| := by
  obtain ⟨ε, r, hε, hr, hexp⟩ := local_repulsion hK hx hp hd hγ hl he hcrit
  exact expansion_instability hε hr (fun z hz hnear => (hexp z hz hnear).1)

end MathEconLibExamples.Macroeconomics.GalorWeil
