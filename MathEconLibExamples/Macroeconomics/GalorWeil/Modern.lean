/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Primitives
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Permanent modern growth

Global implications of the full endogenous population/resource accounting.
Aggregate expansion is an explicit premise; it is not inferred from a local
steady-state diagram or from household optimization alone.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
open Filter
namespace MathEconLibExamples.Macroeconomics.GalorWeil

lemma resource_step_lower {P : Model} {s : State} (hr : P.Regular) (hv : viable P s) :
    (need P s / P.γ) * s.x ≤ (step P s).x := by
  obtain ⟨ht, _, _, hn⟩ := positive hr hv
  rw [step_resources hr hv]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hn.le ht (min_le_left _ _)) hv.2.2.1.le

lemma need_ge_basic_cost {P : Model} {s : State} (hr : P.Regular) (hv : viable P s) :
    P.q ≤ need P s := by
  obtain ⟨_, _, _, _, _, hq, hu, _, he, hi⟩ := hr
  have hg : 0 ≤ rate P s := hi _ _ hv.1 hv.2.2.2.1
  have hE : 0 ≤ school P s := he _ hg
  unfold need cost
  nlinarith [mul_nonneg hu.le hE, mul_nonneg hg (mul_nonneg hu.le hE)]

/-- A scalar reset/expansion argument: a positive sequence tends to infinity
when every sufficiently late step either expands by a fixed factor >1 or
lands above any prescribed bound. -/
theorem tendsto_of_eventual_expand_or_reset {x : ℕ → ℝ} {k : ℝ}
    (hx : ∀ t, 0 < x t) (hk : 1 < k)
    (hreset : ∀ B : ℝ, 0 < B → ∃ N : ℕ, ∀ t, N ≤ t →
      min (k * x t) B ≤ x (t + 1)) : Tendsto x atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let B := max b 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N, hN⟩ := hreset B hB
  have hbound : ∀ j : ℕ, min (k ^ j * x N) B ≤ x (N + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep := hN (N + j) (Nat.le_add_right _ _)
      have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ k)
      have hmin : min (k ^ (j + 1) * x N) B ≤ min (k * x (N + j)) B := by
        apply le_min
        · by_cases hh : k ^ j * x N ≤ B
          · rw [min_eq_left hh] at hmul
            exact (min_le_left _ _).trans
              (by simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hmul)
          · rw [min_eq_right (le_of_not_ge hh)] at hmul
            have : B ≤ k * x (N + j) := le_trans (by nlinarith) hmul
            exact (min_le_right _ _).trans this
        · exact min_le_right _ _
      simpa [Nat.add_assoc] using hmin.trans hstep
  have hpow : Tendsto (fun j : ℕ => k ^ j * x N) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hk).atTop_mul_const (hx N)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hpow.eventually (eventually_ge_atTop B))
  apply eventually_atTop.2
  refine ⟨N + J, ?_⟩
  intro t ht
  have hNt : N ≤ t := le_trans (Nat.le_add_right _ _) ht
  have hJt : J ≤ t - N := by omega
  have hb := hbound (t - N)
  rw [min_eq_right (hJ (t - N) hJt), Nat.add_sub_of_le hNt] at hb
  exact (le_max_left _ _).trans hb

/-- Endogenous modern resource growth: high population gives uniform expansion;
low population converts growing aggregate resources into a large reset level.
No population-divergence premise is used. -/
theorem resources_tendsto_atTop {P : Model} {s : ℕ → State}
    (hr : P.Regular) (hv : ∀ t, viable P (s t))
    (hs : ∀ t, s (t + 1) = step P (s t))
    (hA : Tendsto (fun t => (s t).x * (s t).L) atTop atTop)
    {Lbar μ : ℝ} (hLbar : 0 < Lbar) (hμ : P.γ < μ)
    (hhigh : ∀ a, viable P a → Lbar ≤ a.L → μ ≤ need P a) :
    Tendsto (fun t => (s t).x) atTop atTop := by
  have hγ : 0 < P.γ := hr.2.2.1
  have hq : 0 < P.q := hr.2.2.2.2.2.1
  have hk : 1 < μ / P.γ := (one_lt_div hγ).mpr hμ
  apply tendsto_of_eventual_expand_or_reset (fun t => (hv t).2.2.1) hk
  intro B hB
  have htarget : 0 < B * Lbar * (P.γ / P.q) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hA.eventually (eventually_ge_atTop (B * Lbar * (P.γ / P.q))))
  refine ⟨N, ?_⟩
  intro t ht
  have hb := resource_step_lower hr (hv t)
  rw [← hs t] at hb
  by_cases hpop : Lbar ≤ (s t).L
  · have hneed := hhigh (s t) (hv t) hpop
    have hquot := (div_le_div_iff_of_pos_right hγ).mpr hneed
    have hh := mul_le_mul_of_nonneg_right hquot (hv t).2.2.1.le
    exact (min_le_left _ _).trans (hh.trans hb)
  · have hpoplt : (s t).L < Lbar := lt_of_not_ge hpop
    have hagg := hN t ht
    have hx : 0 < (s t).x := (hv t).2.2.1
    have hlow : B ≤ (P.q / P.γ) * (s t).x := by
      have ha : B * Lbar * (P.γ / P.q) ≤ (s t).x * Lbar :=
        hagg.trans (mul_le_mul_of_nonneg_left hpoplt.le hx.le)
      have hb' : B * (P.γ / P.q) ≤ (s t).x := by
        apply (mul_le_mul_iff_right₀ hLbar).mp
        nlinarith [ha]
      have hmul := mul_le_mul_of_nonneg_left hb' (div_pos hq hγ).le
      have hid : (P.q / P.γ) * (B * (P.γ / P.q)) = B := by field_simp
      rwa [hid] at hmul
    have hquot := (div_le_div_iff_of_pos_right hγ).mpr (need_ge_basic_cost hr (hv t))
    have hstep := (mul_le_mul_of_nonneg_right hquot hx.le).trans hb
    exact (min_le_right _ _).trans (hlow.trans hstep)

/-- A uniform positive human-capital floor turns resource divergence into
potential-income divergence under the original Cobb--Douglas production law. -/
theorem income_tendsto_atTop {P : Model} {s : ℕ → State}
    (hr : P.Regular) (hv : ∀ t, viable P (s t))
    (hx : Tendsto (fun t => (s t).x) atTop atTop)
    {hMin : ℝ} (hMinPos : 0 < hMin)
    (hfloor : ∀ᶠ t in atTop, hMin ≤ P.h (s t).e (s t).g) :
    Tendsto (fun t => z P (s t)) atTop atTop := by
  have hp : 0 < 1 - P.α := by have := hr.2.1; linarith
  have hpow := (tendsto_rpow_atTop hp).comp hx
  have hconst : 0 < hMin ^ P.α := Real.rpow_pos_of_pos hMinPos _
  apply tendsto_atTop_mono' atTop ?_ (hpow.atTop_mul_const hconst)
  filter_upwards [hfloor] with t ht
  have hcomp := Real.rpow_le_rpow hMinPos.le ht hr.1.le
  have hmul := mul_le_mul_of_nonneg_right hcomp
    (Real.rpow_nonneg (hv t).2.2.1.le (1 - P.α))
  simpa only [z, mul_comm, Function.comp_apply] using hmul

/-- Income divergence eventually makes the subsistence constraint slack or just
binding at the frontier, and the original household child time becomes gamma. -/
theorem eventually_time_eq_gamma {P : Model} {s : ℕ → State}
    (hr : P.Regular) (hv : ∀ t, viable P (s t))
    (hz : Tendsto (fun t => z P (s t)) atTop atTop) :
    ∀ᶠ t in atTop, time P (z P (s t)) = P.γ := by
  filter_upwards [hz.eventually (eventually_ge_atTop (frontier P))] with t ht
  exact min_eq_left ((frontier_iff hr (hr.2.2.2.2.1.trans (hv t).2.2.2.2)).mp ht)

/-- Once child time equals gamma, a uniform schooling-cost bound below gamma
implies population divergence. The bound itself must be established separately. -/
theorem population_tendsto_atTop {P : Model} {s : ℕ → State}
    (hr : P.Regular) (hv : ∀ t, viable P (s t))
    (hs : ∀ t, s (t + 1) = step P (s t))
    (htime : ∀ᶠ t in atTop, time P (z P (s t)) = P.γ)
    {κ : ℝ} (hκγ : κ < P.γ)
    (hcost : ∀ᶠ t in atTop, cost P (school P (s t)) ≤ κ) :
    Tendsto (fun t => (s t).L) atTop atTop := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htime.and hcost)
  have hκ : 0 < κ := lt_of_lt_of_le (positive hr (hv N)).2.1 (hN N le_rfl).2
  have hk : 1 < P.γ / κ := (one_lt_div hκ).mpr hκγ
  have hshift : Tendsto (fun j : ℕ => (s (N + j)).L) atTop atTop := by
    apply tendsto_atTop_of_geom_le (hv N).2.2.2.1 hk
    intro j
    have ht := hN (N + j) (Nat.le_add_right _ _)
    have hkp := (positive hr (hv (N + j))).2.1
    have hb : P.γ / κ ≤ births P (s (N + j)) := by
      unfold births
      rw [ht.1]
      exact div_le_div_of_nonneg_left hr.2.2.1.le hkp ht.2
    have hmul := mul_le_mul_of_nonneg_right hb (hv (N + j)).2.2.2.1.le
    have hs' := congrArg State.L (hs (N + j))
    simpa only [step, Nat.add_assoc] using hmul.trans_eq hs'.symm
  exact (tendsto_add_atTop_iff_nat N).mp (by simpa only [Nat.add_comm] using hshift)

/-- A population threshold for positive chosen schooling yields eventual
positive schooling; the technological condition is an explicit model premise. -/
theorem eventually_school_positive {P : Model} {s : ℕ → State}
    (hv : ∀ t, viable P (s t))
    (hL : Tendsto (fun t => (s t).L) atTop atTop)
    {Lschool : ℝ}
    (hschool : ∀ a, viable P a → Lschool ≤ a.L → 0 < school P a) :
    ∀ᶠ t in atTop, 0 < school P (s t) := by
  filter_upwards [hL.eventually (eventually_ge_atTop Lschool)] with t ht
  exact hschool (s t) (hv t) ht

/-- The same threshold conclusion for the education component of the actual
state path, using the one-period household-to-children timing. -/
theorem eventually_state_education_positive {P : Model} {s : ℕ → State}
    (hs : ∀ t, s (t + 1) = step P (s t))
    (hschool : ∀ᶠ t in atTop, 0 < school P (s t)) :
    ∀ᶠ t in atTop, 0 < (s t).e := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hschool
  apply eventually_atTop.2
  refine ⟨N + 1, ?_⟩
  intro t ht
  have hpred : N ≤ t - 1 := by omega
  have htpos : t - 1 + 1 = t := by omega
  have hs' := congrArg State.e (hs (t - 1))
  rw [htpos] at hs'
  change (s t).e = school P (s (t - 1)) at hs'
  rw [hs']
  exact hN _ hpred

end MathEconLibExamples.Macroeconomics.GalorWeil
end
