/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Market concentration from scale economies

Imas, Koh and Legg, *Organizing Intelligence* (2026), Proposition 3 and the
proof of Lemma 3, https://arxiv.org/abs/2611.05417. We take the cost comparisons
as inputs. The measure counts positive-scale firms, possibly with weights.
Unrepresented output is charged separately. Neither the measure nor its
restriction to large firms needs to be a probability measure.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.ScaleConcentration

open MeasureTheory Filter Real
open scoped Topology

variable {α x : ℝ}

/-- Power costs charge a premium for splitting output into smaller shares. -/
theorem power_gap (ha : α < 1) (hx : 0 ≤ x) :
    x + (1 - α) * (x - x ^ 2) ≤ x ^ α := by
  rcases hx.eq_or_lt with he | hp
  · subst x
    simpa using Real.rpow_nonneg (le_refl (0 : ℝ)) α
  have hlog := Real.log_le_sub_one_of_pos hp
  have h := Real.add_one_le_exp (log x * (α - 1))
  have he : x ^ α = x * exp (log x * (α - 1)) := by
    rw [Real.rpow_def_of_pos hp, show log x * α = log x + log x * (α - 1) by ring,
      Real.exp_add, Real.exp_log hp]
  rw [he]
  have h' : 1 + (1 - α) * (1 - x) ≤ exp (log x * (α - 1)) := by
    linarith [mul_le_mul_of_nonneg_left hlog (sub_pos.mpr ha).le]
  exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left h' hp.le)

variable {F : Type*} [MeasurableSpace F] {μ : Measure F} {s c : F → ℝ}

/-- Positive-scale output shares fit the market. The missing mass accounts
for output supplied by atomistic producers. -/
structure Shares (μ : Measure F) (s : F → ℝ) : Prop where
  bounds : ∀ᵐ i ∂μ, 0 ≤ s i ∧ s i ≤ 1
  finite : Integrable s μ
  fit : (∫ i, s i ∂μ) ≤ 1

/-- Squared market shares integrated against the industry measure. -/
def concentration (μ : Measure F) (s : F → ℝ) : ℝ := ∫ i, s i ^ 2 ∂μ

theorem Shares.square (hs : Shares μ s) : Integrable (fun i ↦ s i ^ 2) μ := by
  refine hs.finite.mono' (hs.finite.aestronglyMeasurable.pow 2) ?_
  filter_upwards [hs.bounds] with i hi
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [hi.1, hi.2]

theorem Shares.le_one (hs : Shares μ s) : concentration μ s ≤ 1 := by
  refine le_trans (integral_mono_ae hs.square hs.finite ?_) hs.fit
  filter_upwards [hs.bounds] with i hi
  nlinarith [hi.1, hi.2]

/-- Small activities can satisfy the linear alternative instead of the power
bound. Costs are expressed in units of the large-firm lower cost benchmark.
The last term charges the same linear floor to residual output. -/
theorem deficit (ha : 0 < α) (ha' : α < 1) (hs : Shares μ s) (hc : Integrable c μ)
    (floorCost : ∀ᵐ i ∂μ, s i ^ α ≤ c i ∨ 2 * s i ≤ c i)
    {ε : ℝ} (budget : (∫ i, c i ∂μ) + 2 * (1 - ∫ i, s i ∂μ) ≤ 1 + ε) :
    (1 - α) * (1 - concentration μ s) ≤ ε := by
  have h : Integrable (fun i ↦ (1 - α) * (s i - s i ^ 2)) μ :=
    (hs.finite.sub hs.square).const_mul (1 - α)
  have hle : (∫ i, s i + (1 - α) * (s i - s i ^ 2) ∂μ) ≤ ∫ i, c i ∂μ := by
    refine integral_mono_ae (hs.finite.add h) hc ?_
    filter_upwards [hs.bounds, floorCost] with i hi hcost
    change s i + (1 - α) * (s i - s i ^ 2) ≤ c i
    rcases hcost with hp | hl
    · exact (power_gap ha' hi.1).trans hp
    linarith [mul_nonneg ha.le hi.1, mul_nonneg (sub_pos.mpr ha').le (sq_nonneg (s i))]
  rw [integral_add hs.finite h, integral_const_mul, integral_sub hs.finite hs.square] at hle
  unfold concentration
  linarith [mul_nonneg ha.le (sub_nonneg.mpr hs.fit)]

/-- The normalization and the firms meeting each cost bound may depend on
the tolerance. No fixed partition into large and small firms is required. -/
theorem concentrates (ha : 0 < α) (ha' : α < 1)
    (μn : ℕ → Measure F) (sn : ℕ → F → ℝ) (hs : ∀ n, Shares (μn n) (sn n))
    (compareCost : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ C : F → ℝ,
      Integrable C (μn n) ∧
      (∀ᵐ i ∂(μn n), sn n i ^ α ≤ C i ∨ 2 * sn n i ≤ C i) ∧
      (∫ i, C i ∂(μn n)) + 2 * (1 - ∫ i, sn n i ∂(μn n)) ≤ 1 + ε) :
    Tendsto (fun n ↦ concentration (μn n) (sn n)) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hpos := mul_pos (sub_pos.mpr ha') (sub_pos.mpr hb)
    filter_upwards [compareCost _ (half_pos hpos)] with n hn
    obtain ⟨C, hc, hf, hu⟩ := hn
    have h := deficit ha ha' (hs n) hc hf hu
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ha').le
    linarith
  · exact Eventually.of_forall fun n ↦ (hs n).le_one.trans_lt hb

/-- Replication with a uniform per-firm share cap bounds concentration. -/
theorem replication (hs : Shares μ s) {b : ℝ} (hb : 0 ≤ b)
    (cap : ∀ᵐ i ∂μ, s i ≤ b) : concentration μ s ≤ b := by
  have hle : concentration μ s ≤ ∫ i, b * s i ∂μ := by
    refine integral_mono_ae hs.square (hs.finite.const_mul b) ?_
    filter_upwards [hs.bounds, cap] with i hi hc
    exact show s i ^ 2 ≤ b * s i by rw [sq]; exact mul_le_mul_of_nonneg_right hc hi.1
  rw [integral_const_mul] at hle
  exact hle.trans (mul_le_of_le_one_right hb hs.fit)

/-- At large output the linear lower bound dominates twice the power benchmark. -/
theorem linear_dominates (ha : α < 1) {k δ : ℝ} (hk : 0 < k) (hd : 0 < δ) :
    ∀ᶠ Q : ℝ in atTop, 2 * (k * Q ^ α) ≤ δ * Q := by
  have h := tendsto_rpow_neg_atTop (sub_pos.mpr ha)
  have hp : 0 < 2 * k := by linarith
  filter_upwards [h.eventually (gt_mem_nhds (div_pos hd hp)),
    eventually_gt_atTop (0 : ℝ)] with Q hQ hpos
  change Q ^ (-(1 - α)) < δ / (2 * k) at hQ
  rw [show -(1 - α) = α - 1 by ring, Real.rpow_sub hpos, Real.rpow_one,
    div_lt_div_iff₀ hpos hp] at hQ
  linarith

/-- Normalize a comparison in resource units. The output of a firm with
share s is Qs. Missing output costs at least δ per unit. -/
theorem normalize {Q k δ ε : ℝ} (hQ : 0 < Q) (hk : 0 < k)
    (hdom : 2 * (k * Q ^ α) ≤ δ * Q) (hs : Shares μ s) (hc : Integrable c μ)
    (floorCost : ∀ᵐ i ∂μ, k * (Q * s i) ^ α ≤ c i ∨ δ * (Q * s i) ≤ c i)
    (budget : (∫ i, c i ∂μ) + δ * (Q * (1 - ∫ i, s i ∂μ)) ≤ (1 + ε) * (k * Q ^ α)) :
    ∃ C : F → ℝ, Integrable C μ ∧
      (∀ᵐ i ∂μ, s i ^ α ≤ C i ∨ 2 * s i ≤ C i) ∧
      (∫ i, C i ∂μ) + 2 * (1 - ∫ i, s i ∂μ) ≤ 1 + ε := by
  have hp := mul_pos hk (Real.rpow_pos_of_pos hQ α)
  refine ⟨fun i ↦ c i / (k * Q ^ α), hc.div_const _, ?_, ?_⟩
  · filter_upwards [hs.bounds, floorCost] with i hi h
    rcases h with hl | hl
    · left
      apply (le_div_iff₀ hp).mpr
      rw [Real.mul_rpow hQ.le hi.1] at hl
      linarith
    · right
      apply (le_div_iff₀ hp).mpr
      linarith [mul_le_mul_of_nonneg_right hdom hi.1]
  · rw [integral_div, ← le_sub_iff_add_le, div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right hdom (sub_nonneg.mpr hs.fit)]

/-- Large-market concentration from primitive cost comparisons. For each
tolerance choose fixed positive cost coefficients. Eventually every firm
meets either floor, and the industry bill including the residual floor
fits the one-machine-firm benchmark up to that relative tolerance. -/
theorem large_market (ha : 0 < α) (ha' : α < 1)
    (μn : ℕ → Measure F) (sn : ℕ → F → ℝ) (hs : ∀ n, Shares (μn n) (sn n))
    (Q : ℕ → ℝ) (growth : Tendsto Q atTop atTop)
    (cost : ℕ → F → ℝ)
    (compareCost : ∀ ε : ℝ, 0 < ε → ∃ k > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ᶠ n in atTop, Integrable (cost n) (μn n) ∧
        (∀ᵐ i ∂(μn n), k * (Q n * sn n i) ^ α ≤ cost n i ∨
          δ * (Q n * sn n i) ≤ cost n i) ∧
        (∫ i, cost n i ∂(μn n)) + δ * (Q n * (1 - ∫ i, sn n i ∂(μn n))) ≤
          (1 + ε) * (k * (Q n) ^ α)) :
    Tendsto (fun n ↦ concentration (μn n) (sn n)) atTop (𝓝 1) := by
  apply concentrates ha ha' μn sn hs
  intro ε hε
  obtain ⟨k, hk, δ, hd, h⟩ := compareCost ε hε
  filter_upwards [h, growth.eventually (linear_dominates ha' hk hd),
    growth.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hdom hp
  exact normalize hp hk hdom (hs n) hn.1 hn.2.1 hn.2.2

/-- Uniformly bounded capacities imply vanishing concentration as demand grows. -/
theorem disperses (μn : ℕ → Measure F) (sn : ℕ → F → ℝ)
    (hs : ∀ n, Shares (μn n) (sn n)) (Q : ℕ → ℝ) (growth : Tendsto Q atTop atTop)
    {K : ℝ} (hk : 0 ≤ K) (capacity : ∀ n, ∀ᵐ i ∂(μn n), Q n * sn n i ≤ K) :
    Tendsto (fun n ↦ concentration (μn n) (sn n)) atTop (𝓝 0) := by
  have hu : Tendsto (fun n ↦ K / Q n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop growth
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n ↦ integral_nonneg fun i ↦ sq_nonneg (sn n i)) ?_
  filter_upwards [growth.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  apply replication (hs n) (div_nonneg hk hn.le)
  filter_upwards [capacity n] with i hi
  exact (le_div_iff₀ hn).mpr (by rw [mul_comm]; exact hi)

/-- At exponent one two identical firms match the benchmark exactly, but
their concentration is only one half. Thus the strict exponent matters. -/
theorem critical_split :
    ∃ (ν : Measure Bool) (u : Bool → ℝ), Shares ν u ∧
      (∫ i, u i ∂ν) = 1 ∧ (∫ i, u i ^ (1 : ℝ) ∂ν) = 1 ∧
      concentration ν u = 1 / 2 := by
  let ν := Measure.dirac true + Measure.dirac false
  have mass (a : ℝ) : (∫ _ : Bool, a ∂ν) = a + a := by
    unfold ν
    rw [integral_add_measure (integrable_const _) (integrable_const _),
      integral_dirac, integral_dirac]
  refine ⟨ν, fun _ ↦ 1 / 2, ⟨Eventually.of_forall fun _ ↦ by norm_num,
    integrable_const _, ?_⟩, ?_, ?_, ?_⟩
  all_goals norm_num [concentration, mass]

end MathEconLibExamples.ScaleConcentration
