/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.ProductionTail
public import MathEconLibExamples.Competition.ScaleConcentration
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large markets with reproducible machines

Imas, Koh and Legg, *Organizing Intelligence* (2026), Proposition 3,
https://arxiv.org/abs/2611.05417. We use the welfare and price-support
implications of equilibrium. Demand enters through two gross benefit bounds:
an upper price and the right limit of average benefit at zero.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Industry

open MeasureTheory Filter ScaleConcentration
open scoped Topology

variable {F : Type*} [MeasurableSpace F] {T : Technology F}

/-- Positive firms are measured by μ. Their output shares are s. The
remaining production uses a mass of atomistic inputs with bounded productivity
and at least the cheaper input price. The feasible set uses (output, cost). -/
structure Markets (T : Technology F) where
  μ : ℕ → Measure F
  s : ℕ → F → ℝ
  Q : ℕ → ℝ
  atom : ℕ → ℝ
  payment : ℕ → ℝ
  D : ℝ
  shares : ∀ n, Shares (μ n) (s n)
  total : ∀ n, 0 ≤ Q n
  account : ∀ n, ∀ᵐ i ∂(μ n), Q n * s n i = T.q i
  finite : ∀ n, Integrable T.cost (μ n)
  atom_nonneg : ∀ n, 0 ≤ atom n
  productivity : 0 < D
  residual : ∀ n, Q n * (1 - ∫ i, s n i ∂(μ n)) ≤ D * atom n
  inputs : ∀ n, min T.w T.r * atom n ≤ payment n
  benefit : ℕ → ℝ → ℝ
  feasible : ℕ → ℝ → ℝ → Prop
  realized : ∀ n, feasible n (Q n) ((∫ i, T.cost i ∂(μ n)) + payment n)
  efficient : ∀ n q c, feasible n q c →
    benefit n q - c ≤ benefit n (Q n) - ((∫ i, T.cost i ∂(μ n)) + payment n)
  single : ∀ n x, 0 < x → feasible n (T.q (T.machine x)) (T.r * x)
  priceBound : ∃ p > (0 : ℝ), ∀ n q, 0 ≤ q → benefit n q ≤ p * q
  rate : ℝ
  replicate : ∀ n q, 0 ≤ q → feasible n q (rate * q)
  scaleDemand : ∀ n : ℕ, ∀ z > (0 : ℝ), benefit n (n * z) = n * benefit 1 z
  viable : ∃ p > rate, Tendsto (fun z ↦ benefit 1 z / z) (𝓝[>] 0) (𝓝 p)

namespace Markets

variable (E : Markets T)

/-- The welfare of a viable replicated machine plan grows linearly. -/
theorem growth : Tendsto E.Q atTop atTop := by
  obtain ⟨p, hp, hu⟩ := E.priceBound
  obtain ⟨b, hb, hv⟩ := E.viable
  obtain ⟨z, hz, hz'⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ z : ℝ in 𝓝[>] 0, z ∈ Set.Ioi (0 : ℝ)).and
    (hv.eventually (lt_mem_nhds hb))).exists
  have hz₀ : 0 < z := hz
  have hgain : 0 < E.benefit 1 z - E.rate * z :=
    sub_pos.mpr ((lt_div_iff₀ hz₀).mp hz')
  have hc := div_pos hgain hp
  refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have he := E.efficient n _ _ (E.replicate n (n * z) (mul_nonneg (Nat.cast_nonneg n) hz₀.le))
  have hcost : 0 ≤ ∫ i, T.cost i ∂(E.μ n) :=
    integral_nonneg fun i ↦ (mul_nonneg (lt_min T.wage T.rent).le
      (T.mass i).le).trans (T.floor_cost i)
  have hpay := (mul_nonneg (lt_min T.wage T.rent).le (E.atom_nonneg n)).trans (E.inputs n)
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  rw [E.scaleDemand n z hz₀] at he
  linarith [hu n _ (E.total n)]

/-- A pure machine plan producing exactly the target is an admissible
surplus comparison. Its benefit cancels without any differentiability. -/
theorem benchmark (hg : 0 < T.γ) {b : ℝ} (hb : T.r / T.A ^ T.γ⁻¹ < b) :
    ∀ᶠ n in atTop, (∫ i, T.cost i ∂(E.μ n)) + E.payment n ≤ b * E.Q n ^ T.γ⁻¹ := by
  filter_upwards [E.growth.eventually (T.machine_match hg hb)] with n hn
  obtain ⟨x, hx, he, hc⟩ := hn
  have h := E.efficient n _ _ (E.single n x hx)
  rw [he] at h
  linarith

/-- Proposition 3(ii). No assumption on the size distribution, firm's share
of industry cost, or exogenous growth of aggregate output is needed. -/
theorem supercritical (hg : 1 < T.γ) :
    Tendsto (fun n ↦ concentration (E.μ n) (E.s n)) atTop (𝓝 1) := by
  have hp := zero_lt_one.trans hg
  refine large_market (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ hg)
    E.μ E.s E.shares E.Q E.growth (fun _ ↦ T.cost) ?_
  intro ε he
  let a := T.r / T.A ^ T.γ⁻¹
  have ha : 0 < a := div_pos T.rent (Real.rpow_pos_of_pos T.coeff _)
  let k := a / (1 + ε / 2)
  have hd : 0 < 1 + ε / 2 := by linarith
  have hk : 0 < k := div_pos ha hd
  have heq : k * (1 + ε / 2) = a := div_mul_cancel₀ a hd.ne'
  have hlo : k < a := by linarith [mul_pos hk he]
  have hhi : a < (1 + ε) * k := by linarith [mul_pos hk he]
  obtain ⟨δ, hδ, hf⟩ := T.lower hp hlo
  let d := min δ (min T.w T.r / E.D)
  have hd' : 0 < d := lt_min hδ (div_pos (lt_min T.wage T.rent) E.productivity)
  refine ⟨k, hk, d, hd', ?_⟩
  filter_upwards [E.benchmark hp hhi] with n hn
  refine ⟨E.finite n, ?_, ?_⟩
  · filter_upwards [E.account n] with i hi
    rw [hi]
    exact (hf i).imp_right fun h ↦
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (T.output i).le).trans h
  · have hle : d * E.D ≤ min T.w T.r :=
      (le_div_iff₀ E.productivity).mp (min_le_right _ _)
    have hres := mul_le_mul_of_nonneg_left (E.residual n) hd'.le
    have hh := mul_le_mul_of_nonneg_right hle (E.atom_nonneg n)
    linarith [E.inputs n]

/-- Supporting price covers active bills, which dominate resource costs.
The atomistic machine option caps the output price. -/
structure Support : Prop where
  prices : ∀ n, ∃ p ≤ E.rate, ∃ bill : F → ℝ,
    ∀ᵐ i ∂(E.μ n), T.cost i ≤ bill i ∧ bill i = p * T.q i

theorem bounded (h : E.Support) (hg : T.γ < 1) :
    ∃ K ≥ (0 : ℝ), ∀ n, ∀ᵐ i ∂(E.μ n), E.Q n * E.s n i ≤ K := by
  obtain ⟨K, hk, hK⟩ := T.capacity hg E.rate
  refine ⟨K, hk, fun n ↦ ?_⟩
  obtain ⟨p, hp, bill, hb⟩ := h.prices n
  filter_upwards [hb, E.account n] with i hi he
  rw [he]
  exact hK i (hi.1.trans (hi.2.le.trans (mul_le_mul_of_nonneg_right hp (T.output i).le)))

/-- Proposition 3(i), with zero essential supremum for a null industry. -/
theorem subcritical (h : E.Support) (hg : T.γ < 1) :
    Tendsto (fun n ↦ essSup (fun i ↦ ENNReal.ofReal (E.s n i)) (E.μ n))
      atTop (𝓝 0) := by
  obtain ⟨K, hk, hK⟩ := E.bounded h hg
  have hu : Tendsto (fun n ↦ K / E.Q n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop E.growth
  have he := ENNReal.tendsto_ofReal hu
  rw [ENNReal.ofReal_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [E.growth.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hK n] with i hi
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hn).mpr (by rw [mul_comm]; exact hi))

theorem subcritical_index (h : E.Support) (hg : T.γ < 1) :
    Tendsto (fun n ↦ concentration (E.μ n) (E.s n)) atTop (𝓝 0) := by
  obtain ⟨K, hk, hK⟩ := E.bounded h hg
  exact disperses E.μ E.s E.shares E.Q E.growth hk hK

/-- Proposition 3 for the supported efficient industries above. Neither
implication specifies the boundary case γ = 1. -/
theorem proposition_three (h : E.Support) :
    (T.γ < 1 → Tendsto (fun n ↦ essSup (fun i ↦ ENNReal.ofReal (E.s n i)) (E.μ n))
      atTop (𝓝 0)) ∧
    (1 < T.γ → Tendsto (fun n ↦ concentration (E.μ n) (E.s n)) atTop (𝓝 1)) :=
  ⟨E.subcritical h, E.supercritical⟩

end Markets
end MathEconLibExamples.Industry
