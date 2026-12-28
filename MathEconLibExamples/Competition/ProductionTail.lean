/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Production at large feasible firms

Imas, Koh and Legg, *Organizing Intelligence* (2026), Assumption 1 and
Appendix A.2.3, https://arxiv.org/abs/2611.05417. Index feasible positive
firms by an arbitrary type. We use only the restrictions of the uniform
tail and coefficient continuity to those firms. Bounded average product
on bounded scales includes the infinitesimal limit.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Industry

open Real Filter Set
open scoped Topology

/-- t is the human share, m firm mass, q output and H total human stock.
The pure machine coefficient and exponent are A and γ. -/
structure Technology (F : Type*) where
  m : F → ℝ
  t : F → ℝ
  q : F → ℝ
  a : F → ℝ
  g : F → ℝ
  H : ℝ
  K : ℝ
  A : ℝ
  γ : ℝ
  w : ℝ
  r : ℝ
  mass : ∀ i, 0 < m i
  output : ∀ i, 0 < q i
  fraction : ∀ i, t i ∈ Icc (0 : ℝ) 1
  stock : ∀ i, t i * m i ≤ H
  lip : ∀ i, |g i - γ| ≤ K * t i
  lip_nonneg : 0 ≤ K
  coeff : 0 < A
  wage : 0 < w
  rent : 0 < r
  continuity : Tendsto a (comap t (𝓝 0)) (𝓝 A)
  tail : Tendsto (fun i ↦ q i / m i ^ g i - a i) (comap m atTop) (𝓝 0)
  localBound : ∀ B : ℝ, ∃ D > (0 : ℝ), ∀ i, m i ≤ B → q i ≤ D * m i
  machine : ℝ → F
  scale : ∀ x > 0, m (machine x) = x
  pureMix : ∀ x > 0, t (machine x) = 0
  ray : ContinuousOn (fun x ↦ q (machine x)) (Ioi 0)

namespace Technology

variable {F : Type*} (T : Technology F)

/-- Resource cost at reservation wages. -/
def cost (i : F) : ℝ := (T.w * T.t i + T.r * (1 - T.t i)) * T.m i

theorem floor_cost (i : F) : min T.w T.r * T.m i ≤ T.cost i := by
  apply mul_le_mul_of_nonneg_right _ (T.mass i).le
  linarith [mul_le_mul_of_nonneg_right (min_le_left T.w T.r) (T.fraction i).1,
    mul_le_mul_of_nonneg_right (min_le_right T.w T.r) (sub_nonneg.mpr (T.fraction i).2)]

theorem human_vanishes : Tendsto T.t (comap T.m atTop) (𝓝 0) := by
  have hm : Tendsto T.m (comap T.m atTop) atTop := tendsto_comap
  exact squeeze_zero (fun i ↦ (T.fraction i).1)
    (fun i ↦ (le_div_iff₀ (T.mass i)).mpr (T.stock i))
    (tendsto_const_nhds.div_atTop hm)

/-- Scarcity improves convergence of the exponent enough to absorb log mass. -/
theorem exponent_error :
    Tendsto (fun i ↦ log (T.m i) * (T.g i - T.γ)) (comap T.m atTop) (𝓝 0) := by
  have hm : Tendsto T.m (comap T.m atTop) atTop := tendsto_comap
  have hlog : Tendsto (fun i ↦ log (T.m i) / T.m i) (comap T.m atTop) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm
  have hu : Tendsto (fun i ↦ T.K * T.H * (log (T.m i) / T.m i))
      (comap T.m atTop) (𝓝 0) := by simpa using hlog.const_mul (T.K * T.H)
  have hb : ∀ᶠ i in comap T.m atTop,
      |log (T.m i) * (T.g i - T.γ)| ≤ T.K * T.H * (log (T.m i) / T.m i) := by
    filter_upwards [hm.eventually (eventually_ge_atTop 1)] with i hi
    have hl := log_nonneg hi
    rw [abs_mul, abs_of_nonneg hl]
    calc
      _ ≤ log (T.m i) * (T.K * (T.H / T.m i)) :=
        mul_le_mul_of_nonneg_left ((T.lip i).trans (mul_le_mul_of_nonneg_left
          ((le_div_iff₀ (T.mass i)).mpr (T.stock i)) T.lip_nonneg)) hl
      _ = _ := by ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hu.neg) hu
    (hb.mono fun _ h ↦ (abs_le.mp h).1) (hb.mono fun _ h ↦ (abs_le.mp h).2)

theorem production :
    Tendsto (fun i ↦ T.q i / T.m i ^ T.γ) (comap T.m atTop) (𝓝 T.A) := by
  have ha := T.continuity.mono_left T.human_vanishes.le_comap
  have h := (T.tail.add ha).mul T.exponent_error.exp
  rw [zero_add, exp_zero, mul_one] at h
  refine h.congr fun i ↦ ?_
  simp only [sub_add_cancel]
  rw [← rpow_def_of_pos (T.mass i), rpow_sub (T.mass i)]
  have hp := rpow_pos_of_pos (T.mass i) (T.g i)
  have hq := rpow_pos_of_pos (T.mass i) T.γ
  field_simp

/-- The sharp cost coefficient is the same for all large feasible firms. -/
theorem cost_limit (hg : 0 < T.γ) :
    Tendsto (fun i ↦ T.cost i / T.q i ^ T.γ⁻¹) (comap T.m atTop)
      (𝓝 (T.r / T.A ^ T.γ⁻¹)) := by
  have h := T.human_vanishes
  have unitCost : Tendsto (fun i ↦ T.w * T.t i + T.r * (1 - T.t i))
      (comap T.m atTop) (𝓝 T.r) := by
    simpa using (h.const_mul T.w).add ((h.const_sub 1).const_mul T.r)
  have hp := T.production.rpow_const (p := T.γ⁻¹) (Or.inl T.coeff.ne')
  refine (unitCost.div hp (rpow_pos_of_pos T.coeff _).ne').congr fun i ↦ ?_
  rw [div_rpow (T.output i).le (rpow_pos_of_pos (T.mass i) _).le,
    ← rpow_mul (T.mass i).le, mul_inv_cancel₀ hg.ne', rpow_one, cost]
  have hm := T.mass i
  have hq := rpow_pos_of_pos (T.output i) T.γ⁻¹
  field_simp

private theorem threshold {p : F → Prop} (h : ∀ᶠ i in comap T.m atTop, p i) :
    ∃ B > (0 : ℝ), ∀ i, B ≤ T.m i → p i := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 (eventually_comap.mp h)
  exact ⟨max 1 b, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun i hi ↦ hb _ ((le_max_right _ _).trans hi) i rfl⟩

/-- Smaller firms instead face a positive linear resource floor. -/
theorem lower (hg : 0 < T.γ) {k : ℝ} (hk : k < T.r / T.A ^ T.γ⁻¹) :
    ∃ δ > (0 : ℝ), ∀ i, k * T.q i ^ T.γ⁻¹ ≤ T.cost i ∨ δ * T.q i ≤ T.cost i := by
  obtain ⟨B, _, hb⟩ := T.threshold ((T.cost_limit hg).eventually (lt_mem_nhds hk))
  obtain ⟨D, hd, hD⟩ := T.localBound B
  refine ⟨min T.w T.r / D, div_pos (lt_min T.wage T.rent) hd, fun i ↦ ?_⟩
  rcases le_total B (T.m i) with hi | hi
  · exact Or.inl ((lt_div_iff₀ (rpow_pos_of_pos (T.output i) _)).mp (hb i hi)).le
  right
  refine le_trans ?_ (T.floor_cost i)
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_left (hD i hi) (lt_min T.wage T.rent).le]

/-- In the subcritical regime a bounded unit cost imposes a uniform output cap. -/
theorem capacity (hg : T.γ < 1) (p : ℝ) :
    ∃ K ≥ (0 : ℝ), ∀ i, T.cost i ≤ p * T.q i → T.q i ≤ K := by
  have hm : Tendsto T.m (comap T.m atTop) atTop := tendsto_comap
  have hq : Tendsto (fun i ↦ T.q i / T.m i) (comap T.m atTop) (𝓝 0) := by
    have h := T.production.mul ((tendsto_rpow_neg_atTop (sub_pos.mpr hg)).comp hm)
    rw [mul_zero] at h
    refine h.congr fun i ↦ ?_
    simp only [Function.comp_apply, neg_sub, rpow_sub (T.mass i), rpow_one]
    have hp := rpow_pos_of_pos (T.mass i) T.γ
    have hi := T.mass i
    field_simp
  have h : Tendsto (fun i ↦ p * (T.q i / T.m i)) (comap T.m atTop) (𝓝 0) := by
    simpa using hq.const_mul p
  obtain ⟨B, hB, hb⟩ := T.threshold (h.eventually (gt_mem_nhds (lt_min T.wage T.rent)))
  obtain ⟨D, hd, hD⟩ := T.localBound B
  refine ⟨D * B, (mul_pos hd hB).le, fun i hi ↦ ?_⟩
  have hsmall : T.m i ≤ B := by
    apply le_of_not_gt
    intro hbig
    have hw : p * (T.q i / T.m i) < min T.w T.r := hb i hbig.le
    rw [← mul_div_assoc, div_lt_iff₀ (T.mass i)] at hw
    exact hw.not_ge ((T.floor_cost i).trans hi)
  exact (hD i hsmall).trans (mul_le_mul_of_nonneg_left hsmall hd.le)

end Technology
end MathEconLibExamples.Industry
