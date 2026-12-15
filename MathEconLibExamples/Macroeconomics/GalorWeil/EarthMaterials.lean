/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthHouseholds
public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthLongRun
public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthCritical
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The material budget on the endogenous population path

q is the fraction of last period's unrecovered loss per service that remains.
The ordinary ratio test is inconclusive at equality. Geometric convergence
of the demographic transition settles that boundary.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth.Solar

def loss (P : Solar) (ℓ q : ℝ) (t : ℕ) :=
  leakagePerService ℓ q t * (P.market P.cohort t).service

def MaterialsFit (P : Solar) (ℓ q W : ℝ) :=
  ∀ T : ℕ, (∑ t ∈ Finset.range T, P.loss ℓ q t) ≤ W

variable {P : Solar} {ℓ q W : ℝ}

theorem Regular.loss_nonneg (h : P.Regular) (hℓ : 0 < ℓ) (hq : 0 ≤ q)
    (t : ℕ) : 0 ≤ P.loss ℓ q t :=
  mul_nonneg (mul_nonneg hℓ.le (pow_nonneg hq t)) (h.spot h.cohort_pos t).nonneg

theorem Regular.loss_step (h : P.Regular) (ℓ q : ℝ) (t : ℕ) :
    P.loss ℓ q (t+1) = q * (1 + P.rate * P.cohort t) * P.loss ℓ q t := by
  rw [loss, loss, h.service_eq h.cohort_pos, h.service_eq h.cohort_pos, capital]
  unfold leakagePerService
  rw [pow_succ]
  ring

theorem Regular.summable_loss (h : P.Regular) (hℓ : 0 < ℓ) (hq : 0 ≤ q)
    (hg : q * (1 + 5 / P.θ) < 1) : Summable (P.loss ℓ q) := by
  obtain ⟨c, hc, hc1⟩ := exists_between hg
  have ht : Filter.Tendsto (fun t => q * (1 + P.rate * P.cohort t)) Filter.atTop
      (nhds (q * (1 + 5 / P.θ))) :=
    (tendsto_const_nhds.add (knowledge_growth_tendsto h.skills h.rate h.population)).const_mul q
  apply summable_of_ratio_norm_eventually_le hc1
  filter_upwards [ht.eventually_le_const hc] with t hstep
  rw [Real.norm_of_nonneg (h.loss_nonneg hℓ hq (t+1)),
    Real.norm_of_nonneg (h.loss_nonneg hℓ hq t), h.loss_step]
  exact mul_le_mul_of_nonneg_right hstep (h.loss_nonneg hℓ hq t)

theorem Regular.material_failure (h : P.Regular) (hℓ : 0 < ℓ) (hq : 0 ≤ q)
    (hg : 1 ≤ q * (1 + 5 / P.θ)) (W : ℝ) :
    ∃ T : ℕ, W < ∑ t ∈ Finset.range T, P.loss ℓ q t := by
  have hq' : 0 < q := lt_of_le_of_ne hq (by
    intro he
    rw [← he, zero_mul] at hg
    exact (by norm_num : ¬ (1:ℝ) ≤ 0) hg)
  have hx : ∀ t, 0 < P.loss ℓ q t := by
    intro t
    rw [loss, h.service_eq h.cohort_pos]
    exact mul_pos (mul_pos hℓ (pow_pos hq' t))
      (mul_pos (h.capital_pos h.cohort_pos t) h.scale)
  let δ := 1 - min (P.exposure * P.N₀) 1 / 10
  let C := q / P.θ * |P.exposure * P.N₀ - 5|
  have hC : 0 ≤ C := mul_nonneg (div_nonneg hq h.skills.le) (abs_nonneg _)
  have hd : 0 ≤ δ := by
    dsimp [δ]
    linarith [min_le_right (P.exposure * P.N₀) 1]
  have hd1 : δ < 1 := by
    dsimp [δ]
    linarith [lt_min (mul_pos h.exposure h.population) zero_lt_one]
  refine declining_gap_exhausts hx hC hd hd1 ?_ W
  intro t
  rw [h.loss_step]
  apply mul_le_mul_of_nonneg_right _ (hx t).le
  have herr : -(P.exposure * P.cohort t - 5) ≤ δ ^ t * |P.exposure * P.N₀ - 5| :=
    (neg_le_abs _).trans (people_error_bound h.exposure h.population t)
  have hgap := mul_le_mul_of_nonneg_left herr (div_nonneg hq h.skills.le)
  have heq : q * (1 + 5 / P.θ) - q * (1 + P.rate * P.cohort t) =
      q / P.θ * (-(P.exposure * P.cohort t - 5)) := by
    rw [Solar.exposure]
    have hθ := h.skills.ne'
    field_simp
    ring
  unfold C
  linarith only [hg, heq, hgap]

/-- Exact lifetime feasibility, including the knife edge and the size of the
initial reserve. The sum is economically relevant only in the summable case. -/
theorem Regular.materials_iff (h : P.Regular) (hℓ : 0 < ℓ) (hq : 0 ≤ q) :
    P.MaterialsFit ℓ q W ↔
    q * (1 + 5 / P.θ) < 1 ∧ (∑' t, P.loss ℓ q t) ≤ W := by
  constructor
  · intro hw
    have hg : q * (1 + 5 / P.θ) < 1 := by
      by_contra! hbad
      obtain ⟨T, hT⟩ := h.material_failure hℓ hq hbad W
      exact (hw T).not_gt hT
    exact ⟨hg, le_of_tendsto (h.summable_loss hℓ hq hg).hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall hw)⟩
  · rintro ⟨hg, hW⟩ T
    exact (sum_le_hasSum (Finset.range T) (fun t _ => h.loss_nonneg hℓ hq t)
      (h.summable_loss hℓ hq hg).hasSum).trans hW

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth.Solar
end
