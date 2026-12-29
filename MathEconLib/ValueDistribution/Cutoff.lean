/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.ForMathlib.Order.AntitoneFixedPoint
public import MathEconLib.ValueDistribution.StochasticDominance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring

/-!
# Participation below a cost cutoff

A type with cost t participates when the benefit strictly exceeds t. At a tie the
type stays out, so participation is the complement of closed-tail demand. The
strict comparison matters when some types have exactly the cutoff cost.

A higher cost distribution reduces participation at every fixed cutoff. When the
benefit depends on anticipated participation, a continuous weakly decreasing
benefit and atomless costs determine a unique consistent participation rate.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace MathEconLib.ValueDistribution

/-- Probability of a draw strictly below t. Types exactly at t are excluded. -/
def probBelow (D : ValueDistribution) (t : ℝ) : ℝ := 1 - D.probAtLeast t

/-- The strict lower tail is the mass of the open ray, including for discrete laws. -/
theorem probBelow_eq_measure_Iio (D : ValueDistribution) (t : ℝ) :
    D.probBelow t = (D : Measure ℝ).real (Iio t) := by
  rw [probBelow, D.probAtLeast_eq_one_sub_measure_Iio, sub_sub_cancel]

/-- Cutoff participation removes exactly the mass of indifferent types from the CDF. -/
theorem probBelow_eq_cdf_sub_mass (D : ValueDistribution) (t : ℝ) :
    D.probBelow t = cdf (D : Measure ℝ) t - D {t} := by
  rw [probBelow, D.probAtLeast_eq_one_sub_cdf_add_mass]
  ring

/-- For atomless laws one can use the usual CDF, including its derivative formulas. -/
theorem probBelow_eq_cdf (D : ValueDistribution) [NullSingletonClass (D : Measure ℝ)] :
    D.probBelow = cdf (D : Measure ℝ) := by
  funext t
  rw [probBelow, D.probAtLeast_eq_one_sub_cdf, sub_sub_cancel]

/-- The participation rate lies in the unit interval. -/
theorem probBelow_mem (D : ValueDistribution) (t : ℝ) : D.probBelow t ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (D.probAtLeast_le_one t), sub_le_self _ (D.probAtLeast_nonneg t)⟩

/-- Raising the cutoff weakly increases participation. -/
theorem monotone_probBelow (D : ValueDistribution) : Monotone D.probBelow :=
  fun _ _ h ↦ sub_le_sub_left (D.antitone_probAtLeast h) _

/-- Higher costs in first-order stochastic dominance reduce strict participation. -/
theorem probBelow_le_of_stochasticLE {D E : ValueDistribution}
    (h : StochasticLE (D : Measure ℝ) (E : Measure ℝ)) (t : ℝ) :
    E.probBelow t ≤ D.probBelow t :=
  sub_le_sub_left (probAtLeast_le_of_stochasticLE h t) _

/-- The comparisons at all strict cutoffs also recover stochastic dominance.
Approach each open upper ray by closed rays to retain the result at atoms. -/
theorem stochasticLE_iff_forall_probBelow_le {D E : ValueDistribution} :
    StochasticLE (D : Measure ℝ) (E : Measure ℝ) ↔ ∀ t, E.probBelow t ≤ D.probBelow t := by
  refine ⟨probBelow_le_of_stochasticLE, fun h ↦ stochasticLE_iff_forall_measure_Ioi_le.mpr ?_⟩
  intro t
  obtain ⟨a, ha, hat, ht⟩ := exists_seq_strictAnti_tendsto t
  have hm : Monotone fun n ↦ Ici (a n) := fun _ _ hmn ↦ Ici_subset_Ici.mpr (ha.antitone hmn)
  rw [← iUnion_Ici_eq_Ioi_of_lt_of_tendsto hat ht]
  refine le_of_tendsto_of_tendsto' (tendsto_measure_iUnion_atTop hm)
    (tendsto_measure_iUnion_atTop hm) fun n ↦ ?_
  have hi := h (a n)
  rw [probBelow, probBelow, sub_le_sub_iff_left] at hi
  rw [Function.comp_apply, Function.comp_apply,
    ← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  simpa only [probAtLeast, ← D.measureReal_eq_coe_coeFn, ← E.measureReal_eq_coe_coeFn,
    measureReal_def] using hi

/-- The probability of falling strictly below the cutoff is continuous for atomless types. -/
theorem continuous_probBelow (D : ValueDistribution) [NullSingletonClass (D : Measure ℝ)] :
    Continuous D.probBelow := by
  have he : D.probBelow = fun t ↦ ∫ _ in Iio t, (1 : ℝ) ∂(D : Measure ℝ) := by
    funext t
    rw [D.probBelow_eq_measure_Iio]
    simp
  rw [he, continuous_iff_continuousAt]
  intro t
  have h : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Iio (t + 1)) (D : Measure ℝ) :=
    (integrable_const _).integrableOn
  exact h.continuousOn_Iic_primitive_Iio.continuousAt (Iic_mem_nhds (by linarith))

/-- The complementary demand curve is also continuous for an atomless law. -/
theorem continuous_probAtLeast (D : ValueDistribution) [NullSingletonClass (D : Measure ℝ)] :
    Continuous D.probAtLeast := by
  have he : D.probAtLeast = fun t ↦ 1 - D.probBelow t := by
    funext t
    rw [probBelow, sub_sub_cancel]
  rw [he]
  exact continuous_const.sub D.continuous_probBelow

/-- If the fraction willing to enter at f is at least f, the consistent rate g
is at least f. This ordering needs neither continuity nor atomless costs. -/
theorem le_fixedPoint_of_le_probBelow {K : ℝ → ℝ} (D : ValueDistribution)
    (ha : AntitoneOn K (Icc 0 1)) {f g : ℝ} (hf : f ∈ Icc (0 : ℝ) 1)
    (hg : g ∈ Icc (0 : ℝ) 1) (h : f ≤ D.probBelow (K f)) (he : D.probBelow (K g) = g) :
    f ≤ g := by
  by_contra! hgf
  exact hgf.not_ge (h.trans ((D.monotone_probBelow (ha hg hf hgf.le)).trans he.le))

/-- A trial rate is within its absolute response discrepancy of any fixed point.
This statement does not require atomless costs or imply existence. -/
theorem abs_sub_le_residual {K : ℝ → ℝ} (D : ValueDistribution)
    (ha : AntitoneOn K (Icc 0 1)) {f g : ℝ} (hf : f ∈ Icc (0 : ℝ) 1)
    (hg : g ∈ Icc (0 : ℝ) 1) (he : D.probBelow (K g) = g) :
    |f - g| ≤ |D.probBelow (K f) - f| := by
  have hm : AntitoneOn (fun t ↦ D.probBelow (K t)) (Icc 0 1) :=
    fun _ hu _ hv huv ↦ D.monotone_probBelow (ha hu hv huv)
  exact hm.abs_sub_le_abs_residual_of_fixedPoint hf hg he

/-- A continuous, weakly decreasing benefit gives a unique participation rate
for an atomless cost distribution. No bound on the slope is needed. -/
theorem existsUnique_probBelow_fixedPoint {K : ℝ → ℝ} (D : ValueDistribution)
    [NullSingletonClass (D : Measure ℝ)]
    (hc : ContinuousOn K (Icc 0 1)) (ha : AntitoneOn K (Icc 0 1)) :
    ∃! f, f ∈ Icc (0 : ℝ) 1 ∧ D.probBelow (K f) = f := by
  obtain ⟨f, hf, he⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    (D.continuous_probBelow.comp_continuousOn hc) zero_le_one (fun _ _ ↦ D.probBelow_mem _)
  exact ⟨f, ⟨hf, he⟩, fun _ hg ↦ le_antisymm
    (D.le_fixedPoint_of_le_probBelow ha hg.1 hf hg.2.symm.le he)
    (D.le_fixedPoint_of_le_probBelow ha hf hg.1 he.symm.le hg.2)⟩

end MathEconLib.ValueDistribution
