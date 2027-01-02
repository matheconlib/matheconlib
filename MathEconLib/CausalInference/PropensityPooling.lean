/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.CausalInference.PotentialResponse
public import MathEconLib.Probability.FinDist.Map
public import MathEconLib.Probability.FinDist.ConditionalExpect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Exact finite confounding bias under covariate pooling

Sample a finite population type, then assign treatment with a type-dependent
propensity. The observed pooled arm contrast differs from the average potential
effect by two precise weighted covariance terms. Within a population cell with
constant propensity on its support, the contrast is unbiased. If the observed
covariate specifies the propensity, standardizing the cell contrasts recovers
the population effect, while pooling may not. This is a population-law result
under the stated assignment and overlap model, not a generic causal DAG theorem.
-/

@[expose] public noncomputable section

open MathEconLib.Probability BigOperators

namespace MathEconLib.CausalInference.PotentialResponse

variable {I G : Type*} [Fintype I]

/-- Conditional Bernoulli assignment with type-dependent propensity. -/
def propensityAssignment (d : FinDist I) (e : I → unitInterval) : FinDist (I × Bool) := by
  classical
  exact FinDist.finMixture d fun i ↦
    (FinDist.mixture (e i) (FinDist.pure true) (FinDist.pure false)).map (fun b ↦ (i, b))

/-- Expectation under the actual assignment experiment. -/
theorem expect_propensityAssignment (d : FinDist I) (e : I → unitInterval)
    (f : I × Bool → ℝ) :
    (propensityAssignment d e).expect f =
      d.expect (fun i ↦ (e i : ℝ) * f (i, true) + (1 - (e i : ℝ)) * f (i, false)) := by
  classical
  rw [propensityAssignment, FinDist.expect_finMixture]
  congr 1
  funext i
  rw [FinDist.expect_map, FinDist.expect_mixture, FinDist.expect_pure, FinDist.expect_pure]
  rfl

/-- Realized outcome reads only the selected arm. -/
def observedOutcome (Y : PotentialResponse Bool I ℝ) (z : I × Bool) : ℝ :=
  Y z.2 z.1

/-- Observed arm mean, with the native conditional fallback on null arms.
The identification theorem below requires positive mass in both arms. -/
def observedArmMean (d : FinDist I) (e : I → unitInterval)
    (Y : PotentialResponse Bool I ℝ) (b : Bool) : ℝ :=
  ((propensityAssignment d e).conditionalOnOrSelf {z | z.2 = b}).expect (observedOutcome Y)

/-- The actual treated arm has mass equal to the population average propensity. -/
theorem treated_mass (d : FinDist I) (e : I → unitInterval) :
    (propensityAssignment d e).probEvent {z | z.2 = true} = d.expect (fun i ↦ (e i : ℝ)) := by
  rw [FinDist.probEvent_eq_sum_ite]
  have h : (∑ z, if z ∈ ({z | z.2 = true} : Set (I × Bool)) then
      propensityAssignment d e z else 0) =
      (propensityAssignment d e).expect (fun z ↦ if z.2 = true then (1 : ℝ) else 0) := by
    simp only [FinDist.expect, smul_eq_mul, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero,
      FinDist.pmf_eq_coe]
  rw [h, expect_propensityAssignment]
  congr 1
  funext i
  simp

/-- The untreated arm has the complementary mass. -/
theorem control_mass (d : FinDist I) (e : I → unitInterval) :
    (propensityAssignment d e).probEvent {z | z.2 = false} =
      1 - d.expect (fun i ↦ (e i : ℝ)) := by
  rw [FinDist.probEvent_eq_sum_ite]
  have h : (∑ z, if z ∈ ({z | z.2 = false} : Set (I × Bool)) then
      propensityAssignment d e z else 0) =
      (propensityAssignment d e).expect (fun z ↦ if z.2 = false then (1 : ℝ) else 0) := by
    simp only [FinDist.expect, smul_eq_mul, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero,
      FinDist.pmf_eq_coe]
  have hconst := d.expect_const (1 : ℝ)
  calc
    _ = d.expect (fun i ↦ 1 - (e i : ℝ)) := by
      rw [h, expect_propensityAssignment]
      congr 1
      funext i
      simp
    _ = _ := by rw [d.expect_sub, hconst]

/-- Observed treated mean times actual arm mass is the propensity-weighted
treated potential mean. -/
theorem treated_weighted_mean (d : FinDist I) (e : I → unitInterval)
    (Y : PotentialResponse Bool I ℝ) :
    d.expect (fun i ↦ (e i : ℝ)) * observedArmMean d e Y true =
      d.expect (fun i ↦ (e i : ℝ) * Y true i) := by
  rw [← treated_mass d e, observedArmMean, ← smul_eq_mul,
    FinDist.probEvent_smul_expect_conditionalOnOrSelf, expect_propensityAssignment]
  congr 1
  funext i
  simp [observedOutcome]

/-- Observed control mean times actual arm mass is the complement-propensity-weighted
control potential mean. -/
theorem control_weighted_mean (d : FinDist I) (e : I → unitInterval)
    (Y : PotentialResponse Bool I ℝ) :
    (1 - d.expect (fun i ↦ (e i : ℝ))) * observedArmMean d e Y false =
      d.expect (fun i ↦ (1 - (e i : ℝ)) * Y false i) := by
  rw [← control_mass d e, observedArmMean, ← smul_eq_mul,
    FinDist.probEvent_smul_expect_conditionalOnOrSelf, expect_propensityAssignment]
  congr 1
  funext i
  simp [observedOutcome]

/-- A pooled observational treatment-minus-control contrast. -/
def armContrast (d : FinDist I) (e : I → unitInterval) (Y : PotentialResponse Bool I ℝ) : ℝ :=
  observedArmMean d e Y true - observedArmMean d e Y false

/-- Exact two-covariance confounding-bias decomposition with population overlap. -/
theorem contrast_bias (d : FinDist I) (e : I → unitInterval) (Y : PotentialResponse Bool I ℝ)
    (hp : 0 < d.expect (fun i ↦ (e i : ℝ))) (hq : d.expect (fun i ↦ (e i : ℝ)) < 1) :
    let p := d.expect (fun i ↦ (e i : ℝ))
    armContrast d e Y - d.expect (fun i ↦ Y true i - Y false i) =
      (d.expect (fun i ↦ (e i : ℝ) * Y true i) - p * d.expect (Y true)) / p +
      (d.expect (fun i ↦ (e i : ℝ) * Y false i) - p * d.expect (Y false)) / (1-p) := by
  dsimp only
  have h1 := treated_weighted_mean d e Y
  have h0 := control_weighted_mean d e Y
  have hr : d.expect (fun i ↦ (1 - (e i : ℝ)) * Y false i) =
      d.expect (Y false) - d.expect (fun i ↦ (e i : ℝ) * Y false i) := by
    rw [← d.expect_sub]
    congr 1
    funext i
    ring
  rw [hr] at h0
  rw [armContrast, d.expect_sub]
  field_simp [ne_of_gt hp, ne_of_gt (sub_pos.mpr hq)]
  nlinarith only [h1, h0,
    congrArg (fun x ↦ (1 - d.expect (fun i ↦ (e i : ℝ))) * x) h1,
    congrArg (fun x ↦ d.expect (fun i ↦ (e i : ℝ)) * x) h0]

private theorem expect_eq_of_pos (d : FinDist I) (f g : I → ℝ)
    (hf : ∀ i, 0 < d.pmf i → f i = g i) : d.expect f = d.expect g := by
  rw [FinDist.expect_eq_sum, FinDist.expect_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (d.nonneg i) with hz | hp
  · rw [← hz, zero_smul, zero_smul]
  · rw [hf i hp]

/-- Constant assignment propensity on the positive-mass support implies
identification of the average potential effect from that cell's arm contrast. -/
theorem contrast_eq_of_constant_propensity (d : FinDist I) (e : I → unitInterval)
    (Y : PotentialResponse Bool I ℝ) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1)
    (h : ∀ i, 0 < d.pmf i → (e i : ℝ) = c) :
    armContrast d e Y = d.expect (fun i ↦ Y true i - Y false i) := by
  have hp : d.expect (fun i ↦ (e i : ℝ)) = c :=
    (expect_eq_of_pos d _ (fun _ ↦ c) h).trans (d.expect_const c)
  have hprod (b : Bool) : d.expect (fun i ↦ (e i : ℝ) * Y b i) = c * d.expect (Y b) := by
    rw [expect_eq_of_pos d _ (fun i ↦ c * Y b i) (fun i hi ↦ by rw [h i hi])]
    change d.expect (c • Y b) = _
    exact d.expect_smul c (Y b)
  have hb := contrast_bias d e Y (hp ▸ hc0) (hp ▸ hc1)
  dsimp only at hb
  rw [hp, hprod true, hprod false, sub_self, sub_self, zero_div, zero_div, add_zero] at hb
  exact sub_eq_zero.mp hb

/-- Standardization from finite report cells: the population-weighted cell means
recover the population expectation, including zero-mass cells. -/
theorem weighted_cell_means [DecidableEq G] [Fintype G] (d : FinDist I) (g : I → G)
    (f : I → ℝ) :
    (∑ j, d.probEvent {i | g i = j} *
        (d.conditionalOnOrSelf {i | g i = j}).expect f) = d.expect f := by
  simp_rw [← smul_eq_mul, FinDist.probEvent_smul_expect_conditionalOnOrSelf]
  simp only [FinDist.expect, smul_eq_mul, Set.mem_ofPred_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_ite]

/-- With strictly interior propensity determined by the fine report, standardizing
observed cell contrasts recovers the population average treatment effect. Empty
cells are ignored exactly; the fallback means never receive positive weight. -/
theorem standardized_contrast [DecidableEq G] [Fintype G] (d : FinDist I) (g : I → G)
    (p : G → unitInterval) (Y : PotentialResponse Bool I ℝ)
    (hp0 : ∀ j, 0 < (p j : ℝ)) (hp1 : ∀ j, (p j : ℝ) < 1) :
    (∑ j, d.probEvent {i | g i = j} *
      armContrast (d.conditionalOnOrSelf {i | g i = j}) (p ∘ g) Y) =
      d.expect (fun i ↦ Y true i - Y false i) := by
  rw [← weighted_cell_means d g (fun i ↦ Y true i - Y false i)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz : d.probEvent {i | g i = j} = 0
  · rw [hz, zero_mul, zero_mul]
  · congr 1
    apply contrast_eq_of_constant_propensity _ _ _ (p j) (hp0 j) (hp1 j)
    intro i hi
    have hm := d.probEvent_mul_conditionalOnOrSelf_apply {i | g i = j} i
    have hj : g i = j := by
      by_contra hn
      have hpos := mul_pos (lt_of_le_of_ne (d.probEvent_nonneg {i | g i = j}) (Ne.symm hz)) hi
      simp only [Set.mem_ofPred_eq, hn, ite_false] at hm
      exact (ne_of_gt hpos) hm
    simp [hj]

/-- Full pooling preserves the standardized contrast precisely when the two
covariance bias terms cancel. The weighting law is the population law, not the
two distinct observed treatment-arm laws. -/
theorem pooling_preserves_iff [DecidableEq G] [Fintype G] (d : FinDist I) (g : I → G)
    (p : G → unitInterval) (Y : PotentialResponse Bool I ℝ)
    (hp0 : ∀ j, 0 < (p j : ℝ)) (hp1 : ∀ j, (p j : ℝ) < 1)
    (h0 : 0 < d.expect (fun i ↦ (p (g i) : ℝ)))
    (h1 : d.expect (fun i ↦ (p (g i) : ℝ)) < 1) :
    let q := d.expect (fun i ↦ (p (g i) : ℝ))
    armContrast d (p ∘ g) Y =
      ∑ j, d.probEvent {i | g i = j} *
        armContrast (d.conditionalOnOrSelf {i | g i = j}) (p ∘ g) Y ↔
      (d.expect (fun i ↦ (p (g i) : ℝ) * Y true i) - q * d.expect (Y true)) / q +
        (d.expect (fun i ↦ (p (g i) : ℝ) * Y false i) - q * d.expect (Y false)) / (1-q) = 0 := by
  have h := standardized_contrast d g p Y hp0 hp1
  have hb := contrast_bias d (p ∘ g) Y h0 h1
  dsimp only at h hb ⊢
  simp only [Function.comp_apply] at hb
  rw [h, ← hb, sub_eq_zero]

end MathEconLib.CausalInference.PotentialResponse

