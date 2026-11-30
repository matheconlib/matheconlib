/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalExpect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear demand with a binary instrument and bounded exclusion violations

A market is described by a finite law over states `ω`, a binary cost shifter `Z`, a price `P`,
and a quantity `Q`. The economist posits a linear structural demand equation
`Q = α + β * P + U` and uses the cost shifter to identify the demand slope `β`. Writing
`Δ X = E[X ∣ Z = 1] - E[X ∣ Z = 0]` for the instrument contrast, the structural equation implies
`Δ U = Δ Q - β * Δ P`. The exact mean exclusion restriction `Δ U = 0` and a nonzero first stage
`Δ P ≠ 0` therefore identify `β` as the Wald ratio `Δ Q / Δ P`.

This example relaxes exclusion to the bound `|Δ U| ≤ δ`. The resulting identified set of slopes
is the closed interval centred on the Wald ratio with half-width `δ / |Δ P|`. The set is sharp:
every slope in the interval is attained by an intercept and a residual that reproduce the
observed quantities and satisfy the bound. Since the residual is determined pointwise by the data
once `α` and `β` are fixed, sharpness does not depend on the choice of state space.

## Main definitions

* `BinaryInstrumentData`: A finite law with a binary instrument, a regressor (price), and an
  outcome (quantity), in which both instrument values occur with positive probability.
* `BinaryInstrumentData.contrast`: The instrument contrast `E[X ∣ Z = 1] - E[X ∣ Z = 0]`.
* `BinaryInstrumentData.IsLinearModel`: `Q = α + β * P + U` at every state.
* `BinaryInstrumentData.MeanExclusionWithin`: The mean structural residual differs across
  instrument groups by at most `δ`.
* `BinaryInstrumentData.identifiedSlopes`: Slopes compatible with the data and the bound.
* `BinaryInstrumentData.empirical`: The empirical law of a finite sample.

## Main statements

* `BinaryInstrumentData.mem_identifiedSlopes_iff`: `β` is identified exactly when
  `|Δ Q - β * Δ P| ≤ δ`.
* `BinaryInstrumentData.identifiedSlopes_eq_Icc`: With a nonzero first stage, the sharp identified
  set is `[Δ Q / Δ P - δ / |Δ P|, Δ Q / Δ P + δ / |Δ P|]`.
* `BinaryInstrumentData.identifiedSlopes_zero`: Exact exclusion point-identifies the Wald ratio.
* `BinaryInstrumentData.isLeast_zero_mem_identifiedSlopes`: The smallest bound admitting a zero
  slope is `|Δ Q|`, whatever the first stage.
* `BinaryInstrumentData.identifiedSlopes_eq_univ_of_firstStage_eq_zero` and
  `BinaryInstrumentData.identifiedSlopes_eq_empty_of_firstStage_eq_zero`: Without a first stage,
  the bound never identifies the slope; it is either uninformative or refuted by the data.
* `BinaryInstrumentData.meanExclusionWithin_iff_exists_directEffect`: The bound is equivalent to
  a direct effect `γ` of the instrument on demand with `|γ| ≤ δ` plus a residual satisfying exact
  mean exclusion, the support restriction of Conley, Hansen, and Rossi (2012).
* `BinaryInstrumentData.empirical_groupMean`: Under the empirical law, instrument-group means are
  sample group averages, so the identified-set formula gives the plug-in estimator.

The checked application in `BoundedExclusionExamples` uses a four-observation sample with
`Δ P = 1` and `Δ Q = -2`. Exact exclusion gives `β = -2`, a bound of `1` gives `[-3, -1]`, and a
bound of `2` gives `[-4, 0]`, which admits a zero slope.

## Scope

The instrument is binary and the model is linear with a constant slope, as in the issue that
motivated this example. Heterogeneous effects, covariates, continuous instruments, and inference
are not formalized. The bootstrap reported in `docs/BoundedExclusion.md` is a numerical
illustration computed outside Lean; the Lean development proves only that each resample's
endpoints are the identified-set formula applied to that resample's empirical law.

## References

Timothy G. Conley, Christian B. Hansen, and Peter E. Rossi (2012), *Plausibly Exogenous*,
*Review of Economics and Statistics* **94**(1), 260–272.
[DOI: 10.1162/REST_a_00139](https://doi.org/10.1162/REST_a_00139).
Section II, the support restriction `γ ∈ [-δ, δ]` on the direct effect of the instrument. This
example specializes it to a binary instrument and a population identified set; the union of
confidence intervals and the Bayesian approaches of the paper are not formalized.

Abraham Wald (1940), *The Fitting of Straight Lines if Both Variables are Subject to Error*,
*Annals of Mathematical Statistics* **11**(3), 284–300.
[DOI: 10.1214/aoms/1177731868](https://doi.org/10.1214/aoms/1177731868).
The grouping estimator, here the ratio of instrument contrasts.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics

/-- Population data for instrumental-variables estimation with a binary instrument: a finite law
over states with the observed instrument, endogenous regressor, and outcome at each state. In the
demand application the instrument is a cost shifter, the regressor is price, and the outcome is
quantity. Both instrument values occur with positive probability, so instrument-group means are
conditional expectations rather than conventional values on a null event. -/
structure BinaryInstrumentData (Ω : Type*) [Fintype Ω] where
  /-- The law of market states. -/
  law : FinDist Ω
  /-- The binary instrument, such as a cost shifter. -/
  instrument : Ω → Bool
  /-- The observed endogenous regressor, such as price. -/
  regressor : Ω → ℝ
  /-- The observed outcome, such as quantity demanded. -/
  outcome : Ω → ℝ
  /-- Each instrument value occurs with positive probability. -/
  probEvent_pos : ∀ z, 0 < law.probEvent {ω | instrument ω = z}

namespace BinaryInstrumentData

variable {Ω : Type*} [Fintype Ω] (D : BinaryInstrumentData Ω)

/-! ### Instrument-group means and contrasts -/

/-- The conditional mean `E[X ∣ Z = z]` of a variable in an instrument group. -/
noncomputable def groupMean (z : Bool) (X : Ω → ℝ) : ℝ :=
  (D.law.conditionalOn {ω | D.instrument ω = z} (D.probEvent_pos z)).expect X

/-- The instrument contrast `E[X ∣ Z = 1] - E[X ∣ Z = 0]`. -/
noncomputable def contrast (X : Ω → ℝ) : ℝ :=
  D.groupMean true X - D.groupMean false X

/-- The first stage `Δ P = E[P ∣ Z = 1] - E[P ∣ Z = 0]`. -/
noncomputable def firstStage : ℝ :=
  D.contrast D.regressor

/-- The reduced form `Δ Q = E[Q ∣ Z = 1] - E[Q ∣ Z = 0]`. -/
noncomputable def reducedForm : ℝ :=
  D.contrast D.outcome

/-- The Wald ratio `Δ Q / Δ P`. Lean's division is total; every theorem below that interprets this
ratio as a slope assumes a nonzero first stage. -/
noncomputable def waldRatio : ℝ :=
  D.reducedForm / D.firstStage

/-- Group means are affine: `E[a + b X + Y ∣ Z = z] = a + b E[X ∣ Z = z] + E[Y ∣ Z = z]`. -/
theorem groupMean_affine (z : Bool) (a b : ℝ) (X Y : Ω → ℝ) :
    D.groupMean z (fun ω ↦ a + b * X ω + Y ω) =
      a + b * D.groupMean z X + D.groupMean z Y := by
  unfold groupMean
  set d := D.law.conditionalOn {ω | D.instrument ω = z} (D.probEvent_pos z)
  simp only [FinDist.expect_eq_sum, smul_eq_mul]
  have hsplit : ∑ ω, d.pmf ω * (a + b * X ω + Y ω) =
      (∑ ω, d.pmf ω) * a + b * ∑ ω, d.pmf ω * X ω + ∑ ω, d.pmf ω * Y ω := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ ↦ by ring
  rw [hsplit, d.sum_one, one_mul]

/-- The contrast of an affine combination is the corresponding combination of contrasts; the
constant drops out. -/
theorem contrast_affine (a b : ℝ) (X Y : Ω → ℝ) :
    D.contrast (fun ω ↦ a + b * X ω + Y ω) = b * D.contrast X + D.contrast Y := by
  unfold contrast
  rw [D.groupMean_affine, D.groupMean_affine]
  ring

/-- The instrument indicator, equal to one when `Z = 1` and zero otherwise. -/
def instrumentIndicator (ω : Ω) : ℝ :=
  if D.instrument ω then 1 else 0

/-- The contrast of the instrument indicator is one. -/
theorem contrast_instrumentIndicator : D.contrast D.instrumentIndicator = 1 := by
  have htrue : D.groupMean true D.instrumentIndicator = 1 :=
    FinDist.expect_conditionalOn_of_forall_mem _ _ _ fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω
      simp [instrumentIndicator, hω]
  have hfalse : D.groupMean false D.instrumentIndicator = 0 :=
    FinDist.expect_conditionalOn_of_forall_mem _ _ _ fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω
      simp [instrumentIndicator, hω]
  rw [contrast, htrue, hfalse, sub_zero]

/-! ### The structural model and the identified set -/

/-- The intercept `α`, slope `β`, and structural residual `U` form a linear structural equation
for the data: `Q = α + β * P + U` at every state. In the demand application this is the demand
equation. -/
def IsLinearModel (α β : ℝ) (U : Ω → ℝ) : Prop :=
  ∀ ω, D.outcome ω = α + β * D.regressor ω + U ω

/-- The mean exclusion restriction holds up to `δ`: the mean structural residual differs across
instrument groups by at most `δ`. With `δ = 0` this is exact mean exclusion,
`E[U ∣ Z = 1] = E[U ∣ Z = 0]`. -/
def MeanExclusionWithin (δ : ℝ) (U : Ω → ℝ) : Prop :=
  |D.contrast U| ≤ δ

/-- The identified set of demand slopes under bound `δ`: the slopes `β` for which some intercept
and structural residual reproduce the observed quantities and satisfy the bounded mean exclusion
restriction. -/
def identifiedSlopes (δ : ℝ) : Set ℝ :=
  {β | ∃ α U, D.IsLinearModel α β U ∧ D.MeanExclusionWithin δ U}

/-- The structural equation determines the residual contrast: `Δ U = Δ Q - β * Δ P`. -/
theorem contrast_residual {α β : ℝ} {U : Ω → ℝ} (h : D.IsLinearModel α β U) :
    D.contrast U = D.reducedForm - β * D.firstStage := by
  have hU : U = fun ω ↦ -α + -β * D.regressor ω + D.outcome ω := by
    funext ω
    linarith [h ω]
  rw [hU, contrast_affine, reducedForm, firstStage]
  ring

/-- Exact mean exclusion and a nonzero first stage identify the slope as the Wald ratio. -/
theorem slope_eq_waldRatio {α β : ℝ} {U : Ω → ℝ} (h : D.IsLinearModel α β U)
    (hexcl : D.contrast U = 0) (hfirst : D.firstStage ≠ 0) :
    β = D.waldRatio := by
  rw [waldRatio, eq_div_iff hfirst]
  linarith [D.contrast_residual h]

/-- **Characterization of the identified set.** A slope is compatible with the data and the bound
exactly when `|Δ Q - β * Δ P| ≤ δ`. No first-stage condition is needed. -/
theorem mem_identifiedSlopes_iff {δ β : ℝ} :
    β ∈ D.identifiedSlopes δ ↔ |D.reducedForm - β * D.firstStage| ≤ δ := by
  constructor
  · rintro ⟨α, U, hlin, hexcl⟩
    rwa [MeanExclusionWithin, D.contrast_residual hlin] at hexcl
  · intro hβ
    have hlin : D.IsLinearModel 0 β (fun ω ↦ D.outcome ω - β * D.regressor ω) := fun ω ↦ by ring
    exact ⟨0, _, hlin, by rwa [MeanExclusionWithin, D.contrast_residual hlin]⟩

/-- **Sharp identified set under bounded exclusion.** With a nonzero first stage, the slopes
compatible with the data and the bound `δ` form the closed interval centred on the Wald ratio
with half-width `δ / |Δ P|`. A weaker first stage gives a wider interval. The interval is empty
when `δ < 0`. -/
theorem identifiedSlopes_eq_Icc {δ : ℝ} (hfirst : D.firstStage ≠ 0) :
    D.identifiedSlopes δ =
      Set.Icc (D.waldRatio - δ / |D.firstStage|) (D.waldRatio + δ / |D.firstStage|) := by
  ext β
  have habs : 0 < |D.firstStage| := abs_pos.mpr hfirst
  have hkey : D.reducedForm - β * D.firstStage = D.firstStage * (D.waldRatio - β) := by
    rw [waldRatio]
    field_simp
  rw [mem_identifiedSlopes_iff, Set.mem_Icc, hkey, abs_mul, mul_comm, ← le_div_iff₀ habs,
    abs_sub_le_iff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- With a positive first stage, the identified set is `[(Δ Q - δ) / Δ P, (Δ Q + δ) / Δ P]`. -/
theorem identifiedSlopes_eq_Icc_of_firstStage_pos {δ : ℝ} (hfirst : 0 < D.firstStage) :
    D.identifiedSlopes δ =
      Set.Icc ((D.reducedForm - δ) / D.firstStage) ((D.reducedForm + δ) / D.firstStage) := by
  rw [D.identifiedSlopes_eq_Icc hfirst.ne', abs_of_pos hfirst, waldRatio, sub_div, add_div]

/-- **Point identification under exact exclusion.** With `δ = 0` and a nonzero first stage, the
identified set is the Wald ratio alone. -/
theorem identifiedSlopes_zero (hfirst : D.firstStage ≠ 0) :
    D.identifiedSlopes 0 = {D.waldRatio} := by
  rw [D.identifiedSlopes_eq_Icc hfirst, zero_div, sub_zero, add_zero, Set.Icc_self]

/-- A larger bound admits more slopes. -/
theorem identifiedSlopes_mono {δ δ' : ℝ} (h : δ ≤ δ') :
    D.identifiedSlopes δ ⊆ D.identifiedSlopes δ' := fun _ hβ ↦
  D.mem_identifiedSlopes_iff.mpr ((D.mem_identifiedSlopes_iff.mp hβ).trans h)

/-- With a nonzero first stage and a nonnegative bound, the Wald ratio is always identified. -/
theorem waldRatio_mem_identifiedSlopes {δ : ℝ} (hfirst : D.firstStage ≠ 0) (hδ : 0 ≤ δ) :
    D.waldRatio ∈ D.identifiedSlopes δ := by
  exact D.identifiedSlopes_mono hδ (by rw [D.identifiedSlopes_zero hfirst]; exact rfl)

/-- The smallest exclusion bound admitting a proposed slope is its absolute residual contrast.
This result also applies when the first stage vanishes. -/
theorem isLeast_mem_identifiedSlopes (β : ℝ) :
    IsLeast {δ | β ∈ D.identifiedSlopes δ} |D.reducedForm - β * D.firstStage| :=
  ⟨D.mem_identifiedSlopes_iff.mpr le_rfl, fun _ hδ ↦ D.mem_identifiedSlopes_iff.mp hδ⟩

/-- Every compatible slope lies strictly below a cutoff exactly when the upper endpoint does.
A nonnegative bound and a nonzero first stage rule out a vacuous conclusion from an empty set. -/
theorem identifiedSlopes_subset_Iio_iff {δ c : ℝ} (hfirst : D.firstStage ≠ 0)
    (hδ : 0 ≤ δ) :
    D.identifiedSlopes δ ⊆ Set.Iio c ↔ D.waldRatio + δ / |D.firstStage| < c := by
  rw [D.identifiedSlopes_eq_Icc hfirst]
  constructor
  · intro h
    have hm : D.waldRatio + δ / |D.firstStage| ∈
        Set.Icc (D.waldRatio - δ / |D.firstStage|)
          (D.waldRatio + δ / |D.firstStage|) :=
      ⟨by linarith [div_nonneg hδ (abs_nonneg D.firstStage)], le_rfl⟩
    exact h hm
  · intro h β hβ
    exact lt_of_le_of_lt hβ.2 h

/-- Every compatible slope lies strictly above a cutoff exactly when the lower endpoint does. -/
theorem identifiedSlopes_subset_Ioi_iff {δ c : ℝ} (hfirst : D.firstStage ≠ 0)
    (hδ : 0 ≤ δ) :
    D.identifiedSlopes δ ⊆ Set.Ioi c ↔ c < D.waldRatio - δ / |D.firstStage| := by
  rw [D.identifiedSlopes_eq_Icc hfirst]
  constructor
  · intro h
    have hm : D.waldRatio - δ / |D.firstStage| ∈
        Set.Icc (D.waldRatio - δ / |D.firstStage|)
          (D.waldRatio + δ / |D.firstStage|) :=
      ⟨le_rfl, by linarith [div_nonneg hδ (abs_nonneg D.firstStage)]⟩
    exact h hm
  · intro h β hβ
    exact lt_of_lt_of_le h hβ.1

/-- A zero slope is compatible with the data exactly when the bound covers the reduced form. -/
theorem zero_mem_identifiedSlopes_iff {δ : ℝ} :
    (0 : ℝ) ∈ D.identifiedSlopes δ ↔ |D.reducedForm| ≤ δ := by
  rw [mem_identifiedSlopes_iff, zero_mul, sub_zero]

/-- **Breakdown point for a zero slope.** The smallest exclusion bound at which a zero demand
slope is compatible with the data is `|Δ Q|`. It depends on the reduced form but not on the first
stage. -/
theorem isLeast_zero_mem_identifiedSlopes :
    IsLeast {δ | (0 : ℝ) ∈ D.identifiedSlopes δ} |D.reducedForm| :=
  ⟨D.zero_mem_identifiedSlopes_iff.mpr le_rfl, fun _ hδ ↦ D.zero_mem_identifiedSlopes_iff.mp hδ⟩

/-- **Boundary case without a first stage.** If the instrument does not move prices and the bound
covers the reduced form, every slope is compatible with the data. -/
theorem identifiedSlopes_eq_univ_of_firstStage_eq_zero {δ : ℝ} (hfirst : D.firstStage = 0)
    (hδ : |D.reducedForm| ≤ δ) :
    D.identifiedSlopes δ = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ D.mem_identifiedSlopes_iff.mpr (by rwa [hfirst, mul_zero,
    sub_zero])

/-- **Boundary case without a first stage.** If the instrument does not move prices and the bound
is smaller than the reduced form, the data refute the model: no slope is compatible. -/
theorem identifiedSlopes_eq_empty_of_firstStage_eq_zero {δ : ℝ} (hfirst : D.firstStage = 0)
    (hδ : δ < |D.reducedForm|) :
    D.identifiedSlopes δ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hβ ↦ by
    rw [mem_identifiedSlopes_iff, hfirst, mul_zero, sub_zero] at hβ
    linarith

/-! ### A direct effect of the instrument -/

/-- **Bounded exclusion as a bounded direct effect.** A residual satisfies the bound `δ` exactly
when it decomposes as a direct effect `γ` of the instrument with `|γ| ≤ δ` plus a residual that
satisfies exact mean exclusion. This is the binary-instrument form of the support restriction
`γ ∈ [-δ, δ]` of Conley, Hansen, and Rossi (2012). -/
theorem meanExclusionWithin_iff_exists_directEffect {δ : ℝ} {U : Ω → ℝ} :
    D.MeanExclusionWithin δ U ↔
      ∃ γ ε, |γ| ≤ δ ∧ D.contrast ε = 0 ∧ ∀ ω, U ω = γ * D.instrumentIndicator ω + ε ω := by
  constructor
  · intro hU
    refine ⟨D.contrast U, fun ω ↦ 0 + -D.contrast U * D.instrumentIndicator ω + U ω, hU, ?_,
      fun ω ↦ by ring⟩
    rw [contrast_affine, contrast_instrumentIndicator]
    ring
  · rintro ⟨γ, ε, hγ, hε, hU⟩
    have hU' : U = fun ω ↦ 0 + γ * D.instrumentIndicator ω + ε ω := by
      funext ω
      rw [hU, zero_add]
    rwa [MeanExclusionWithin, hU', contrast_affine, contrast_instrumentIndicator, hε, mul_one,
      add_zero]

/-- With a nonzero first stage, the identified set is the set of Wald slopes `(Δ Q - γ) / Δ P`
obtained after removing a direct effect `γ` with `|γ| ≤ δ`. -/
theorem mem_identifiedSlopes_iff_exists_directEffect {δ β : ℝ} (hfirst : D.firstStage ≠ 0) :
    β ∈ D.identifiedSlopes δ ↔ ∃ γ, |γ| ≤ δ ∧ β = (D.reducedForm - γ) / D.firstStage := by
  rw [mem_identifiedSlopes_iff]
  constructor
  · intro hβ
    refine ⟨D.reducedForm - β * D.firstStage, hβ, ?_⟩
    field_simp
    ring
  · rintro ⟨γ, hγ, rfl⟩
    have hcancel : (D.reducedForm - γ) / D.firstStage * D.firstStage = D.reducedForm - γ :=
      div_mul_cancel₀ _ hfirst
    rwa [hcancel, sub_sub_cancel]

/-! ### Empirical laws and plug-in estimation -/

section Empirical

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The empirical law of a sample indexed by `ι`, recording each observation's instrument value,
regressor, and outcome. Both instrument values must occur in the sample; a bootstrap resample that
misses one has no plug-in estimate and is excluded. -/
noncomputable def empirical (z : ι → Bool) (p q : ι → ℝ) (hz : ∀ b, ∃ i, z i = b) :
    BinaryInstrumentData ι where
  law := FinDist.uniform
  instrument := z
  regressor := p
  outcome := q
  probEvent_pos b := by
    obtain ⟨i, hi⟩ := hz b
    rw [FinDist.probEvent_eq_sum_filter]
    exact Finset.sum_pos (fun j _ ↦ by
        rw [FinDist.uniform_apply]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Under the empirical law, an instrument-group mean is the sample average over that group. -/
theorem empirical_groupMean (z : ι → Bool) (p q : ι → ℝ) (hz : ∀ b, ∃ i, z i = b) (b : Bool)
    (X : ι → ℝ) :
    (empirical z p q hz).groupMean b X =
      ((Finset.univ.filter fun i ↦ z i = b).card : ℝ)⁻¹ *
        ∑ i ∈ Finset.univ.filter (fun i ↦ z i = b), X i := by
  exact FinDist.expect_conditionalOn_uniform (α := ι) {i | z i = b} _ X

end Empirical

end BinaryInstrumentData

/-! ### Joint uncertainty in the first stage and reduced form

A rectangular uncertainty region for the two population contrasts can be supplied externally.
The following set projects that region and the bounded exclusion restriction onto the slope.
It is a deterministic sensitivity result, not a claim about the statistical coverage of the
rectangle. In particular, it does not require the rectangle to exclude a zero first stage.
-/

namespace ContrastBox

/-- Slopes compatible with some pair of population contrasts in the supplied rectangle and
the bounded residual contrast. The radii `εP`, `εQ` and exclusion bound `δ` are separate
inputs; the set is defined by existence, without dividing by a first stage. -/
def compatibleSlopes (pHat qHat εP εQ δ : ℝ) : Set ℝ :=
  {β | ∃ p q : ℝ, |p - pHat| ≤ εP ∧ |q - qHat| ≤ εQ ∧ |q - β * p| ≤ δ}

/-- **Sharp division-free inversion of a contrast rectangle.** A slope is compatible precisely
when its residual at the centre of the rectangle can be absorbed by the exclusion bound and
the two contrast uncertainties. No relevance or first-stage sign assumption is required. -/
theorem mem_compatibleSlopes_iff {pHat qHat εP εQ δ β : ℝ}
    (hP : 0 ≤ εP) (hQ : 0 ≤ εQ) (hδ : 0 ≤ δ) :
    β ∈ compatibleSlopes pHat qHat εP εQ δ ↔
      |qHat - β * pHat| ≤ δ + εQ + |β| * εP := by
  change (∃ p q : ℝ, |p - pHat| ≤ εP ∧ |q - qHat| ≤ εQ ∧ |q - β * p| ≤ δ) ↔ _
  constructor
  · rintro ⟨p, q, hp, hq, he⟩
    have h₁ := abs_add_le (q - β * p) (-(q - qHat))
    rw [abs_neg] at h₁
    have h₂ := abs_add_le ((q - β * p) + -(q - qHat)) (β * (p - pHat))
    rw [abs_mul] at h₂
    rw [show qHat - β * pHat =
      (q - β * p) + -(q - qHat) + β * (p - pHat) by ring]
    linarith [mul_le_mul_of_nonneg_left hp (abs_nonneg β)]
  · intro h
    let r := δ + εQ + |β| * εP
    have hr : 0 ≤ r := add_nonneg (add_nonneg hδ hQ) (mul_nonneg (abs_nonneg β) hP)
    change |qHat - β * pHat| ≤ r at h
    rcases eq_or_lt_of_le hr with hzero | hpos
    · refine ⟨pHat, qHat, by simpa using hP, by simpa using hQ, ?_⟩
      linarith
    · let t := (qHat - β * pHat) / r
      let s : ℝ := if 0 ≤ β then 1 else -1
      have ht : |t| ≤ 1 := by
        change |(qHat - β * pHat) / r| ≤ 1
        rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
        exact h
      have hs : |s| = 1 := by
        by_cases hb : 0 ≤ β <;> simp [s, hb]
      have hβs : β * s = |β| := by
        by_cases hb : 0 ≤ β
        · simp [s, hb, abs_of_nonneg hb]
        · simp [s, hb, abs_of_neg (lt_of_not_ge hb)]
      have hrt : r * t = qHat - β * pHat := by
        change r * ((qHat - β * pHat) / r) = _
        rw [mul_comm r, div_mul_cancel₀ _ hpos.ne']
      refine ⟨pHat + s * (εP * t), qHat - εQ * t, ?_, ?_, ?_⟩
      · rw [show pHat + s * (εP * t) - pHat = s * (εP * t) by ring,
          abs_mul, hs, one_mul, abs_mul, abs_of_nonneg hP]
        simpa using mul_le_mul_of_nonneg_left ht hP
      · rw [show qHat - εQ * t - qHat = -(εQ * t) by ring,
          abs_neg, abs_mul, abs_of_nonneg hQ]
        simpa using mul_le_mul_of_nonneg_left ht hQ
      · have he : qHat - εQ * t - β * (pHat + s * (εP * t)) = δ * t := by
          calc
            _ = (qHat - β * pHat) - εQ * t - (β * s) * (εP * t) := by ring
            _ = δ * t := by
              rw [← hrt, hβs]
              dsimp [r]
              ring
        rw [he, abs_mul, abs_of_nonneg hδ]
        simpa using mul_le_mul_of_nonneg_left ht hδ

/-- Zero contrast uncertainty recovers the original identified set, including a zero first
stage. This is a compatibility theorem between the two specifications. -/
theorem compatibleSlopes_zero_radii {Ω : Type*} [Fintype Ω]
    (D : BinaryInstrumentData Ω) {δ : ℝ} (hδ : 0 ≤ δ) :
    compatibleSlopes D.firstStage D.reducedForm 0 0 δ = D.identifiedSlopes δ := by
  ext β
  rw [mem_compatibleSlopes_iff le_rfl le_rfl hδ, D.mem_identifiedSlopes_iff]
  simp

/-- If the population contrasts lie in the supplied rectangle, every population-compatible
slope lies in its projection. A statistical interpretation would additionally require a
coverage result for the rectangle, which is not assumed or proved here. -/
theorem identifiedSlopes_subset_compatibleSlopes {Ω : Type*} [Fintype Ω]
    (D : BinaryInstrumentData Ω) {pHat qHat εP εQ δ : ℝ}
    (hp : |D.firstStage - pHat| ≤ εP) (hq : |D.reducedForm - qHat| ≤ εQ) :
    D.identifiedSlopes δ ⊆ compatibleSlopes pHat qHat εP εQ δ := by
  intro β hβ
  exact ⟨D.firstStage, D.reducedForm, hp, hq, D.mem_identifiedSlopes_iff.mp hβ⟩

/-- With a first-stage rectangle crossing zero, the projection need not be an interval:
a reduced form of -2 and a first stage in [-1, 1] admit exactly the two closed rays
`β ≤ -2` or `2 ≤ β` under exact exclusion. -/
theorem weakFirstStage_example (β : ℝ) :
    β ∈ compatibleSlopes 0 (-2) 1 0 0 ↔ β ≤ -2 ∨ 2 ≤ β := by
  rw [mem_compatibleSlopes_iff (by norm_num) le_rfl le_rfl]
  have h : |(-2 : ℝ) - β * 0| = 2 := by norm_num
  rw [h]
  simp only [zero_add, mul_one]
  by_cases hb : 0 ≤ β
  · rw [abs_of_nonneg hb]
    constructor
    · exact Or.inr
    · rintro (h' | h') <;> linarith
  · rw [abs_of_neg (lt_of_not_ge hb)]
    constructor
    · intro h'
      exact Or.inl (by linarith)
    · rintro (h' | h') <;> linarith

/-- Admission of a zero slope depends only on the reduced-form uncertainty and exclusion
bound, regardless of the first-stage centre or radius. -/
theorem zero_mem_compatibleSlopes_iff {pHat qHat εP εQ δ : ℝ}
    (hP : 0 ≤ εP) (hQ : 0 ≤ εQ) (hδ : 0 ≤ δ) :
    (0 : ℝ) ∈ compatibleSlopes pHat qHat εP εQ δ ↔ |qHat| ≤ δ + εQ := by
  rw [mem_compatibleSlopes_iff hP hQ hδ]
  simp

end ContrastBox

/-! ### The checked application -/

namespace BoundedExclusionExamples

open BinaryInstrumentData

/-- A four-observation sample: two observations at each instrument value, with prices
`1, 3 | 2, 4` and quantities `5, 1 | 2, 0`. The group means of price are `2` and `3`, and those
of quantity are `3` and `1`. -/
noncomputable def sample : BinaryInstrumentData (Fin 4) :=
  empirical ![false, false, true, true] ![1, 3, 2, 4] ![5, 1, 2, 0]
    (fun b ↦ by cases b; exacts [⟨0, rfl⟩, ⟨2, rfl⟩])

/-- Each instrument group in the sample has two observations. -/
theorem card_group (b : Bool) :
    (Finset.univ.filter fun i : Fin 4 ↦ ![false, false, true, true] i = b).card = 2 := by
  cases b <;> decide

/-- The sample first stage is `Δ P = 1`. -/
theorem sample_firstStage : sample.firstStage = 1 := by
  simp only [firstStage, contrast, sample, empirical_groupMean, card_group, Finset.sum_filter,
    Fin.sum_univ_four]
  norm_num [empirical]

/-- The sample reduced form is `Δ Q = -2`. -/
theorem sample_reducedForm : sample.reducedForm = -2 := by
  simp only [reducedForm, contrast, sample, empirical_groupMean, card_group, Finset.sum_filter,
    Fin.sum_univ_four]
  norm_num [empirical]

/-- The sample Wald ratio is `-2`. -/
theorem sample_waldRatio : sample.waldRatio = -2 := by
  rw [waldRatio, sample_firstStage, sample_reducedForm, div_one]

/-- Applying `identifiedSlopes_eq_Icc` to the sample. -/
theorem sample_identifiedSlopes (δ : ℝ) :
    sample.identifiedSlopes δ = Set.Icc (-2 - δ) (-2 + δ) := by
  rw [sample.identifiedSlopes_eq_Icc (by rw [sample_firstStage]; norm_num), sample_waldRatio,
    sample_firstStage, abs_one, div_one]

/-- Exact exclusion point-identifies the slope `β = -2`. -/
theorem sample_identifiedSlopes_zero : sample.identifiedSlopes 0 = {-2} := by
  rw [sample.identifiedSlopes_zero (by rw [sample_firstStage]; norm_num), sample_waldRatio]

/-- A violation bound of `1` identifies the interval `[-3, -1]`. -/
theorem sample_identifiedSlopes_one : sample.identifiedSlopes 1 = Set.Icc (-3) (-1) := by
  rw [sample_identifiedSlopes]
  norm_num

/-- A violation bound of `2` identifies the interval `[-4, 0]`. -/
theorem sample_identifiedSlopes_two : sample.identifiedSlopes 2 = Set.Icc (-4) 0 := by
  rw [sample_identifiedSlopes]
  norm_num

/-- A bound of `2` admits a zero demand slope. -/
theorem zero_mem_sample_identifiedSlopes_two : (0 : ℝ) ∈ sample.identifiedSlopes 2 := by
  rw [sample.zero_mem_identifiedSlopes_iff, sample_reducedForm]
  norm_num

/-- A bound of `1` excludes a zero demand slope: the sign of the slope is identified. -/
theorem zero_notMem_sample_identifiedSlopes_one : (0 : ℝ) ∉ sample.identifiedSlopes 1 := by
  rw [sample.zero_mem_identifiedSlopes_iff, sample_reducedForm]
  norm_num

/-- Strictly negative demand slopes are guaranteed exactly below the breakdown bound of two. -/
theorem sample_all_slopes_negative_iff {δ : ℝ} (hδ : 0 ≤ δ) :
    sample.identifiedSlopes δ ⊆ Set.Iio 0 ↔ δ < 2 := by
  rw [sample.identifiedSlopes_subset_Iio_iff (by rw [sample_firstStage]; norm_num) hδ,
    sample_waldRatio, sample_firstStage, abs_one, div_one]
  constructor <;> intro h <;> linarith

/-- The smallest bound admitting a zero slope in the sample is `2`. -/
theorem sample_breakdown : IsLeast {δ | (0 : ℝ) ∈ sample.identifiedSlopes δ} 2 := by
  have h := sample.isLeast_zero_mem_identifiedSlopes
  rwa [sample_reducedForm, abs_neg, abs_two] at h

end BoundedExclusionExamples

end MathEconLib.Examples.Econometrics
