/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Regression adjustment with a weighting correction

Outcomes are observed in a source population, and their mean is wanted in a target population with
another distribution of covariates. Examples are a counterfactual mean for the treated, a mean with
missing outcomes, an effect carried to another site, and the untreated trend in difference in
differences. With a candidate regression `r` and a candidate weight `w`, use
```
A(r, w) = ∫ r dP + ∫ w(X) (Y - r(X)) dκ,
```
where `P` is the target law of the covariates and `κ` the source population. Let `m` be the true
regression in the source, and `Q` the law of the covariates `X` in the source. Suppose that the
residual is orthogonal to the candidate weight, `∫ w(X) (Y - m(X)) dκ = 0`, and that `Q` covers `P`
(overlap), with density ratio `ρ = dP/dQ`. Suppose also that `X` is almost everywhere measurable,
that `r` and `m` are integrable under `P`, that `w (m - r)` is integrable under `Q`, and that the
weighted residual is integrable under `κ`. Then
```
A(r, w) - ∫ m dP = ∫ (w - ρ) (m - r) dQ.
```
So the value is correct if the regression or the weight is correct at almost every covariate value
of the source, and otherwise the error is at most the product of the norms of the two errors. This
second property is what makes estimated regressions and weights usable at slow rates.

The question is usually about an outcome `Z` in the target, such as the untreated outcome of the
treated. If `m` is also the regression of `Z` in the target, then `∫ m dP` is the integral of `Z`,
and `augmentedMean_sub_integral` and the two theorems after it state the results for it. That the
two regressions agree is a causal assumption or one about missing data, such as conditional
independence or conditional parallel trends. The application has to defend it.

**Hypotheses.** The measures need not be probability measures. For two groups in one population,
both can be restrictions of the population law, and the density ratio is then the ratio of the
propensity scores. If each group has its own normalized law, the density ratio is multiplied by the
size of the source group over that of the target group. If the target has positive finite mass, as
the treated group does, `A(r, w)` is a total, and dividing it by that mass gives a mean, such as the
adjusted untreated mean among the treated. For the effect on the treated, subtract `A(r, w)` from
the observed total of the treated, and then divide the difference by their mass, once. The
regression enters only through the residual condition `∫ w(X) (Y - m(X)) ∂κ = 0`, which
`integral_smul_sub_eq_zero` derives from a conditional expectation. Weights may be negative. Overlap
is needed only for the product form: `augmentedMean_sub` holds without it, and
`augmentedMean_eq_of_restrict` needs it only where the regression may be wrong. With finitely many
covariate values, `augmentedMean_sub_eq_sum` gives the error as a sum, also without overlap. For any
other result here, `integral_map_eq_integral_of_condExp` replaces `∫ m dP` by the integral of `Z`.

**Sign.** The error is that of `A(r, w)`. The effect on the treated and difference in differences
subtract the adjusted value for the controls, so their error has the opposite sign. An adjusted
mean that enters with a plus sign, as with missing outcomes, keeps the sign.

**The identity behind it.** `add_integral_bilin_sub` needs no covariates and no target population.
It compares the candidates with any reference functions `m` and `w₀`, and the error has three terms:
```
∫ (w - w₀) (m - r) dκ + (t - t₀ - ∫ w₀ (r - m) dκ) + ∫ (w - w₀) (Y - m) dκ.
```
The second is zero if `w₀` represents the target functional, and the third is zero if the residual
is orthogonal to the error of the weight, `w - w₀`. Then only the product remains
(`add_integral_bilin_sub_of_orthogonal`). With `w₀ = 0` the identity gives the error without
overlap. Orthogonality to `w - w₀` is then orthogonality to the candidate weight `w`, and the second
term is `t - t₀`. The exact form covers other functionals with a representer, such as an average
derivative, and residual products, where the target term is zero. The form with defects covers a
representer that is only approximate, as with a regularized or sieve approximation.

`MathEconLib.Identification.augmented_sub_eq_of_comp_eq` is the algebraic counterpart. Use it
when the data are already moments. There the residual is that of a linear equation, `A h₀ - A h`, so
no orthogonality condition appears. Here the outcome also has noise, which the weight error must not
pick up.

## Main definitions

* `MathEconLib.Adjustment.augmentedMean`: the adjusted mean `A(r, w)`.

## Main statements

* `MathEconLib.Adjustment.add_integral_bilin_sub`: the mixed-bias identity with its two defects.
* `MathEconLib.Adjustment.add_integral_bilin_sub_of_orthogonal`: the identity without defects.
* `MathEconLib.Adjustment.augmentedMean_sub`: the error without overlap.
* `MathEconLib.Adjustment.augmentedMean_sub_eq_sum`: the same error over finitely many strata.
* `MathEconLib.Adjustment.augmentedMean_eq_sum`: no error if each stratum balances or has a correct
  regression.
* `MathEconLib.Adjustment.norm_augmentedMean_sub_sum_le`: the bound from the imbalances and from
  bounds on the regression errors.
* `MathEconLib.Adjustment.augmentedMean_sub_of_absolutelyContinuous`: the error under overlap, as an
  integral of a product.
* `MathEconLib.Adjustment.augmentedMean_eq`: double robustness. Which of the two is correct may
  differ across covariate values.
* `MathEconLib.Adjustment.eNorm_augmentedMean_sub_le`: the bound by a product of norms.
* `MathEconLib.Adjustment.augmentedMean_map_restrict`: two groups within one population.
* `MathEconLib.Adjustment.augmentedMean_sub_integral`: the error for the integral of an outcome in
  the target, without overlap.
* `MathEconLib.Adjustment.augmentedMean_sub_integral_of_absolutelyContinuous`: the same error under
  overlap, as an integral of a product.
* `MathEconLib.Adjustment.augmentedMean_eq_integral`: double robustness for the integral of an
  outcome in the target.

## References

* J. M. Robins, A. Rotnitzky, and L. P. Zhao (1994), "Estimation of Regression Coefficients When
  Some Regressors Are Not Always Observed", *Journal of the American Statistical Association*
  **89**(427), 846–866.
  [DOI: 10.1080/01621459.1994.10476818](https://doi.org/10.1080/01621459.1994.10476818)
* A. Rotnitzky, E. Smucler, and J. M. Robins (2021), "Characterization of Parameters with a Mixed
  Bias Property", *Biometrika* **108**(1), 231–238.
  [DOI: 10.1093/biomet/asaa054](https://doi.org/10.1093/biomet/asaa054)

## Tags

doubly robust, augmented inverse propensity weighting, density ratio, Riesz representer, mixed bias
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathEconLib.Adjustment

variable {Ω 𝒳 E F G : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {κ : Measure Ω}

/-- **Mixed-bias identity with defects.** Compare the corrected value at the candidates `r` and `w`
with its value at the reference functions `m` and `w₀`. Nothing is assumed about these functions
apart from integrability. The difference is the integral of the product of the two errors, plus a
defect of the representation of the target by `w₀`, plus a defect of the orthogonality of the
residual `Y - m` to the weight error. -/
theorem add_integral_bilin_sub (L : F →L[ℝ] E →L[ℝ] G) {w w₀ : Ω → F} {Y r m : Ω → E} (t t₀ : G)
    (hwY : Integrable (fun ω ↦ L (w ω) (Y ω - m ω)) κ)
    (hw₀Y : Integrable (fun ω ↦ L (w₀ ω) (Y ω - m ω)) κ)
    (hwr : Integrable (fun ω ↦ L (w ω) (r ω - m ω)) κ)
    (hw₀r : Integrable (fun ω ↦ L (w₀ ω) (r ω - m ω)) κ) :
    (t + ∫ ω, L (w ω) (Y ω - r ω) ∂κ) - (t₀ + ∫ ω, L (w₀ ω) (Y ω - m ω) ∂κ) =
      ∫ ω, L (w ω - w₀ ω) (m ω - r ω) ∂κ + (t - t₀ - ∫ ω, L (w₀ ω) (r ω - m ω) ∂κ) +
        ∫ ω, L (w ω - w₀ ω) (Y ω - m ω) ∂κ := by
  have h1 : ∫ ω, L (w ω) (Y ω - r ω) ∂κ =
      ∫ ω, L (w ω) (Y ω - m ω) ∂κ - ∫ ω, L (w ω) (r ω - m ω) ∂κ := by
    rw [← integral_sub hwY hwr]
    exact integral_congr_ae (.of_forall fun ω ↦ by simp)
  have h2 : ∫ ω, L (w ω - w₀ ω) (Y ω - m ω) ∂κ =
      ∫ ω, L (w ω) (Y ω - m ω) ∂κ - ∫ ω, L (w₀ ω) (Y ω - m ω) ∂κ := by
    rw [← integral_sub hwY hw₀Y]
    exact integral_congr_ae (.of_forall fun ω ↦ by simp)
  have h3 : ∫ ω, L (w ω - w₀ ω) (m ω - r ω) ∂κ =
      ∫ ω, L (w₀ ω) (r ω - m ω) ∂κ - ∫ ω, L (w ω) (r ω - m ω) ∂κ := by
    rw [← integral_sub hw₀r hwr]
    exact integral_congr_ae (.of_forall fun ω ↦ by simp; abel)
  rw [h1, h2, h3]
  abel

/-- **Mixed-bias identity.** Without defects, the error is the integral of the product of the two
errors. -/
theorem add_integral_bilin_sub_of_orthogonal (L : F →L[ℝ] E →L[ℝ] G) {w w₀ : Ω → F}
    {Y r m : Ω → E} {t t₀ : G}
    (residual : ∫ ω, L (w ω - w₀ ω) (Y ω - m ω) ∂κ = 0)
    (representer : t - t₀ = ∫ ω, L (w₀ ω) (r ω - m ω) ∂κ)
    (hwY : Integrable (fun ω ↦ L (w ω) (Y ω - m ω)) κ)
    (hw₀Y : Integrable (fun ω ↦ L (w₀ ω) (Y ω - m ω)) κ)
    (hwr : Integrable (fun ω ↦ L (w ω) (r ω - m ω)) κ)
    (hw₀r : Integrable (fun ω ↦ L (w₀ ω) (r ω - m ω)) κ) :
    (t + ∫ ω, L (w ω) (Y ω - r ω) ∂κ) - (t₀ + ∫ ω, L (w₀ ω) (Y ω - m ω) ∂κ) =
      ∫ ω, L (w ω - w₀ ω) (m ω - r ω) ∂κ := by
  rw [add_integral_bilin_sub L t t₀ hwY hw₀Y hwr hw₀r, residual, representer, sub_self, add_zero,
    add_zero]

variable [MeasurableSpace 𝒳] {P : Measure 𝒳} {X : Ω → 𝒳} {Y : Ω → E} {m r : 𝒳 → E} {w : 𝒳 → ℝ}

/-- The mean of the candidate regression `r` in the target, corrected by the weighted mean residual
in the source. Neither measure needs to have total mass one. -/
noncomputable def augmentedMean (P : Measure 𝒳) (κ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → E)
    (r : 𝒳 → E) (w : 𝒳 → ℝ) : E :=
  ∫ x, r x ∂P + ∫ ω, w (X ω) • (Y ω - r (X ω)) ∂κ

/-- The adjusted mean depends on the outcome only up to almost everywhere equality in the source.
This replaces an observed outcome by a potential outcome. -/
theorem augmentedMean_congr_ae {Y' : Ω → E} (h : Y =ᵐ[κ] Y') :
    augmentedMean P κ X Y r w = augmentedMean P κ X Y' r w := by
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [h] with ω hω
  rw [hω]

/-- The residual from a conditional expectation given the covariates is orthogonal to every function
of the covariates. -/
theorem integral_smul_sub_eq_zero [CompleteSpace E] [IsFiniteMeasure κ] (hX : Measurable X)
    (hY : Integrable Y κ)
    (hm : κ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[κ] fun ω ↦ m (X ω))
    (hw : AEStronglyMeasurable w (κ.map X))
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ) :
    ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0 := by
  have hle : MeasurableSpace.comap X inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hX.comap_le
  have hmi : Integrable (fun ω ↦ m (X ω)) κ := integrable_condExp.congr hm
  have hwX : AEStronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ w (X ω)) κ :=
    ⟨fun ω ↦ hw.mk w (X ω), hw.stronglyMeasurable_mk.comp_measurable (comap_measurable X),
      ae_of_ae_map hX.aemeasurable hw.ae_eq_mk⟩
  have hc := condExp_smul_of_aestronglyMeasurable_left (g := Y - fun ω ↦ m (X ω)) hwX hwY
    (hY.sub hmi)
  have hmm : κ[fun ω ↦ m (X ω) | MeasurableSpace.comap X inferInstance] =ᵐ[κ]
      fun ω ↦ m (X ω) :=
    (condExp_congr_ae hm.symm).trans ((condExp_condExp_of_le le_rfl hle).trans hm)
  have h0 : κ[Y - fun ω ↦ m (X ω) | MeasurableSpace.comap X inferInstance] =ᵐ[κ] 0 := by
    filter_upwards [condExp_sub hY hmi (MeasurableSpace.comap X inferInstance), hm, hmm]
      with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, sub_self, Pi.zero_apply]
  rw [← integral_condExp hle]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hc, h0] with ω h1 h2
  exact h1.trans (by rw [Pi.smul_apply', h2, Pi.zero_apply, smul_zero])

/-- The integral of the regression over the covariate law is the integral of the outcome. This is an
identity of Lean's integrals, which are zero for a function that is not integrable. It is a
statement about a mean only if `Y` is integrable and `κ` has mass one. -/
theorem integral_map_eq_integral_of_condExp [CompleteSpace E] [IsFiniteMeasure κ]
    (hX : Measurable X) (hm : κ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[κ] fun ω ↦ m (X ω))
    (hmX : AEStronglyMeasurable m (κ.map X)) :
    ∫ x, m x ∂κ.map X = ∫ ω, Y ω ∂κ := by
  rw [integral_map hX.aemeasurable hmX, ← integral_congr_ae hm, integral_condExp hX.comap_le]

/-- **Error without overlap.** The weight is arbitrary, and the target may have covariate values
that never occur in the source. This is the mixed-bias identity with reference weight zero, so the
defect of the representation is `∫ r ∂P - ∫ m ∂P`. -/
theorem augmentedMean_sub (residual : ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0)
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (hm : Integrable m P) (hr : Integrable r P)
    (hwr : Integrable (fun ω ↦ w (X ω) • (m (X ω) - r (X ω))) κ) :
    augmentedMean P κ X Y r w - ∫ x, m x ∂P =
      ∫ ω, w (X ω) • (m (X ω) - r (X ω)) ∂κ - ∫ x, (m x - r x) ∂P := by
  have key := add_integral_bilin_sub (κ := κ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (w := fun ω ↦ w (X ω)) (w₀ := 0) (Y := Y) (r := fun ω ↦ r (X ω)) (m := fun ω ↦ m (X ω))
    (∫ x, r x ∂P) (∫ x, m x ∂P) hwY (by simp)
    (hwr.neg.congr (.of_forall fun ω ↦ by simp [← smul_neg])) (by simp)
  simp only [ContinuousLinearMap.lsmul_apply, Pi.zero_apply, sub_zero, zero_smul, integral_zero,
    add_zero, residual] at key
  rw [augmentedMean, key, integral_sub hm hr]
  abel

/-- **Finitely many strata.** The error without overlap is a sum over strata, for any weight and any
regression. A stratum balances if the weighted source mass equals the target mass. A stratum that
only the target has contributes `P.real {x} • (r x - m x)`, whatever the weight. -/
theorem augmentedMean_sub_eq_sum [CompleteSpace E] [Fintype 𝒳] [MeasurableSingletonClass 𝒳]
    [IsFiniteMeasure P] [IsFiniteMeasure κ] (hX : AEMeasurable X κ)
    (residual : ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0)
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ) :
    augmentedMean P κ X Y r w - ∑ x, P.real {x} • m x =
      ∑ x, ((κ.map X).real {x} * w x - P.real {x}) • (m x - r x) := by
  have hi : Integrable (fun x ↦ w x • (m x - r x)) (κ.map X) := .of_finite
  have key := augmentedMean_sub (P := P) (r := r) residual hwY .of_finite .of_finite
    (hi.comp_aemeasurable hX)
  rw [← integral_map (f := fun x ↦ w x • (m x - r x)) hX hi.aestronglyMeasurable,
    integral_fintype .of_finite, integral_fintype hi, integral_fintype .of_finite] at key
  rw [key, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [sub_smul, mul_smul]

/-- **Double robustness over finitely many strata.** There is no error if, in each stratum, the
weighted source mass equals the target mass or the regression is correct. Overlap is not assumed. A
stratum that only the target has cannot balance, so there the condition asks for a correct
extrapolation. The condition is sufficient, and not necessary, because errors in different strata
can cancel. -/
theorem augmentedMean_eq_sum [CompleteSpace E] [Fintype 𝒳] [MeasurableSingletonClass 𝒳]
    [IsFiniteMeasure P] [IsFiniteMeasure κ] (hX : AEMeasurable X κ)
    (residual : ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0)
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (correct : ∀ x, (κ.map X).real {x} * w x = P.real {x} ∨ r x = m x) :
    augmentedMean P κ X Y r w = ∑ x, P.real {x} • m x := by
  rw [← sub_eq_zero, augmentedMean_sub_eq_sum hX residual hwY]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rcases correct x with h | h <;> simp [h]

/-- **Sensitivity bound over finitely many strata.** The error is at most the sum of the imbalances,
each multiplied by a bound on the regression error. The bound is needed only in the strata that do
not balance, and overlap is not assumed. -/
theorem norm_augmentedMean_sub_sum_le [CompleteSpace E] [Fintype 𝒳] [MeasurableSingletonClass 𝒳]
    [IsFiniteMeasure P] [IsFiniteMeasure κ] {B : 𝒳 → ℝ} (hX : AEMeasurable X κ)
    (residual : ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0)
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (bound : ∀ x, (κ.map X).real {x} * w x ≠ P.real {x} → ‖m x - r x‖ ≤ B x) :
    ‖augmentedMean P κ X Y r w - ∑ x, P.real {x} • m x‖ ≤
      ∑ x, |(κ.map X).real {x} * w x - P.real {x}| * B x := by
  rw [augmentedMean_sub_eq_sum hX residual hwY]
  refine norm_sum_le_of_le _ fun x _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  by_cases h : (κ.map X).real {x} * w x = P.real {x}
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (bound x h) (abs_nonneg _)

variable {ρ : 𝒳 → ℝ}

/-- **Error under overlap.** It is the integral of the product of the weight error and the
regression error. -/
theorem augmentedMean_sub_of_absolutelyContinuous [SigmaFinite P] [SigmaFinite (κ.map X)]
    (hX : AEMeasurable X κ) (overlap : P ≪ κ.map X)
    (density : (fun x ↦ (P.rnDeriv (κ.map X) x).toReal) =ᵐ[κ.map X] ρ)
    (residual : ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0)
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (hm : Integrable m P) (hr : Integrable r P)
    (hwr : Integrable (fun x ↦ w x • (m x - r x)) (κ.map X)) :
    augmentedMean P κ X Y r w - ∫ x, m x ∂P =
      ∫ x, (w x - ρ x) • (m x - r x) ∂κ.map X := by
  have hP : Integrable (fun x ↦ (P.rnDeriv (κ.map X) x).toReal • (m x - r x)) (κ.map X) :=
    (integrable_rnDeriv_smul_iff overlap).2 (hm.sub hr)
  rw [augmentedMean_sub residual hwY hm hr (hwr.comp_aemeasurable hX),
    ← integral_map (f := fun x ↦ w x • (m x - r x)) hX hwr.aestronglyMeasurable,
    ← integral_rnDeriv_smul overlap, ← integral_sub hwr hP]
  refine integral_congr_ae ?_
  filter_upwards [density] with x hx
  rw [← hx, sub_smul]

/-- **Double robustness.** At almost every covariate value, the weight or the regression is correct.
-/
theorem augmentedMean_eq [SigmaFinite P] [SigmaFinite (κ.map X)]
    (hX : AEMeasurable X κ) (overlap : P ≪ κ.map X)
    (density : (fun x ↦ (P.rnDeriv (κ.map X) x).toReal) =ᵐ[κ.map X] ρ)
    (residual : ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0)
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (hm : Integrable m P) (hr : Integrable r P)
    (correct : ∀ᵐ x ∂κ.map X, w x = ρ x ∨ r x = m x) :
    augmentedMean P κ X Y r w = ∫ x, m x ∂P := by
  have hP : Integrable (fun x ↦ (P.rnDeriv (κ.map X) x).toReal • (m x - r x)) (κ.map X) :=
    (integrable_rnDeriv_smul_iff overlap).2 (hm.sub hr)
  have hwr : Integrable (fun x ↦ w x • (m x - r x)) (κ.map X) := by
    refine hP.congr ?_
    filter_upwards [density, correct] with x hx h
    rcases h with h | h
    · rw [h, hx]
    · simp [h]
  rw [← sub_eq_zero, augmentedMean_sub_of_absolutelyContinuous hX overlap density residual hwY hm hr
    hwr]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [correct] with x h
  rcases h with h | h <;> simp [h]

/-- **Double robustness with partial overlap.** On `S` the regression is correct almost everywhere
under the target law (`regression`) and under the source law (`regression'`), and the target need
not be covered by the source. Neither premise implies the other. Off `S` the source covers the
target, and the weight is the density of the target law restricted to `Sᶜ`. At covariate values that
the source never has, `regression` is an assumption about extrapolation, and the source data cannot
support it. -/
theorem augmentedMean_eq_of_restrict [SigmaFinite P] [SigmaFinite (κ.map X)]
    (hX : AEMeasurable X κ) {S : Set 𝒳} (hS : MeasurableSet S)
    (regression : ∀ᵐ x ∂P, x ∈ S → r x = m x)
    (regression' : ∀ᵐ x ∂κ.map X, x ∈ S → r x = m x)
    (overlap : P.restrict Sᶜ ≪ κ.map X)
    (weight : ∀ᵐ x ∂κ.map X, x ∉ S → w x = ((P.restrict Sᶜ).rnDeriv (κ.map X) x).toReal)
    (residual : ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0)
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (hm : Integrable m P) (hr : Integrable r P) :
    augmentedMean P κ X Y r w = ∫ x, m x ∂P := by
  have key := augmentedMean_eq (Y := Y) hX overlap .rfl residual hwY hm.restrict hr.restrict (by
    filter_upwards [regression', weight] with x h1 h2
    by_cases hx : x ∈ S
    · exact .inr (h1 hx)
    · exact .inl (h2 hx))
  have hon : ∫ x in S, r x ∂P = ∫ x in S, m x ∂P := setIntegral_congr_ae hS regression
  rw [augmentedMean] at key ⊢
  rw [← integral_add_compl hS hr, ← integral_add_compl hS hm, hon, ← key]
  abel

/-- **Product bound.** The error is at most the product of the norms of the two errors, for any
conjugate exponents. -/
theorem eNorm_augmentedMean_sub_le [SigmaFinite P] [SigmaFinite (κ.map X)] (p q : ℝ≥0∞)
    [p.HolderTriple q 1]
    (hX : AEMeasurable X κ) (overlap : P ≪ κ.map X)
    (density : (fun x ↦ (P.rnDeriv (κ.map X) x).toReal) =ᵐ[κ.map X] ρ)
    (residual : ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0)
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (hm : Integrable m P) (hr : Integrable r P)
    (hw : AEStronglyMeasurable w (κ.map X))
    (hwr : Integrable (fun x ↦ w x • (m x - r x)) (κ.map X))
    (hmr : AEStronglyMeasurable (fun x ↦ m x - r x) (κ.map X)) :
    ‖augmentedMean P κ X Y r w - ∫ x, m x ∂P‖ₑ ≤
      eLpNorm (fun x ↦ w x - ρ x) p (κ.map X) * eLpNorm (fun x ↦ m x - r x) q (κ.map X) := by
  have hρ : AEStronglyMeasurable ρ (κ.map X) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable.congr density
  rw [augmentedMean_sub_of_absolutelyContinuous hX overlap density residual hwY hm hr hwr]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine (eLpNorm_one_eq_lintegral_eNorm ((hw.sub hρ).smul hmr)).symm.trans_le ?_
  exact eLpNorm_smul_le_mul_eLpNorm (hw.sub hρ) hmr

/-- **Two groups within one population.** With the source group `S` and the target group `T` of a
population `μ`, the adjusted mean is the mean of a single score under `μ`. Under the
double-robustness conditions, its value equals the target mean times the size of the target group.
-/
theorem augmentedMean_map_restrict (μ : Measure Ω) {S T : Set Ω} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hX : AEMeasurable X (μ.restrict T))
    (hr : Integrable r ((μ.restrict T).map X))
    (hwY : IntegrableOn (fun ω ↦ w (X ω) • (Y ω - r (X ω))) S μ) :
    augmentedMean ((μ.restrict T).map X) (μ.restrict S) X Y r w =
      ∫ ω, (T.indicator (fun ω ↦ r (X ω)) ω +
        S.indicator (fun ω ↦ w (X ω) • (Y ω - r (X ω))) ω) ∂μ := by
  have hrX : IntegrableOn (fun ω ↦ r (X ω)) T μ := hr.comp_aemeasurable hX
  rw [integral_add (hrX.integrable_indicator hT) (hwY.integrable_indicator hS),
    integral_indicator hT, integral_indicator hS, augmentedMean,
    integral_map hX hr.aestronglyMeasurable]

/-! ### The mean of an outcome in the target

The source gives the regression of the recorded outcome `Y`, and the question is about another
outcome `Z` in the target, such as an untreated outcome among the treated. The two populations may
be different sample spaces. The link between them is that one function `m` is the regression of both
outcomes on the covariates. That link is the assumption an application has to defend.

The algebra does not need `Z` to be integrable. The hypothesis is there for the meaning: without it,
Lean sets both the integral of `Z` and its conditional expectation to zero, and the statements would
say nothing about a mean. -/

section Target

variable {Ω' : Type*} [MeasurableSpace Ω'] [CompleteSpace E] {ν : Measure Ω'} [IsFiniteMeasure ν]
  [IsFiniteMeasure κ] {X' : Ω' → 𝒳} {Z : Ω' → E}

/-- **Error for a target outcome, without overlap.** The function `m` is the regression of the
recorded outcome in the source and of the wanted outcome in the target. The weight is arbitrary. At
covariate values that the source never has, the condition `source` says nothing about `m`, and the
error there is that of the extrapolation `r`. If `ν` does not have mass one, `∫ Z ∂ν` is a total. -/
theorem augmentedMean_sub_integral (hX' : Measurable X') (hX : Measurable X)
    (_hZ : Integrable Z ν) (hY : Integrable Y κ)
    (target : ν[Z | MeasurableSpace.comap X' inferInstance] =ᵐ[ν] fun ω ↦ m (X' ω))
    (source : κ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[κ] fun ω ↦ m (X ω))
    (hm : AEStronglyMeasurable m (ν.map X')) (hr : Integrable r (ν.map X'))
    (hw : AEStronglyMeasurable w (κ.map X))
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (hwr : Integrable (fun ω ↦ w (X ω) • (m (X ω) - r (X ω))) κ) :
    augmentedMean (ν.map X') κ X Y r w - ∫ ω, Z ω ∂ν =
      ∫ ω, w (X ω) • (m (X ω) - r (X ω)) ∂κ - ∫ x, (m x - r x) ∂ν.map X' := by
  rw [← integral_map_eq_integral_of_condExp hX' target hm]
  exact augmentedMean_sub (integral_smul_sub_eq_zero hX hY source hw hwY) hwY
    ((integrable_map_measure hm hX'.aemeasurable).2 (integrable_condExp.congr target)) hr hwr

/-- **Error for a target outcome, under overlap.** It is the integral of the product of the weight
error and the regression error. -/
theorem augmentedMean_sub_integral_of_absolutelyContinuous (hX' : Measurable X')
    (hX : Measurable X) (_hZ : Integrable Z ν) (hY : Integrable Y κ)
    (target : ν[Z | MeasurableSpace.comap X' inferInstance] =ᵐ[ν] fun ω ↦ m (X' ω))
    (source : κ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[κ] fun ω ↦ m (X ω))
    (overlap : ν.map X' ≪ κ.map X)
    (density : (fun x ↦ ((ν.map X').rnDeriv (κ.map X) x).toReal) =ᵐ[κ.map X] ρ)
    (hm : AEStronglyMeasurable m (ν.map X')) (hr : Integrable r (ν.map X'))
    (hw : AEStronglyMeasurable w (κ.map X))
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (hwr : Integrable (fun x ↦ w x • (m x - r x)) (κ.map X)) :
    augmentedMean (ν.map X') κ X Y r w - ∫ ω, Z ω ∂ν =
      ∫ x, (w x - ρ x) • (m x - r x) ∂κ.map X := by
  rw [← integral_map_eq_integral_of_condExp hX' target hm]
  exact augmentedMean_sub_of_absolutelyContinuous hX.aemeasurable overlap density
    (integral_smul_sub_eq_zero hX hY source hw hwY) hwY
    ((integrable_map_measure hm hX'.aemeasurable).2 (integrable_condExp.congr target)) hr hwr

/-- **Double robustness for a target outcome.** The adjusted value is the integral of the wanted
outcome if the weight or the regression is correct at almost every covariate value of the source. -/
theorem augmentedMean_eq_integral (hX' : Measurable X') (hX : Measurable X)
    (_hZ : Integrable Z ν) (hY : Integrable Y κ)
    (target : ν[Z | MeasurableSpace.comap X' inferInstance] =ᵐ[ν] fun ω ↦ m (X' ω))
    (source : κ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[κ] fun ω ↦ m (X ω))
    (overlap : ν.map X' ≪ κ.map X)
    (density : (fun x ↦ ((ν.map X').rnDeriv (κ.map X) x).toReal) =ᵐ[κ.map X] ρ)
    (hm : AEStronglyMeasurable m (ν.map X')) (hr : Integrable r (ν.map X'))
    (hw : AEStronglyMeasurable w (κ.map X))
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (correct : ∀ᵐ x ∂κ.map X, w x = ρ x ∨ r x = m x) :
    augmentedMean (ν.map X') κ X Y r w = ∫ ω, Z ω ∂ν := by
  rw [← integral_map_eq_integral_of_condExp hX' target hm]
  exact augmentedMean_eq hX.aemeasurable overlap density
    (integral_smul_sub_eq_zero hX hY source hw hwY) hwY
    ((integrable_map_measure hm hX'.aemeasurable).2 (integrable_condExp.congr target)) hr correct

end Target

end MathEconLib.Adjustment
