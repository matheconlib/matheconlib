/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Econometrics.Identification.Linear
public import MathEconLib.Statistics.InferenceLimits
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# When must a confidence region be unbounded?

Five econometric designs in which every region with a uniform coverage guarantee over a rich class
of models is unbounded with probability at least `1 - α` at some law. All apply
`MathEconLib.Statistics.InferenceLimits`.

* **Difference-in-differences without parallel trends** (`did_isBounded_le`). The sampling law
  depends on the pretrend and on the sum of the effect and the posttreatment trend. If the
  posttreatment trend is unrestricted, the region is unbounded even when the pretrend is exactly
  zero. This is an instance of `linear_isBounded_le`, which covers any linear target that is not
  identified in a linear system with unrestricted coefficients.
* **Weak instruments** (`weakIV_isBounded_le`, `weakIV_unbounded_pos`). The data are estimated
  reduced-form and first-stage vectors with additive errors, whose joint density is continuous and
  does not depend on the parameters. Coverage of the slope at every nonzero first stage forces
  unbounded regions when the first stage is zero, and with positive probability at every first stage
  if the density is also positive everywhere and `α < 1`.
* **Sharp regression discontinuity** (`rd_isBounded_le`). Outcomes are an additive location
  function of the running variable plus an error. The location functions on the two sides of the
  cutoff are infinitely differentiable, without a bound on their derivatives. A steep change near
  the cutoff can mimic or hide any jump between them.
* **Average treatment effects** (`ate_isBounded_le`). With independent i.i.d. samples from the two
  arms of a randomized experiment and only finite means, a rare unit with an extreme outcome can
  account for any average effect.
* **Means** (`mean_isBounded_le`, `exists_lt_mean_error`). The same holds for the mean of an i.i.d.
  sample. No estimator of the mean has a uniform error bound over the laws with a finite mean.

The designs differ in why inference fails. Without parallel trends, different effects are exactly
observationally equivalent. With weak instruments, identification is lost at a point of the
parameter space. In the other three designs the target is point identified when the data can reveal
it: for the jump, when units fall arbitrarily close to the cutoff on both sides with positive
probability, for the average treatment effect, when both arms have observations, and for the mean,
when the sample is nonempty. It is still not continuous in the distance between laws.

In the last three designs, the region contains each fixed real number `m` with probability at least
`1 - α`. The probability is for one `m` at a time, so the region need not equal the whole line with
probability at least `1 - α`. Failure probabilities are outer probabilities, as explained in
`MathEconLib.Statistics.InferenceLimits`.

These results do not depend on how the region is built. They say that it must sometimes be
unbounded, not what shape it has. They concern coverage that holds uniformly over the stated class.
A restriction on the posttreatment trend, either directly or through the pretrend, a lower bound on
the first stage, a bound on the derivatives of the location functions, or a bound on the tails of
the outcomes changes the class and can remove the conclusion.

## References

The weak-instrument results follow Gleser and Hwang (1987) and Dufour (1997), cited in
`MathEconLib.Statistics.InferenceLimits`. The results on means are Corollaries 2 and 3 of
R. R. Bahadur and Leonard J. Savage (1956), "The Nonexistence of Certain Statistical Procedures in
Nonparametric Problems", *Annals of Mathematical Statistics* 27(4), 1115-1122,
[doi:10.1214/aoms/1177728077](https://doi.org/10.1214/aoms/1177728077), specialized to fixed sample
sizes, nonrandomized regions, and the class of all laws with a finite mean. The result on average
treatment effects uses the same contamination argument in one arm.

The regression discontinuity result is a variant of Corollary 3 of Marinho Bertanha and Marcelo J.
Moreira (2020), "Impossible Inference in Econometrics: Theory and Applications", *Journal of
Econometrics* 218(2), 247-270,
[doi:10.1016/j.jeconom.2020.04.016](https://doi.org/10.1016/j.jeconom.2020.04.016). Its testing
counterpart is Theorem 4.1 of Vishal Kamat (2018), "On Nonparametric Inference in the Regression
Discontinuity Design", *Econometric Theory* 34(3), 694-703,
[doi:10.1017/S0266466617000196](https://doi.org/10.1017/S0266466617000196): in finite samples, no
test of a given jump has power above its size. Both papers consider i.i.d. samples and classes of
joint laws of the running variable and the outcome. Here the joint law of the running variables and
errors is fixed, only the location functions vary, and they need not be bounded. Theorem 4.2 of
Kamat (2018) shows that bounds that are uniform over the class, including bounds on the derivatives,
allow a test with uniform asymptotic size control.

For restrictions that link the trends in difference-in-differences, see Ashesh Rambachan and
Jonathan Roth (2023), "A More Credible Approach to Parallel Trends", *Review of Economic Studies*
90(5), 2555-2591, [doi:10.1093/restud/rdad018](https://doi.org/10.1093/restud/rdad018).
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open MathEconLib.Identification MathEconLib.Statistics
open scoped ENNReal Topology

namespace MathEconLib.Examples.Econometrics.InferenceLimits

variable {X : Type*} [MeasurableSpace X]

/-! ### Partial identification -/

section Identification

variable {Model Obs T : Type*} [PseudoMetricSpace T] {M : Set Model} {O : Model → Obs}
  {target : Model → T} {law : Obs → Measure X} [∀ p, IsProbabilityMeasure (law p)]
  {C : X → Set T} {α : ℝ}

/-- If the law of the data depends on the model only through the observable, a region that covers
the target at every admissible model is bounded with probability at most `α` wherever the
identified set is unbounded. -/
theorem isBounded_le_of_identifiedSet
    (hC : ∀ m ∈ M, (law (O m)).real {x | target m ∉ C x} ≤ α) {p : Obs}
    (hS : ¬ Bornology.IsBounded (identifiedSet M O target p)) :
    (law p).real {x | Bornology.IsBounded (C x)} ≤ α := by
  refine measureReal_isBounded_le_of_not_isBounded hS fun t ht ↦ ?_
  obtain ⟨m, hm, rfl, rfl⟩ := mem_identifiedSet.mp ht
  exact hC m hm

/-- Under the same condition, the region has a smaller diameter than the identified set with
probability at most `2 * α`. -/
theorem ediam_lt_identifiedSet_le (hα : 0 ≤ α)
    (hC : ∀ m ∈ M, (law (O m)).real {x | target m ∉ C x} ≤ α) (p : Obs) :
    (law p).real {x | Metric.ediam (C x) < Metric.ediam (identifiedSet M O target p)} ≤
      2 * α := by
  refine measureReal_ediam_lt_ediam_le hα fun t ht ↦ ?_
  obtain ⟨m, hm, rfl, rfl⟩ := mem_identifiedSet.mp ht
  exact hC m hm

end Identification

section Linear

variable {B Y V : Type*} [AddCommGroup B] [Module ℝ B] [AddCommGroup Y] [Module ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {A : B →ₗ[ℝ] Y} {L : B →ₗ[ℝ] V}

/-- If a linear target is not identified, its identified set contains points arbitrarily far from
any given compatible value. -/
theorem exists_far_of_not_ker_le (h : ¬ A.ker ≤ L.ker) (b : B) (r : ℝ) :
    ∃ b', A b' = A b ∧ r ≤ dist (L b) (L b') := by
  obtain ⟨k, hk, hLk⟩ := IsConcreteLE.not_le_iff_exists.mp h
  have hpos : 0 < ‖L k‖ := norm_pos_iff.mpr hLk
  refine ⟨b + (r / ‖L k‖) • k, by simp [LinearMap.mem_ker.mp hk], ?_⟩
  rw [map_add, map_smul, dist_self_add_right, norm_smul, norm_div, norm_norm,
    div_mul_cancel₀ _ hpos.ne']
  exact le_abs_self r

variable {law : Y → Measure X} [∀ p, IsProbabilityMeasure (law p)]

/-- Let the coefficients be unrestricted and the law of the data depend only on the observable
`A b`. When the linear target `L b` is not identified, a region that covers it at every coefficient
is bounded with probability at most `α` at every coefficient. -/
theorem linear_isBounded_le (h : ¬ A.ker ≤ L.ker) {C : X → Set V} {α : ℝ}
    (hC : ∀ b, (law (A b)).real {x | L b ∉ C x} ≤ α) (b : B) :
    (law (A b)).real {x | Bornology.IsBounded (C x)} ≤ α := by
  refine isBounded_le_of_identifiedSet (M := univ) (O := A) (target := L) (fun m _ ↦ hC m)
    fun hb ↦ ?_
  obtain ⟨c, hc⟩ := Metric.isBounded_iff.mp hb
  obtain ⟨b', hb', hd⟩ := exists_far_of_not_ker_le h b (c + 1)
  linarith [hc (mem_identifiedSet.mpr ⟨b, mem_univ _, rfl, rfl⟩)
    (mem_identifiedSet.mpr ⟨b', mem_univ _, hb', rfl⟩)]

/-- Under the same conditions, for every estimator and every `r`, some coefficient with the same
observable gives an error of at least `r` with probability at least one half. -/
theorem linear_exists_half_le (h : ¬ A.ker ≤ L.ker) (f : X → V) (b : B) (r : ℝ) :
    ∃ b', A b' = A b ∧ 1 / 2 ≤ (law (A b')).real {x | r ≤ dist (f x) (L b')} := by
  obtain ⟨b', hb', hd⟩ := exists_far_of_not_ker_le h b (2 * r)
  have h2 := one_le_measureReal_half_dist_le_add (P := law (A b)) (Q := law (A b)) (d := 0)
    (fun _ _ ↦ (add_zero _).ge) f (L b) (L b')
  have hle (t : V) : (law (A b)).real {x | dist (L b) (L b') / 2 ≤ dist (f x) t} ≤
      (law (A b)).real {x | r ≤ dist (f x) t} :=
    measureReal_mono fun x (hx : _ ≤ _) ↦ show r ≤ _ by linarith
  by_cases hb : 1 / 2 ≤ (law (A b)).real {x | r ≤ dist (f x) (L b)}
  · exact ⟨b, rfl, hb⟩
  · exact ⟨b', hb', by rw [hb']; linarith [hle (L b), hle (L b')]⟩

/-- Difference-in-differences without parallel trends. The coefficients are the effect `τ`, the
differential trend `pre` before treatment, and the differential trend `post` that would have
occurred without treatment. The sampling law depends on `(pre, τ + post)`. If a region covers `τ`
whatever the two trends are, it is bounded with probability at most `α`, even when the pretrend is
exactly zero. The reason is that even exact observation of `(p, s)` leaves every `τ` compatible,
with `post = s - τ`. Linking `post` to `pre` is one way to restrict the effect. A direct bound
`|post| ≤ B` is another, since it restricts `τ` to `[s - B, s + B]`. -/
theorem did_isBounded_le {law : ℝ × ℝ → Measure X} [∀ p, IsProbabilityMeasure (law p)]
    {C : X → Set ℝ} {α : ℝ}
    (hC : ∀ τ pre post : ℝ, (law (pre, τ + post)).real {x | τ ∉ C x} ≤ α) (p : ℝ × ℝ) :
    (law p).real {x | Bornology.IsBounded (C x)} ≤ α := by
  let A : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun b := (b.2.1, b.1 + b.2.2)
      map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)
      map_smul' a b := by ext <;> simp [mul_add] }
  have hker : ¬ A.ker ≤ (LinearMap.fst ℝ ℝ (ℝ × ℝ)).ker := fun h ↦ by
    have hk : ((1, 0, -1) : ℝ × ℝ × ℝ) ∈ A.ker := by simp [LinearMap.mem_ker, A]
    simpa using LinearMap.mem_ker.mp (h hk)
  simpa [A] using linear_isBounded_le hker (C := C) (law := law) (fun b ↦ hC b.1 b.2.1 b.2.2)
    (0, p.1, p.2)

end Linear

/-! ### Weak instruments -/

section WeakInstruments

variable {ι : Type*} [Fintype ι]

/-- Joint law of the estimated reduced form and first stage when they are centered at `γ` and `π`
and their additive errors have joint density `f`, whatever `γ` and `π` are. There is one coordinate
per instrument. The errors may be correlated and need not be normal. -/
def estimateLaw (f : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞) (γ π : ι → ℝ) : Measure ((ι → ℝ) × (ι → ℝ)) :=
  volume.withDensity fun z ↦ f (z - (γ, π))

variable {f : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞}

/-- Moving the center preserves total probability. -/
theorem isProbabilityMeasure_estimateLaw (h1 : ∫⁻ z, f z = 1) (γ π : ι → ℝ) :
    IsProbabilityMeasure (estimateLaw f γ π) := by
  refine ⟨?_⟩
  rw [estimateLaw, withDensity_apply _ .univ, setLIntegral_univ, ← h1]
  have : (volume : Measure ((ι → ℝ) × (ι → ℝ))).IsAddRightInvariant :=
    inferInstanceAs ((volume.prod volume).IsAddRightInvariant)
  exact lintegral_sub_right_eq_self f (γ, π)

/-- With a continuous error density, the law of the estimates is setwise continuous in its
center. -/
theorem tendsto_estimateLaw (hf : Continuous f) (h1 : ∫⁻ z, f z = 1)
    {γ π : ℕ → ι → ℝ} {γ₀ π₀ : ι → ℝ} (hγ : Tendsto γ atTop (𝓝 γ₀)) (hπ : Tendsto π atTop (𝓝 π₀))
    {A : Set ((ι → ℝ) × (ι → ℝ))} (hA : MeasurableSet A) :
    Tendsto (fun n ↦ (estimateLaw f (γ n) (π n)).real A) atTop
      (𝓝 ((estimateLaw f γ₀ π₀).real A)) := by
  have := isProbabilityMeasure_estimateLaw h1
  simp only [estimateLaw] at this ⊢
  exact tendsto_measureReal_withDensity (g := fun n z ↦ f (z - (γ n, π n)))
    (g₀ := fun z ↦ f (z - (γ₀, π₀)))
    (fun n ↦ (hf.comp (continuous_id.sub continuous_const)).measurable)
    (hf.comp (continuous_id.sub continuous_const)).measurable
    (Eventually.of_forall fun z ↦
      (hf.tendsto _).comp (tendsto_const_nhds.sub (hγ.prodMk_nhds hπ))) hA

/-- Suppose a region covers the slope `β` at every nonzero first stage `π`, where the reduced form
is `β • π`. If the first stage is zero, the region is bounded with probability at most `α`, whatever
the reduced form `γ`. When `γ ≠ 0`, this limit cannot satisfy `γ = β • π` for any `β`, so it is not
a model in which `β` has a meaning, but the bound still holds there. -/
theorem weakIV_isBounded_le [Nonempty ι] (hf : Continuous f)
    (h1 : ∫⁻ z, f z = 1) {C : (ι → ℝ) × (ι → ℝ) → Set ℝ} {α : ℝ}
    (hC : ∀ (β : ℝ) (π : ι → ℝ), π ≠ 0 → (estimateLaw f (β • π) π).real {z | β ∉ C z} ≤ α)
    (γ : ι → ℝ) : (estimateLaw f γ 0).real {z | Bornology.IsBounded (C z)} ≤ α := by
  have := isProbabilityMeasure_estimateLaw h1
  have hs : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hp (n : ℕ) : ((n : ℝ) + 1) ≠ 0 := by positivity
  by_cases hγ : γ = 0
  · -- every slope is compatible with the zero reduced form
    subst hγ
    refine measureReal_isBounded_le_of_not_isBounded (S := univ)
      (NormedSpace.unbounded_univ ℝ ℝ) fun β _ ↦ ?_
    have hπ : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • (1 : ι → ℝ)) atTop (𝓝 0) := by
      simpa using hs.smul_const (1 : ι → ℝ)
    exact measureReal_notMem_le
      (fun A hA ↦ tendsto_estimateLaw hf h1 (by simpa using hπ.const_smul β) hπ hA)
      fun n ↦ hC β _ (smul_ne_zero (inv_ne_zero (hp n)) one_ne_zero)
  · -- the slope `n + 1` with first stage `γ / (n + 1)` keeps the reduced form at `γ`
    refine measureReal_isBounded_le (τ := fun n : ℕ ↦ (n : ℝ) + 1)
      (P := fun n ↦ estimateLaw f γ (((n : ℝ) + 1)⁻¹ • γ))
      (fun A hA ↦ tendsto_estimateLaw hf h1 tendsto_const_nhds
        (by simpa using hs.smul_const γ) hA) ?_ fun n ↦ ?_
    · rw [← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_norm_atTop_atTop.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    · simpa [smul_smul, hp n] using
        hC ((n : ℝ) + 1) (((n : ℝ) + 1)⁻¹ • γ) (smul_ne_zero (inv_ne_zero (hp n)) hγ)

/-- If the error density is also positive everywhere, the region is unbounded with positive
probability at every reduced form and first stage, however strong the instruments. The conclusion
gives a measurable event, so it does not rest on outer probability. -/
theorem weakIV_unbounded_pos [Nonempty ι] (hf : Continuous f)
    (hpos : ∀ z, f z ≠ 0) (h1 : ∫⁻ z, f z = 1) {C : (ι → ℝ) × (ι → ℝ) → Set ℝ} {α : ℝ}
    (hα : α < 1)
    (hC : ∀ (β : ℝ) (π : ι → ℝ), π ≠ 0 → (estimateLaw f (β • π) π).real {z | β ∉ C z} ≤ α)
    (γ π : ι → ℝ) : ∃ F ⊆ {z | ¬ Bornology.IsBounded (C z)},
      MeasurableSet F ∧ 0 < (estimateLaw f γ π).real F := by
  have := isProbabilityMeasure_estimateLaw h1
  refine exists_measurableSet_subset_compl_pos (P₀ := estimateLaw f 0 0) ?_ hα
    (weakIV_isBounded_le hf h1 hC 0)
  exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous'
    (hf.comp (continuous_id.sub continuous_const)).measurable.aemeasurable
    (Eventually.of_forall fun _ ↦ hpos _))

end WeakInstruments

/-! ### Regression discontinuity -/

section RegressionDiscontinuity

open scoped ContDiff

variable {ι : Type*} [Finite ι]

/-- The location function that equals `g₀` below the cutoff `c` and `g₁` from `c` on. -/
def cutoffRegression (c : ℝ) (g₀ g₁ : ℝ → ℝ) (x : ℝ) : ℝ := if x < c then g₀ x else g₁ x

/-- The sample of running variables and outcomes built from running variables and errors. -/
def rdSample (c : ℝ) (g₀ g₁ : ℝ → ℝ) (z : ι → ℝ × ℝ) (i : ι) : ℝ × ℝ :=
  ((z i).1, cutoffRegression c g₀ g₁ (z i).1 + (z i).2)

omit [Finite ι] in
theorem measurable_rdSample {c : ℝ} {g₀ g₁ : ℝ → ℝ} (h₀ : Measurable g₀) (h₁ : Measurable g₁) :
    Measurable (rdSample (ι := ι) c g₀ g₁) := by
  have : Measurable (cutoffRegression c g₀ g₁) :=
    Measurable.ite measurableSet_Iio h₀ h₁
  unfold rdSample
  fun_prop

/-- Changing `g₁` within a vanishing distance of the cutoff barely changes the law of the sample
when no unit is exactly at the cutoff. -/
theorem tendsto_map_rdSample {ρ : Measure (ι → ℝ × ℝ)} [IsProbabilityMeasure ρ] {c : ℝ}
    (hc : ∀ i, ρ {z | (z i).1 = c} = 0) {g₀ g₁ : ℝ → ℝ} {g : ℕ → ℝ → ℝ} (h₀ : Measurable g₀)
    (h₁ : Measurable g₁) (hg : ∀ n, Measurable (g n))
    (heq : ∀ (n : ℕ) (x : ℝ), 1 / ((n : ℝ) + 1) ≤ dist x c → g n x = g₁ x) {A : Set (ι → ℝ × ℝ)}
    (hA : MeasurableSet A) :
    Tendsto (fun n ↦ (ρ.map (rdSample c g₀ (g n))).real A) atTop
      (𝓝 ((ρ.map (rdSample c g₀ g₁)).real A)) := by
  have := Fintype.ofFinite ι
  let N (n : ℕ) (i : ι) : Set (ι → ℝ × ℝ) := {z | dist (z i).1 c < 1 / ((n : ℝ) + 1)}
  have hN n i : MeasurableSet (N n i) := measurableSet_lt (by fun_prop) measurable_const
  have hlim (i : ι) : Tendsto (fun n ↦ ρ.real (N n i)) atTop (𝓝 0) := by
    have hanti : Antitone fun n ↦ N n i := fun m n hmn z hz ↦
      lt_of_lt_of_le (show dist (z i).1 c < 1 / ((n : ℝ) + 1) from hz) (Nat.one_div_le_one_div hmn)
    have h := tendsto_measure_iInter_atTop (μ := ρ) (fun n ↦ (hN n i).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have h0 : ρ (⋂ n, N n i) = 0 := by
      refine measure_mono_null (fun z hz ↦ ?_) (hc i)
      refine dist_le_zero.mp (ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        fun n ↦ (mem_iInter.mp hz n).le)
    rw [h0] at h
    simpa [Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hm := measurable_rdSample (ι := ι) (c := c) h₀ h₁
  have hmn n := measurable_rdSample (ι := ι) (c := c) h₀ (hg n)
  refine tendsto_measureReal_of_le_add (δ := fun n ↦ ∑ i, ρ.real (N n i))
    (by simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hlim i) (fun n B hB ↦ ?_) hA
  rw [map_measureReal_apply hm hB, map_measureReal_apply (hmn n) hB]
  calc
    ρ.real (rdSample c g₀ g₁ ⁻¹' B) ≤ ρ.real (rdSample c g₀ (g n) ⁻¹' B ∪ ⋃ i, N n i) := by
      refine measureReal_mono fun z hz ↦ ?_
      by_cases hz' : z ∈ ⋃ i, N n i
      · exact .inr hz'
      · have h : rdSample c g₀ (g n) z = rdSample c g₀ g₁ z := by
          funext i
          have hi : 1 / ((n : ℝ) + 1) ≤ dist (z i).1 c :=
            not_lt.mp fun h ↦ hz' (mem_iUnion.mpr ⟨i, h⟩)
          simp only [rdSample, cutoffRegression, heq n _ hi]
        exact .inl (by simpa [mem_preimage, h] using hz)
    _ ≤ _ := (measureReal_union_le _ _).trans (by gcongr; exact measureReal_iUnion_fintype_le _)

variable {ρ : Measure (ι → ℝ × ℝ)} [IsProbabilityMeasure ρ] {c : ℝ} {C : (ι → ℝ × ℝ) → Set ℝ}
  {α : ℝ}

/-- Sharp regression discontinuity. The running variables and errors have a known joint law `ρ`, and
no running variable equals the cutoff `c` with positive probability. The errors need not be
independent or normal. Outcomes are the additive location function `g₀` below the cutoff, or `g₁`
from the cutoff on, plus the error. Suppose a region covers the jump `g₁ c - g₀ c` for all
infinitely differentiable `g₀` and `g₁`. Then for each fixed `m`, it misses `m` with probability at
most `α`, whatever the true jump. A steep change arbitrarily close to the cutoff moves the jump to
`m`, but few units are close enough to reveal it.

The jump in the location functions need not be the jump in the conditional mean of the outcome. If
both functions are zero and the error is `1` from the cutoff on and `0` below it, the first is zero
and the second is one. The two agree when the outcome is integrable and the conditional mean of the
error is continuous at the cutoff. -/
theorem rd_notMem_le (hc : ∀ i, ρ {z | (z i).1 = c} = 0)
    (hC : ∀ g₀ g₁ : ℝ → ℝ, ContDiff ℝ ∞ g₀ → ContDiff ℝ ∞ g₁ →
      (ρ.map (rdSample c g₀ g₁)).real {x | g₁ c - g₀ c ∉ C x} ≤ α)
    {g₀ g₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ g₀) (h₁ : ContDiff ℝ ∞ g₁) (m : ℝ) :
    (ρ.map (rdSample c g₀ g₁)).real {x | m ∉ C x} ≤ α := by
  let b (n : ℕ) : ContDiffBump c :=
    ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  let g (n : ℕ) (x : ℝ) : ℝ := g₁ x + (m - (g₁ c - g₀ c)) * b n x
  have hg n : ContDiff ℝ ∞ (g n) := h₁.add (contDiff_const.mul (b n).contDiff)
  refine measureReal_notMem_le (P := fun n ↦ ρ.map (rdSample c g₀ (g n)))
    (fun A hA ↦ tendsto_map_rdSample hc h₀.continuous.measurable h₁.continuous.measurable
      (fun n ↦ (hg n).continuous.measurable) (fun n x hx ↦ ?_) hA) fun n ↦ ?_
  · have h : b n x = 0 := (b n).zero_of_le_dist hx
    simp [g, h]
  · have hjump : g n c - g₀ c = m := by
      simp only [g, (b n).one_of_mem_closedBall (Metric.mem_closedBall_self (b n).rIn_pos.le)]
      ring
    simpa only [hjump] using hC g₀ (g n) h₀ (hg n)

/-- Hence the region is bounded with probability at most `α`, whatever the location functions. A
bound on their derivatives is one way to rule out the local perturbations used by the proof. -/
theorem rd_isBounded_le (hc : ∀ i, ρ {z | (z i).1 = c} = 0)
    (hC : ∀ g₀ g₁ : ℝ → ℝ, ContDiff ℝ ∞ g₀ → ContDiff ℝ ∞ g₁ →
      (ρ.map (rdSample c g₀ g₁)).real {x | g₁ c - g₀ c ∉ C x} ≤ α)
    {g₀ g₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ g₀) (h₁ : ContDiff ℝ ∞ g₁) :
    (ρ.map (rdSample c g₀ g₁)).real {x | Bornology.IsBounded (C x)} ≤ α :=
  measureReal_isBounded_le_of_not_isBounded (S := univ) (NormedSpace.unbounded_univ ℝ ℝ)
    fun m _ ↦ rd_notMem_le hc hC h₀ h₁ m

end RegressionDiscontinuity

/-! ### Means and average treatment effects -/

section Mean

variable {ι : Type*} [Fintype ι]

/-- If `Q` puts at least the mass `c • P` on every set, i.i.d. samples satisfy the same
comparison with `c` raised to the sample size. -/
theorem pow_smul_pi_le {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {c : ℝ≥0∞} (h : c • P ≤ Q) :
    c ^ Fintype.card ι • Measure.pi (fun _ : ι ↦ P) ≤ Measure.pi fun _ ↦ Q := by
  let ν : OuterMeasure (ι → ℝ) := .pi fun _ ↦ Q.toOuterMeasure
  -- on measurable sets the product of `Q` is the outer measure `ν`
  have hν : Measure.pi (fun _ : ι ↦ Q) = ν.toMeasure (Measure.pi_caratheodory fun _ ↦ Q) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [toMeasure_apply _ _ (.univ_pi hs)]
    refine le_antisymm (OuterMeasure.pi_pi_le _ _) ?_
    have : (Measure.pi fun _ : ι ↦ Q).toOuterMeasure ≤ ν :=
      OuterMeasure.le_pi.mpr fun t _ ↦ (Measure.pi_pi _ t).le
    simpa using this (univ.pi s)
  have hle : (c ^ Fintype.card ι • Measure.pi fun _ : ι ↦ P).toOuterMeasure ≤ ν := by
    refine OuterMeasure.le_pi.mpr fun s _ ↦ ?_
    calc
      c ^ Fintype.card ι * Measure.pi (fun _ ↦ P) (univ.pi s) = ∏ i, c * P (s i) := by
        rw [Measure.pi_pi, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ i, Q (s i) := Finset.prod_le_prod fun i _ ↦ h (s i)
  refine Measure.le_iff.mpr fun A hA ↦ ?_
  rw [hν, toMeasure_apply _ _ hA]
  exact hle A

/-- For any real `m`, some law with mean `m` gives i.i.d. samples almost the same law as `P`
does. It mixes `P` with a rare draw far out in the tail. -/
theorem exists_mean_eq_near (P : Measure ℝ) [IsProbabilityMeasure P] (hP : Integrable id P) (m : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ Integrable id Q ∧ ∫ y, y ∂Q = m ∧
      ENNReal.ofReal (1 - δ) • Measure.pi (fun _ : ι ↦ P) ≤ Measure.pi fun _ ↦ Q := by
  obtain ⟨ε, ⟨h0, h1⟩, hε⟩ : ∃ ε ∈ Ioo (0 : ℝ) 1, 1 - (1 - ε) ^ Fintype.card ι < δ := by
    have hc : Tendsto (fun ε : ℝ ↦ 1 - (1 - ε) ^ Fintype.card ι) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ ↦ 1 - (1 - ε) ^ Fintype.card ι := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 1 from Ioo_mem_nhdsGT one_pos).and
      (hc.eventually (gt_mem_nhds hδ))).exists
  let y := (m - (1 - ε) * ∫ x, x ∂P) / ε
  let Q := ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Measure.dirac y
  have hP' : Integrable (fun x : ℝ ↦ x) P := hP
  have hint₁ : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (1 - ε) • P) :=
    hP'.smul_measure ENNReal.ofReal_ne_top
  have hint₂ : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal ε • Measure.dirac y) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hQ : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    simp only [Q, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) h0.le]
    simp
  refine ⟨Q, hQ, hint₁.add_measure hint₂, ?_, fun A ↦ ?_⟩
  · rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0.le, smul_eq_mul,
      smul_eq_mul, mul_div_cancel₀ _ h0.ne']
    ring
  · refine le_trans ?_
      (pow_smul_pi_le (c := ENNReal.ofReal (1 - ε)) (Measure.le_add_right le_rfl) A)
    rw [smul_apply, smul_apply, ← ENNReal.ofReal_pow (by linarith)]
    gcongr
    linarith

/-- The multiplicative comparison implies the additive one. -/
theorem measureReal_le_add_of_smul_le {P Q : Measure X} [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ENNReal.ofReal (1 - δ) • P ≤ Q) (A : Set X) :
    P.real A ≤ Q.real A + δ := by
  have h' := ENNReal.toReal_mono (measure_ne_top _ _) (h A)
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def] at h'
  have h₁ : (1 - δ) * P.real A ≤ (ENNReal.ofReal (1 - δ)).toReal * P.real A := by
    rw [ENNReal.toReal_ofReal']
    gcongr
    exact le_max_left _ _
  nlinarith [measureReal_le_one (μ := P) (s := A)]

variable {C : (ι → ℝ) → Set ℝ} {α : ℝ}

/-- Bahadur and Savage: if a region computed from an i.i.d. sample covers the mean of every
law with a finite mean, then for each fixed real number `m` it misses `m` with probability at most
`α` under every such law, whatever its true mean. The bound is for one `m` at a time. -/
theorem mean_notMem_le
    (hC : ∀ P : Measure ℝ, IsProbabilityMeasure P → Integrable id P →
      (Measure.pi fun _ : ι ↦ P).real {x | ∫ y, y ∂P ∉ C x} ≤ α)
    (P : Measure ℝ) [IsProbabilityMeasure P] (hP : Integrable id P) (m : ℝ) :
    (Measure.pi fun _ : ι ↦ P).real {x | m ∉ C x} ≤ α := by
  choose Q hQ hint hmean hle using fun n : ℕ ↦
    exists_mean_eq_near (ι := ι) P hP m (δ := 1 / ((n : ℝ) + 1)) (by positivity)
  refine measureReal_notMem_le (fun A hA ↦ tendsto_measureReal_of_le_add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun n B _ ↦ measureReal_le_add_of_smul_le
      (by positivity) (hle n) B) hA) fun n ↦ ?_
  simpa only [hmean n] using hC (Q n) (hQ n) (hint n)

/-- Hence the region is bounded with probability at most `α` under every law with a finite mean. -/
theorem mean_isBounded_le
    (hC : ∀ P : Measure ℝ, IsProbabilityMeasure P → Integrable id P →
      (Measure.pi fun _ : ι ↦ P).real {x | ∫ y, y ∂P ∉ C x} ≤ α)
    (P : Measure ℝ) [IsProbabilityMeasure P] (hP : Integrable id P) :
    (Measure.pi fun _ : ι ↦ P).real {x | Bornology.IsBounded (C x)} ≤ α :=
  measureReal_isBounded_le_of_not_isBounded (S := univ) (NormedSpace.unbounded_univ ℝ ℝ)
    fun m _ ↦ mean_notMem_le hC P hP m

/-- A region that is always bounded, such as a t-interval, has no positive uniform coverage over the
laws with a finite mean: for every `α < 1`, it misses the mean with probability above `α` under some
law with a finite mean. -/
theorem exists_lt_mean_notMem (hb : ∀ x, Bornology.IsBounded (C x)) (hα : α < 1) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ Integrable id P ∧
      α < (Measure.pi fun _ : ι ↦ P).real {x | ∫ y, y ∂P ∉ C x} := by
  by_contra! H
  have h := mean_isBounded_le H (Measure.dirac 0) (integrable_dirac (by simp))
  simp only [hb, ofPred_true, probReal_univ] at h
  linarith

/-- No estimator of the mean has a uniform error bound: for every `r` and every `c < 1`, its
error exceeds `r` with probability above `c` under some law with a finite mean. -/
theorem exists_lt_mean_error (f : (ι → ℝ) → ℝ) {r c : ℝ} (hc : c < 1) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ Integrable id P ∧
      c < (Measure.pi fun _ : ι ↦ P).real {x | r < |f x - ∫ y, y ∂P|} := by
  simpa only [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm, not_le] using
    exists_lt_mean_notMem (C := fun x ↦ Metric.closedBall (f x) r)
      (fun _ ↦ Metric.isBounded_closedBall) hc

/-- A randomized experiment with independent i.i.d. samples, from `P₁` in the treated arm and from
`P₀` in the control arm. If a region covers the average treatment effect for all outcome laws with
finite means, then for each fixed `m` it misses `m` with probability at most `α`, whatever the true
effect. A rare treated unit with an extreme outcome can account for any effect. -/
theorem ate_notMem_le {κ : Type*} [Fintype κ] {C : (ι → ℝ) × (κ → ℝ) → Set ℝ}
    (hC : ∀ P₁ P₀ : Measure ℝ, IsProbabilityMeasure P₁ → IsProbabilityMeasure P₀ →
      Integrable id P₁ → Integrable id P₀ →
      ((Measure.pi fun _ : ι ↦ P₁).prod (Measure.pi fun _ : κ ↦ P₀)).real
        {x | ∫ y, y ∂P₁ - ∫ y, y ∂P₀ ∉ C x} ≤ α)
    (P₁ P₀ : Measure ℝ) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h₁ : Integrable id P₁) (h₀ : Integrable id P₀) (m : ℝ) :
    ((Measure.pi fun _ : ι ↦ P₁).prod (Measure.pi fun _ : κ ↦ P₀)).real {x | m ∉ C x} ≤ α := by
  choose Q hQ hint hmean hle using fun n : ℕ ↦
    exists_mean_eq_near (ι := ι) P₁ h₁ (m + ∫ y, y ∂P₀) (δ := 1 / ((n : ℝ) + 1)) (by positivity)
  refine measureReal_notMem_le
    (P := fun n ↦ (Measure.pi fun _ : ι ↦ Q n).prod (Measure.pi fun _ : κ ↦ P₀))
    (fun A hA ↦ tendsto_measureReal_of_le_add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun n B _ ↦ measureReal_le_add_of_smul_le (by positivity) ?_ B) hA) fun n ↦ ?_
  · rw [← Measure.prod_smul_left]
    exact Measure.prod_mono (hle n) le_rfl
  · simpa only [hmean n, add_sub_cancel_right] using hC (Q n) P₀ (hQ n) inferInstance (hint n) h₀

/-- Hence the region for the average treatment effect is bounded with probability at most `α`. -/
theorem ate_isBounded_le {κ : Type*} [Fintype κ] {C : (ι → ℝ) × (κ → ℝ) → Set ℝ}
    (hC : ∀ P₁ P₀ : Measure ℝ, IsProbabilityMeasure P₁ → IsProbabilityMeasure P₀ →
      Integrable id P₁ → Integrable id P₀ →
      ((Measure.pi fun _ : ι ↦ P₁).prod (Measure.pi fun _ : κ ↦ P₀)).real
        {x | ∫ y, y ∂P₁ - ∫ y, y ∂P₀ ∉ C x} ≤ α)
    (P₁ P₀ : Measure ℝ) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    (h₁ : Integrable id P₁) (h₀ : Integrable id P₀) :
    ((Measure.pi fun _ : ι ↦ P₁).prod (Measure.pi fun _ : κ ↦ P₀)).real
      {x | Bornology.IsBounded (C x)} ≤ α :=
  measureReal_isBounded_le_of_not_isBounded (S := univ) (NormedSpace.unbounded_univ ℝ ℝ)
    fun m _ ↦ ate_notMem_le hC P₁ P₀ h₁ h₀ m

end Mean

end MathEconLib.Examples.Econometrics.InferenceLimits
