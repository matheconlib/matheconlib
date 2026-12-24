/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Martingale.Basic

import MathEconLib.ForMathlib.MeasureTheory.ConditionalCentering
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Equivalent martingale probabilities on a finite time interval

Let `S` be an adapted, finite-dimensional discounted price process on an arbitrary probability
space. No integrability under the reference law is assumed. Holdings for the increment from
`t` to `t + 1` are measurable at time `t`.

* `exists_equivalent_martingale_le_smul` constructs an equivalent martingale probability with
  bounded density. Testing for arbitrage with holdings of norm at most one suffices.
* `Martingale.ae_eq_zero_of_nonneg_sum_inner_sub` rules out arbitrage for all predictable
  holdings. It does not assume integrability or boundedness of the trading gains.
* `exists_equivalent_martingale_iff` combines these statements. The price process is frozen
  after the stated horizon. There is no restriction on its later values.

## References

* R. C. Dalang, A. Morton and W. Willinger (1990),
  [Equivalent martingale measures and no-arbitrage in stochastic securities market models](https://doi.org/10.1080/17442509008833613).
* Hans Föllmer and Alexander Schied (2004), [Stochastic Finance](https://doi.org/10.1515/9783110212075),
  section 5.2.
* Adapted from Raphael Coelho (2026), formal-mathfin, in particular the
  [local argument](https://github.com/formal-applied-math/formal-mathfin/blob/d7c8deb458c919c6bb7320b59455c94caaecd115/MathFin/Pricing/FTAP/NoArbitrageLocal.lean),
  [one-step martingale identities](https://github.com/formal-applied-math/formal-mathfin/blob/d7c8deb458c919c6bb7320b59455c94caaecd115/MathFin/Probability/Discrete/MartingaleTransform.lean),
  [freezing lemma](https://github.com/formal-applied-math/formal-mathfin/blob/d7c8deb458c919c6bb7320b59455c94caaecd115/MathFin/Probability/Martingales/MartingaleFrozen.lean),
  [backward pasting](https://github.com/formal-applied-math/formal-mathfin/blob/d7c8deb458c919c6bb7320b59455c94caaecd115/MathFin/Pricing/FTAP/DensityPasting.lean)
  and [finite-horizon construction](https://github.com/formal-applied-math/formal-mathfin/blob/d7c8deb458c919c6bb7320b59455c94caaecd115/MathFin/Pricing/FTAP/DalangMortonWillinger.lean).
  This formulation uses Mathlib's `Martingale` directly. Rescaling a single position
  allows the two directions to cover different classes of strategies.
-/

namespace MeasureTheory

open scoped InnerProductSpace ENNReal

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P Q : Measure Ω}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {𝓕 : Filtration ℕ m0} {S : ℕ → Ω → F} {T : ℕ}

/-- Rescaling each position by a positive measurable scalar preserves the sign of its gain.
One can therefore test the one-step implication using only unit-bounded positions. -/
theorem extend_unit_test {m : MeasurableSpace Ω} {X : Ω → F}
    (h : ∀ h : Ω → F, StronglyMeasurable[m] h → (∀ ω, ‖h ω‖ ≤ 1) →
      0 ≤ᵐ[P] (fun ω ↦ ⟪h ω, X ω⟫_ℝ) → (fun ω ↦ ⟪h ω, X ω⟫_ℝ) =ᵐ[P] 0)
    (θ : Ω → F) (hm : StronglyMeasurable[m] θ)
    (hn : 0 ≤ᵐ[P] (fun ω ↦ ⟪θ ω, X ω⟫_ℝ)) :
    (fun ω ↦ ⟪θ ω, X ω⟫_ℝ) =ᵐ[P] 0 := by
  let a : Ω → ℝ := fun ω ↦ (1 + ‖θ ω‖)⁻¹
  have ha (ω : Ω) : 0 < a ω := by unfold a; positivity
  have ham : StronglyMeasurable[m] a :=
    ((continuous_const.add continuous_norm).inv₀
      fun _ ↦ (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne').comp_stronglyMeasurable hm
  have he : (fun ω ↦ ⟪a ω • θ ω, X ω⟫_ℝ) =ᵐ[P] 0 := by
    apply h (fun ω ↦ a ω • θ ω) (ham.smul hm)
    · intro ω
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha ω)]
      exact (inv_mul_le_iff₀ (by positivity : 0 < 1 + ‖θ ω‖)).mpr (by linarith)
    · filter_upwards [hn] with ω hω
      change 0 ≤ ⟪a ω • θ ω, X ω⟫_ℝ
      rw [real_inner_smul_left]
      exact mul_nonneg (ha ω).le hω
  filter_upwards [he] with ω hω
  change ⟪a ω • θ ω, X ω⟫_ℝ = 0 at hω
  rw [real_inner_smul_left] at hω
  exact (mul_eq_zero.mp hω).resolve_left (ha ω).ne'

section Reverse

variable [CompleteSpace F] [IsFiniteMeasure Q]

/-- A measurable position facing a martingale increment cannot have a nonzero gain of
one sign. Only the rescaled position is used inside the integral. -/
theorem step_test (hM : Martingale S 𝓕 Q) (t : ℕ) (θ : Ω → F)
    (hm : StronglyMeasurable[𝓕 t] θ)
    (hn : 0 ≤ᵐ[Q] (fun ω ↦ ⟪θ ω, S (t + 1) ω - S t ω⟫_ℝ)) :
    (fun ω ↦ ⟪θ ω, S (t + 1) ω - S t ω⟫_ℝ) =ᵐ[Q] 0 := by
  refine extend_unit_test (X := S (t + 1) - S t) ?_ θ hm hn
  intro h hh hb hp
  have hint : Integrable (S (t + 1) - S t) Q := (hM.integrable _).sub (hM.integrable _)
  have hi : Integrable (fun ω ↦ ⟪h ω, (S (t + 1) - S t) ω⟫_ℝ) Q := by
    refine Integrable.mono' hint.norm
      (((hh.mono (𝓕.le t)).aestronglyMeasurable).inner hint.aestronglyMeasurable) ?_
    filter_upwards with ω
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb ω))
  apply (integral_eq_zero_iff_of_nonneg_ae hp hi).mp
  have he : Q[S (t + 1) - S t | 𝓕 t] =ᵐ[Q] 0 := by
    filter_upwards [condExp_sub (hM.integrable (t + 1)) (hM.integrable t) (𝓕 t),
      hM.2 t (t + 1) t.le_succ] with ω hsub hω
    rw [hsub, Pi.sub_apply, hω,
      condExp_of_stronglyMeasurable (𝓕.le t) (hM.1 t) (hM.integrable t), sub_self, Pi.zero_apply]
  rw [← integral_condExp (𝓕.le t)]
  apply integral_eq_zero_of_ae
  refine (condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hh hi hint).trans ?_
  filter_upwards [he] with ω hω
  simp [hω]

/-- **No arbitrage for predictable holdings under a martingale law.** Holdings at time
`t` may be unbounded. If the final sum is nonnegative, a negative wealth one step earlier
would identify a profitable one-period position on that event. Work backwards in time. -/
public theorem Martingale.ae_eq_zero_of_nonneg_sum_inner_sub (hM : Martingale S 𝓕 Q)
    (h : ℕ → Ω → F) (hh : ∀ t < T, StronglyMeasurable[𝓕 t] (h t))
    (hn : 0 ≤ᵐ[Q] (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ)) :
    (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) =ᵐ[Q] 0 := by
  induction T with
  | zero => exact ae_of_all _ fun ω ↦ by simp
  | succ n ih =>
    let V : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range n, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ
    have hv : StronglyMeasurable[𝓕 n] V := by
      refine Finset.stronglyMeasurable_fun_sum _ fun t ht ↦ ?_
      have htn := Finset.mem_range.mp ht
      exact ((hh t (by omega)).mono (𝓕.mono htn.le)).inner
        (((hM.1 (t + 1)).mono (𝓕.mono htn)).sub ((hM.1 t).mono (𝓕.mono htn.le)))
    let A := {ω | V ω < 0}
    have hA : MeasurableSet[𝓕 n] A := hv.measurable (measurableSet_Iio (a := (0 : ℝ)))
    simp only [Finset.sum_range_succ] at hn ⊢
    have hpos : 0 ≤ᵐ[Q] (fun ω ↦ ⟪A.indicator (h n) ω, S (n + 1) ω - S n ω⟫_ℝ) := by
      filter_upwards [hn] with ω hω
      change 0 ≤ V ω + ⟪h n ω, S (n + 1) ω - S n ω⟫_ℝ at hω
      by_cases ha : ω ∈ A
      · simp only [Set.indicator_of_mem ha, Pi.zero_apply]
        change V ω < 0 at ha
        linarith
      · simp [ha]
    have ha := step_test hM n _ ((hh n n.lt_succ_self).indicator hA) hpos
    have hprev : 0 ≤ᵐ[Q] V := by
      filter_upwards [hn, ha] with ω hω he
      change 0 ≤ V ω + ⟪h n ω, S (n + 1) ω - S n ω⟫_ℝ at hω
      change 0 ≤ V ω
      by_contra! hneg
      rw [Set.indicator_of_mem (show ω ∈ A from hneg), Pi.zero_apply] at he
      linarith
    have hz : V =ᵐ[Q] 0 := ih (fun t ht ↦ hh t (by omega)) hprev
    have hlast : 0 ≤ᵐ[Q] (fun ω ↦ ⟪h n ω, S (n + 1) ω - S n ω⟫_ℝ) := by
      filter_upwards [hn, hz] with ω hω he
      change 0 ≤ V ω + ⟪h n ω, S (n + 1) ω - S n ω⟫_ℝ at hω
      simpa [he] using hω
    filter_upwards [hz, step_test hM n _ (hh n n.lt_succ_self) hlast] with ω he hs
    change V ω + _ = _
    rw [he, hs, Pi.zero_apply, add_zero]

end Reverse


section Forward

variable [CompleteSpace F]

/-- **The one-step form on `ℕ`.** A process that is adapted and integrable up to `T` and satisfies
the one-step martingale identity `S t = E[S (t+1) | 𝓕 t]` for `t < T` is a martingale once frozen
at `T`. -/
theorem martingale_min_of_condExp_succ [IsFiniteMeasure P]
    (hadapt : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hint : ∀ t ≤ T, Integrable (S t) P) (hmart : ∀ t < T, S t =ᵐ[P] P[S (t + 1) | 𝓕 t]) :
    Martingale (fun n ↦ S (min n T)) 𝓕 P := by
  refine martingale_of_condExp_sub_eq_zero_nat
    (fun n ↦ (hadapt _ (min_le_right _ _)).mono (𝓕.mono (min_le_left _ _)))
    (fun n ↦ hint _ (min_le_right _ _)) fun n ↦ ?_
  rcases lt_or_ge n T with hn | hn
  · rw [min_eq_left hn.le, min_eq_left (Nat.succ_le_of_lt hn)]
    filter_upwards [condExp_sub (hint (n + 1) hn) (hint n hn.le) (𝓕 n), hmart n hn]
      with ω h_sub h_mart
    rw [Pi.zero_apply, h_sub, Pi.sub_apply,
      condExp_of_stronglyMeasurable (𝓕.le n) (hadapt n hn.le) (hint n hn.le), ← h_mart, sub_self]
  · simp [min_eq_right hn, min_eq_right (hn.trans n.le_succ)]


/-- **Bounded-instrument equations for period `t` under `ν`**: an `𝓕 (t+1)`-measurable weight `Z`
valued in `[0, 1]`, `ν`-almost surely positive, with `∫ g • (Z • (S (t+1) − S t)) dν = 0` for
every bounded `𝓕 t`-measurable instrument `g`. The structure does not include integrability of
the increment. When the prices are integrable under `ν`, the equations say that the increment has
zero conditional mean given `𝓕 t` under the measure weighted by `Z`. Without integrability they
can hold because the integral of a nonintegrable function is zero by convention. The construction
below first makes the prices integrable. The weights are not normalized. Normalization comes once,
after pasting. -/
structure IsOnePeriodDensity (𝓕 : Filtration ℕ m0) (ν : Measure Ω) (S : ℕ → Ω → F) (t : ℕ)
    (Z : Ω → ℝ) : Prop where
  meas : StronglyMeasurable[𝓕 (t + 1)] Z
  mem_Icc : ∀ ω, Z ω ∈ Set.Icc (0 : ℝ) 1
  pos : ∀ᵐ ω ∂ν, 0 < Z ω
  fair : ∀ g : Ω → ℝ, StronglyMeasurable[𝓕 t] g → (∃ K, ∀ ω, |g ω| ≤ K) →
    ∫ ω, g ω • (Z ω • (S (t + 1) ω - S t ω)) ∂ν = 0

omit [CompleteSpace F] in
/-- **Backward induction on the horizon.** Let `P` be a finite measure and suppose that for every
period `t < N` and every finite measure `ν ≤ P` with `P ≪ ν` there is a one-period density for
`t` under `ν`. Then for every `k ≤ N` there is a measure `ν ≤ P`, with `P ≪ ν`, under which the
last `k` increments `S (s+1) − S s` are fair against every bounded `𝓕 s`-measurable position. Each
step weights `ν` by the density of the period before the last `k`. -/
theorem exists_measure_fair_increments {P : Measure Ω} [IsFiniteMeasure P] {N : ℕ}
    (hZ : ∀ t < N, ∀ ν : Measure Ω, IsFiniteMeasure ν → ν ≤ P → P ≪ ν →
      ∃ Z, IsOnePeriodDensity 𝓕 ν S t Z) (k : ℕ) (hk : k ≤ N) :
    ∃ ν : Measure Ω, ν ≤ P ∧ P ≪ ν ∧ ∀ s, N - k ≤ s → s < N → ∀ g : Ω → ℝ,
      StronglyMeasurable[𝓕 s] g → (∃ K, ∀ ω, |g ω| ≤ K) →
        ∫ ω, g ω • (S (s + 1) ω - S s ω) ∂ν = 0 := by
  induction k with
  | zero => exact ⟨P, le_rfl, Measure.AbsolutelyContinuous.rfl, fun s h1 h2 ↦ absurd h2 (by omega)⟩
  | succ k ih =>
    obtain ⟨ν, hνP, hPν, hν⟩ := ih (by omega)
    obtain ⟨t, ht⟩ : ∃ t, N = t + k + 1 := ⟨N - (k + 1), by omega⟩
    have : IsFiniteMeasure ν := isFiniteMeasure_of_le P hνP
    obtain ⟨Z, hZm, hZ01, hZpos, hZfair⟩ := hZ t (by omega) ν inferInstance hνP hPν
    have hZm0 : Measurable Z := hZm.measurable.mono (𝓕.le (t + 1)) le_rfl
    refine ⟨ν.withDensity fun ω ↦ ENNReal.ofReal (Z ω), ?_, ?_, fun s hs1 hs2 g hg hgb ↦ ?_⟩
    · exact (withDensity_mono (ae_of_all _ fun ω ↦ ENNReal.ofReal_le_one.2 (hZ01 ω).2)).trans
        (withDensity_one ▸ hνP)
    · exact hPν.trans (withDensity_absolutelyContinuous' hZm0.ennreal_ofReal.aemeasurable
        (hZpos.mono fun ω h ↦ (ENNReal.ofReal_pos.2 h).ne'))
    · rw [integral_withDensity_eq_integral_toReal_smul hZm0.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hZ01 _).1]
      obtain ⟨K, hK⟩ := hgb
      rcases eq_or_lt_of_le (show t ≤ s by omega) with rfl | hst
      · exact (integral_congr_ae (ae_of_all _ fun ω ↦ smul_comm _ _ _)).trans
          (hZfair g hg ⟨K, hK⟩)
      · simpa [mul_smul] using hν s (by omega) hs2 (Z * g) ((hZm.mono (𝓕.mono hst)).mul hg)
          ⟨K, fun ω ↦ by
            rw [Pi.mul_apply, abs_mul, abs_of_nonneg (hZ01 ω).1]
            exact (mul_le_of_le_one_left (abs_nonneg _) (hZ01 ω).2).trans (hK ω)⟩

variable {N : ℕ}

/-- **Normalising once, at the end.** If a finite measure `ν`, equivalent to the probability
measure `P`, makes `S` integrable and every increment `S (s+1) − S s`, `s < N`, fair against every
bounded `𝓕 s`-measurable position, then `ν` normalised to total mass one is an equivalent martingale
measure for `S` up to the horizon `N`, with density at most `1 / ν Ω` with respect to `P` when
`ν ≤ P`. -/
theorem normalize_fair_measure [IsProbabilityMeasure P] {ν : Measure Ω} [IsFiniteMeasure ν]
    (hνP : ν ≤ P) (hPν : P ≪ ν) (hS : ∀ t ≤ N, StronglyMeasurable[𝓕 t] (S t))
    (hint : ∀ t ≤ N, Integrable (S t) ν)
    (hfair : ∀ s < N, ∀ g : Ω → ℝ, StronglyMeasurable[𝓕 s] g → (∃ K, ∀ ω, |g ω| ≤ K) →
      ∫ ω, g ω • (S (s + 1) ω - S s ω) ∂ν = 0) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun n ↦ S (min n N)) 𝓕 Q ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ Q ≤ C • P := by
  have hν0 : ν Set.univ ≠ 0 := fun h ↦ by simpa using hPν h
  have hc0 : (ν Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have hcT : (ν Set.univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hν0
  set Q : Measure Ω := (ν Set.univ)⁻¹ • ν
  have hQprob : IsProbabilityMeasure Q :=
    ⟨by simp [Q, ENNReal.inv_mul_cancel hν0 (measure_ne_top _ _)]⟩
  have hνP' := Measure.absolutelyContinuous_of_le hνP
  have hQν : Q ≪ ν := fun A hA ↦ by simp [Q, hA]
  have hνQ : ν ≪ Q := Measure.absolutelyContinuous_smul hc0
  have hQint (t : ℕ) (ht : t ≤ N) : Integrable (S t) Q := (hint t ht).smul_measure hcT
  have hfair' (t : ℕ) (ht : t < N) (A : Set Ω) (hA : MeasurableSet[𝓕 t] A) :
      ∫ x in A, S t x ∂ν = ∫ x in A, S (t + 1) x ∂ν := by
    have h1 := hfair t ht (A.indicator fun _ ↦ 1) (stronglyMeasurable_const.indicator hA)
      ⟨1, fun ω ↦ by by_cases h : ω ∈ A <;> simp [h]⟩
    have h2 : (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω • (S (t + 1) ω - S t ω)) =
        A.indicator fun ω ↦ S (t + 1) ω - S t ω := by
      funext ω
      by_cases h : ω ∈ A <;> simp [h]
    rw [h2, integral_indicator (𝓕.le t A hA), integral_sub (hint (t + 1) ht).integrableOn
      (hint t ht.le).integrableOn] at h1
    exact (sub_eq_zero.1 h1).symm
  refine ⟨Q, hQprob, hQν.trans hνP', hPν.trans hνQ,
    martingale_min_of_condExp_succ hS hQint
    fun t ht ↦ ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le t) (hQint (t + 1) ht)
      (fun A _ _ ↦ (hQint t ht.le).integrableOn)
      (fun A hA _ ↦ by
        simp only [Q, Measure.restrict_smul, integral_smul_measure, hfair' t ht A hA])
      (hS t ht.le).aestronglyMeasurable,
    (ν Set.univ)⁻¹, hcT, Measure.le_iff'.2 fun A ↦ by
      simp only [Q, smul_apply, smul_eq_mul]
      exact mul_le_mul_right (hνP A) _⟩


end Forward

section Existence

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- **Integrability is a change of equivalent measure.** On a finite measure space, an adapted
price up to the horizon `T` is integrable under the equivalent finite measure with density
`exp (-∑ₙ ‖S n‖)`, which is positive and at most `1`: `‖S n‖ exp (-‖S n‖) ≤ 1`. -/
theorem exists_integrable_equivalent [IsFiniteMeasure P]
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) :
    ∃ P' : Measure Ω, P' ≤ P ∧ P ≪ P' ∧ ∀ t ≤ T, Integrable (S t) P' := by
  have hm (n : ℕ) (hn : n ≤ T) : StronglyMeasurable (S n) := (hS n hn).mono (𝓕.le n)
  set w : Ω → ℝ := fun ω ↦ Real.exp (-∑ n ∈ Finset.range (T + 1), ‖S n ω‖)
  have hwm : Measurable w := (Finset.measurable_sum _ fun n hn ↦
    (hm n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))).norm.measurable).neg.exp
  have hw0 (ω : Ω) : 0 < w ω := Real.exp_pos _
  have hw1 (ω : Ω) : w ω ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg fun n _ ↦ norm_nonneg _))
  refine ⟨P.withDensity fun ω ↦ ENNReal.ofReal (w ω), ?_, ?_, fun t ht ↦ ?_⟩
  · exact (withDensity_mono (ae_of_all _ fun ω ↦ ENNReal.ofReal_le_one.2 (hw1 ω))).trans
      (withDensity_one ▸ le_rfl)
  · exact withDensity_absolutelyContinuous' hwm.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun ω ↦ (ENNReal.ofReal_pos.2 (hw0 ω)).ne')
  · rw [integrable_withDensity_iff_integrable_smul' hwm.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine Integrable.mono' (integrable_const 1)
      ((hwm.ennreal_ofReal.ennreal_toReal.stronglyMeasurable.smul (hm t ht)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    have hle : ‖S t ω‖ ≤ ∑ n ∈ Finset.range (T + 1), ‖S n ω‖ :=
      Finset.single_le_sum (f := fun n ↦ ‖S n ω‖) (fun n _ ↦ norm_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le ht))
    rw [ENNReal.toReal_ofReal (hw0 ω).le, norm_smul, Real.norm_of_nonneg (hw0 ω).le]
    calc w ω * ‖S t ω‖ ≤ Real.exp (-‖S t ω‖) * ‖S t ω‖ := by
          gcongr
          exact Real.exp_le_exp.2 (neg_le_neg hle)
      _ ≤ 1 := by
          rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
          exact (Real.add_one_le_exp _).trans' (by linarith)

/-- **Dalang–Morton–Willinger, construction with bounded density.** If every nonnegative
terminal gain from a predictable strategy bounded by one is almost surely zero, there is
an equivalent probability under which the prices frozen at `T` are a martingale. The new
probability is dominated by a finite multiple of the original one. -/
public theorem exists_equivalent_martingale_le_smul [IsProbabilityMeasure P]
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hna : ∀ h : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (h t)) →
      (∀ t < T, ∀ ω, ‖h t ω‖ ≤ 1) →
      0 ≤ᵐ[P] (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) →
      (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) =ᵐ[P] 0) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun n ↦ S (min n T)) 𝓕 Q ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ Q ≤ C • P := by
  -- First make all prices integrable, then work backwards under each new measure.
  obtain ⟨P', hP'P, hPP', hint⟩ := exists_integrable_equivalent (P := P) hS
  have : IsFiniteMeasure P' := isFiniteMeasure_of_le P hP'P
  have hstep (t : ℕ) (ht : t < T) (ν : Measure Ω) (hfin : IsFiniteMeasure ν)
      (hνP' : ν ≤ P') (hP'ν : P' ≪ ν) : ∃ Z, IsOnePeriodDensity 𝓕 ν S t Z := by
    have hinc := (hS (t + 1) ht).sub ((hS t ht.le).mono (𝓕.mono t.le_succ))
    suffices hn : ∀ θ : Ω → F, StronglyMeasurable[𝓕 t] θ →
        0 ≤ᵐ[ν] (fun ω ↦ ⟪θ ω, (S (t + 1) - S t) ω⟫_ℝ) →
        (fun ω ↦ ⟪θ ω, (S (t + 1) - S t) ω⟫_ℝ) =ᵐ[ν] 0 by
      obtain ⟨Z, hZm, hZ1, hZp, _, hZ⟩ := exists_pos_weight_integral_smul_eq_zero
        (𝓕.mono t.le_succ) (𝓕.le _) hinc hn
      exact ⟨Z, hZm, hZ1, ae_of_all _ hZp, fun g hg hgb ↦ by simpa using hZ g hg hgb⟩
    -- A single position suffices to test this increment. Equivalent changes of measure
    -- preserve both almost sure inequalities and equalities.
    refine extend_unit_test ?_
    intro θ hθ hb hn
    let h (n : ℕ) : Ω → F := if n = t then θ else 0
    have hp : ∀ n < T, StronglyMeasurable[𝓕 n] (h n) := by
      intro n _
      by_cases he : n = t
      · subst n
        simpa [h] using hθ
      · simp [h, he, stronglyMeasurable_zero]
    have hu : ∀ n < T, ∀ ω, ‖h n ω‖ ≤ 1 := by
      intro n _ ω
      by_cases he : n = t <;> simp [h, he, hb]
    have he : (fun ω ↦ ∑ n ∈ Finset.range T, ⟪h n ω, S (n + 1) ω - S n ω⟫_ℝ) =
        (fun ω ↦ ⟪θ ω, (S (t + 1) - S t) ω⟫_ℝ) := by
      funext ω
      rw [Finset.sum_eq_single_of_mem t (Finset.mem_range.mpr ht)]
      · simp [h]
      · intro n _ hne
        simp [h, hne]
    have htest := hna h hp hu
    rw [he] at htest
    exact (Measure.absolutelyContinuous_of_le (hνP'.trans hP'P)).ae_eq
      (htest ((hPP'.trans hP'ν).ae_le hn))
  obtain ⟨ν, hνP', hP'ν, hν⟩ := exists_measure_fair_increments hstep T le_rfl
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le P' hνP'
  exact normalize_fair_measure (hνP'.trans hP'P) (hPP'.trans hP'ν) hS
    (fun t ht ↦ (hint t ht).mono_measure hνP') fun s hs ↦ hν s (by omega) hs

/-- **The finite-horizon fundamental theorem of asset pricing on a general probability
space.** An adapted process of discounted prices in a finite-dimensional real inner product
space admits an equivalent martingale probability iff every predictable strategy with
nonnegative terminal gains has zero terminal gains almost surely. Neither the price process
nor the strategies are assumed bounded or integrable under the reference law. -/
public theorem exists_equivalent_martingale_iff [IsProbabilityMeasure P]
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun n ↦ S (min n T)) 𝓕 Q) ↔
      ∀ h : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (h t)) →
        0 ≤ᵐ[P] (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) →
        (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) =ᵐ[P] 0 := by
  constructor
  · rintro ⟨Q, hQ, hQP, hPQ, hM⟩ h hh hn
    have he : (fun ω ↦ ∑ t ∈ Finset.range T,
        ⟪h t ω, S (min (t + 1) T) ω - S (min t T) ω⟫_ℝ) =
        (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) := by
      funext ω
      refine Finset.sum_congr rfl ?_
      intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [min_eq_left (Nat.succ_le_of_lt ht'), min_eq_left ht'.le]
    have htest := hM.ae_eq_zero_of_nonneg_sum_inner_sub h hh
    rw [he] at htest
    exact hPQ.ae_eq (htest (hQP.ae_le hn))
  · intro hna
    obtain ⟨Q, hQ, hQP, hPQ, hm, _⟩ :=
      exists_equivalent_martingale_le_smul hS (P := P) (fun h hh _ ↦ hna h hh)
    exact ⟨Q, hQ, hQP, hPQ, hm⟩

end Existence

end MeasureTheory
