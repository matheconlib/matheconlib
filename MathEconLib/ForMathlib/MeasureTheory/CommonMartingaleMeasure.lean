/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.KrepsYan
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Common martingale probabilities for arbitrary trading dates

Take any family of adapted real processes, each essentially bounded at each date. A
test is a single increment multiplied by the indicator of an event known at the earlier
date. Its linear span permits finitely many dates, coordinates, and observable events per
trade. No fixed grid, bound on the number of trades or finite index set is required.

There is an equivalent probability under which every process is a martingale if and
only if the weak-star closure of bounded payoffs dominated by sums of tests contains
no nonzero nonnegative payoff. This is the no-free-lunch condition, using the actual
`σ(L∞, L¹)` topology. A second application uses an increasing sequence of stopping
times and gives a common law for the stopped processes.

## References

* David Kreps (1981), [Arbitrage and equilibrium in economies with infinitely many commodities](https://doi.org/10.1016/0304-4068(81)90010-0).
* Walter Schachermayer (2000), [Introduction to the Mathematics of Financial Markets](https://www.mat.univie.ac.at/~schachermayer/pubs/preprnts/prpr0104.pdf),
  Definition 4.6 and Theorem 4.7. We treat deterministic-date increments of bounded
  coordinates, with an explicit localization for the stopped version.
-/

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω J ι : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [Preorder ι]
    {𝓕 : Filtration ι m} {X : J → ι → Ω → ℝ}

/-- Increments of individual coordinates restricted to events observed before the
increment. An element of `Lp` represents the payoff up to null sets of `P`. -/
@[expose] public def Filtration.elementaryIncrements (𝓕 : Filtration ι m)
    (X : J → ι → Ω → ℝ) (P : Measure Ω) : Set (Lp ℝ ∞ P) :=
  {g | ∃ (j : J) (s t : ι), s ≤ t ∧ ∃ A : Set Ω, MeasurableSet[𝓕 s] A ∧
    g =ᵐ[P] A.indicator (fun ω ↦ X j t ω - X j s ω)}

/-- The indicator tests are exactly the set integral identities for martingales.
Essential bounds are required only date by date and coordinate by coordinate. -/
public theorem martingale_iff_integral_elementaryIncrements_eq_zero [IsFiniteMeasure Q]
    (hQP : Q ≪ P) (hX : ∀ j, StronglyAdapted 𝓕 (X j))
    (hb : ∀ j t, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖X j t ω‖ ≤ C) :
    (∀ j, Martingale (X j) 𝓕 Q) ↔
      ∀ g ∈ 𝓕.elementaryIncrements X P, ∫ ω, g ω ∂Q = 0 := by
  have hm (j t) : StronglyMeasurable (X j t) := (hX j t).mono (𝓕.le t)
  have hi (j t) : Integrable (X j t) Q := by
    obtain ⟨C, hC⟩ := hb j t
    exact Integrable.of_bound (hm j t).aestronglyMeasurable C (hQP.ae_le hC)
  have hmem (j t) : MemLp (X j t) ∞ P := by
    obtain ⟨C, hC⟩ := hb j t
    exact memLp_top_of_bound (hm j t).aestronglyMeasurable C hC
  constructor
  · rintro hM g ⟨j, s, t, hst, A, hA, he⟩
    rw [integral_congr_ae (hQP.ae_eq he), integral_indicator (𝓕.le s _ hA),
      integral_sub (hi j t).integrableOn (hi j s).integrableOn,
      (hM j).setIntegral_eq hst hA, sub_self]
  · intro h j
    refine ⟨hX j, fun s t hst ↦ ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hi j t)
      (fun _ _ _ ↦ (hi j s).integrableOn) ?_ (hX j s).aestronglyMeasurable).symm
    intro A hA _
    let y := A.indicator (fun ω ↦ X j t ω - X j s ω)
    have hy : MemLp y ∞ P := ((hmem j t).sub (hmem j s)).indicator (𝓕.le s _ hA).nullMeasurableSet
    have he : hy.toLp y =ᵐ[P] y := hy.coeFn_toLp
    have hz := h _ ⟨j, s, t, hst, A, hA, he⟩
    rw [integral_congr_ae (hQP.ae_eq he)] at hz
    unfold y at hz
    rw [integral_indicator (𝓕.le s _ hA),
      integral_sub (hi j t).integrableOn (hi j s).integrableOn] at hz
    exact (sub_eq_zero.mp hz).symm

/-- **No free lunch at arbitrary dates.** An equivalent common martingale law exists
exactly when the weak-star closure of the downward closure of the increment span
contains no nonzero positive element. The set of coordinates can be infinite. -/
public theorem exists_equivalent_martingale_iff_weakStarClosure [IsProbabilityMeasure P]
    (hX : ∀ j, StronglyAdapted 𝓕 (X j))
    (hb : ∀ j t, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖X j t ω‖ ≤ C) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧ ∀ j, Martingale (X j) 𝓕 Q) ↔
    ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
      {x | ∃ g ∈ Submodule.span ℝ (𝓕.elementaryIncrements X P), x ≤ g} → f = 0 := by
  rw [← exists_equivalent_probability_iff_weakStarClosure_span]
  constructor
  · rintro ⟨Q, hQ, hQP, hPQ, hM⟩
    exact ⟨Q, hQ, hQP, hPQ, (martingale_iff_integral_elementaryIncrements_eq_zero hQP hX hb).mp hM⟩
  · rintro ⟨Q, hQ, hQP, hPQ, h⟩
    exact ⟨Q, hQ, hQP, hPQ, (martingale_iff_integral_elementaryIncrements_eq_zero hQP hX hb).mpr h⟩

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    {𝓕 : Filtration ι m} {τ : ℕ → Ω → WithTop ι} {X : ι → Ω → ℝ}

/-- **Localization by a fixed sequence.** Suppose a localizing sequence produces adapted
stopped processes, each bounded at each date. If the combined increment span of those
processes satisfies no free lunch, a single equivalent probability makes the original
process a local martingale. The stops are the same for both laws. -/
public theorem exists_equivalent_local_martingale_of_weakStarClosure
    (hτ : IsLocalizingSequence 𝓕 τ P)
    (h : let Y := fun n : ℕ ↦
        stoppedProcess (fun t ↦ {ω | ⊥ < τ n ω}.indicator (X t)) (τ n)
      (∀ n, StronglyAdapted 𝓕 (Y n)) ∧
      (∀ n t, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖Y n t ω‖ ≤ C) ∧
      ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
        {x | ∃ g ∈ Submodule.span ℝ (𝓕.elementaryIncrements Y P), x ≤ g} → f = 0) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 X Q := by
  obtain ⟨hY, hb, hc⟩ := h
  obtain ⟨Q, hQ, hQP, hPQ, hm⟩ :=
    (exists_equivalent_martingale_iff_weakStarClosure hY hb).mpr hc
  have hτQ : IsLocalizingSequence 𝓕 τ Q :=
    { isStoppingTime := hτ.isStoppingTime
      tendsto_top := hQP.ae_le hτ.tendsto_top
      mono := hQP.ae_le hτ.mono }
  exact ⟨Q, hQ, hQP, hPQ, τ, hτQ, hm⟩

/-- A local martingale is a martingale if its paths up to each deterministic date have
an integrable envelope. The envelope and localizing sequence may both depend on the law.
One almost sure bound per time interval is needed, covering all dates in that interval. -/
public theorem Locally.martingale_of_dominated {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {S : ι → Ω → E}
    (hl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 S P)
    (ha : StronglyAdapted 𝓕 S)
    (hb : ∀ t, ∃ B : Ω → ℝ, Integrable B P ∧ ∀ᵐ ω ∂P, ∀ i ≤ t, ‖S i ω‖ ≤ B ω) :
    Martingale S 𝓕 P := by
  obtain ⟨σ, hσ, hm⟩ := hl
  let Y := fun n : ℕ ↦ stoppedProcess (fun i ↦ {ω | ⊥ < σ n ω}.indicator (S i)) (σ n)
  have hi (t) : Integrable (S t) P := by
    obtain ⟨B, hB, hu⟩ := hb t
    exact Integrable.mono' hB ((ha t).mono (𝓕.le t)).aestronglyMeasurable
      (hu.mono fun _ hω ↦ hω t le_rfl)
  have ht (t : ι) (A : Set Ω) :
      Tendsto (fun n ↦ ∫ ω in A, Y n t ω ∂P) atTop (𝓝 (∫ ω in A, S t ω ∂P)) := by
    obtain ⟨B, hB, hu⟩ := hb t
    refine tendsto_integral_of_dominated_convergence B
      (fun n ↦ ((hm n).integrable t).aestronglyMeasurable.restrict) hB.integrableOn ?_ ?_
    · intro n
      filter_upwards [ae_restrict_of_ae hu] with ω hω
      have hle := WithTop.untopA_le (min_le_left (↑t : WithTop ι) (σ n ω))
      unfold Y stoppedProcess
      dsimp only
      by_cases h : ⊥ < σ n ω
      · rw [Set.indicator_of_mem (s := {ω | ⊥ < σ n ω}) h]
        exact hω _ hle
      · rw [Set.indicator_of_notMem (s := {ω | ⊥ < σ n ω}) h, norm_zero]
        exact (norm_nonneg _).trans (hω t le_rfl)
    · filter_upwards [ae_restrict_of_ae hσ.tendsto_top] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
      change (↑t : WithTop ι) < σ n ω at hn
      unfold Y
      rw [stoppedProcess_eq_of_le hn.le, Set.indicator_of_mem
        (s := {ω | ⊥ < σ n ω}) (bot_le.trans_lt hn)]
  refine ⟨ha, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hi t)
    (fun _ _ _ ↦ (hi s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm
  intro A hA _
  exact tendsto_nhds_unique (ht s A) ((ht t A).congr' (Filter.Eventually.of_forall
    fun n ↦ ((hm n).setIntegral_eq hst hA).symm))

/-- For each deterministic date `t`, assume one deterministic bound on the absolute
price that holds almost surely simultaneously for all `s ≤ t`. The same no-free-lunch
test then characterizes equivalent local martingale laws.
In particular this applies on a continuous time axis without path regularity. -/
public theorem exists_equivalent_local_martingale_iff_weakStarClosure
    (ha : StronglyAdapted 𝓕 X)
    (hb : ∀ t, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ s ≤ t, ‖X s ω‖ ≤ C) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 X Q) ↔
    ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
      {x | ∃ g ∈ Submodule.span ℝ (𝓕.elementaryIncrements (fun _ : Unit ↦ X) P), x ≤ g} →
      f = 0 := by
  have hb' (t) : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖X t ω‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb t
    exact ⟨C, hC.mono fun _ hω ↦ hω t le_rfl⟩
  rw [← exists_equivalent_martingale_iff_weakStarClosure (fun _ ↦ ha) (fun _ ↦ hb')]
  constructor
  · rintro ⟨Q, hQ, hQP, hPQ, hl⟩
    refine ⟨Q, hQ, hQP, hPQ, fun _ ↦ hl.martingale_of_dominated ha (fun t ↦ ?_)⟩
    obtain ⟨C, hC⟩ := hb t
    exact ⟨fun _ ↦ C, integrable_const _, hQP.ae_le hC⟩
  · rintro ⟨Q, hQ, hQP, hPQ, hm⟩
    exact ⟨Q, hQ, hQP, hPQ, Locally.of_prop (hm ())⟩

end ProbabilityTheory
