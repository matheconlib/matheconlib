/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.CommonMartingaleMeasure
public import MathEconLib.ForMathlib.MeasureTheory.StoppingRightContinuous
public import MathEconLib.ForMathlib.MeasureTheory.ContinuousExitTimes

/-!
# A common local martingale law for locally bounded prices

The coordinates may have different localizing sequences. Each stopped price is assumed
bounded on every deterministic bounded interval. For right-continuous adapted paths on
a dense time axis, no free lunch for the combined family of stopped increments is now
both necessary and sufficient. In particular the test is independent of which admissible
localizing sequences are used. Positions are finite linear combinations of the indicated
trades. For continuous paths the stops can be chosen canonically at first exits from
balls of integer radius. The closure is taken for the pairing of `L∞` with `L¹`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω J ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [DenselyOrdered ι]
    {𝓕 : Filtration ι m} {τ : J → ℕ → Ω → WithTop ι} {S : J → ι → Ω → ℝ}

/-- Stopped coordinates indexed by the asset and the localizing level. The indicator
is the one in `Locally`, excluding paths already stopped at the initial date. -/
@[expose] public noncomputable def stoppedFamily (S : J → ι → Ω → ℝ)
    (τ : J → ℕ → Ω → WithTop ι) (k : J × ℕ) : ι → Ω → ℝ :=
  stoppedProcess (fun u ↦ {ω | ⊥ < τ k.1 k.2 ω}.indicator (S k.1 u)) (τ k.1 k.2)

/-- A strongly adapted process with right-continuous paths remains strongly adapted
at each stopped coordinate, using the time-zero indicator from `Locally`. -/
public theorem stronglyAdapted_stoppedFamily
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω s, ContinuousWithinAt (fun u ↦ S j u ω) (Ici s) s)
    (hτ : ∀ j n, IsStoppingTime 𝓕 (τ j n)) (k : J × ℕ) :
    StronglyAdapted 𝓕 (stoppedFamily S τ k) := by
  have h := hτ k.1 k.2
  unfold stoppedFamily
  rw [stoppedProcess_indicator_comm']
  exact fun t ↦ ((ha k.1).stoppedProcess_of_rightContinuous (hc k.1) h t).indicator
    (𝓕.mono bot_le _ (h.measurableSet_gt ⊥))

omit [IsProbabilityMeasure P] in
/-- A local martingale law makes the supplied bounded stopped coordinates
martingales even if it was originally witnessed by different stopping times.
Conversely the stopped coordinates provide the localizing sequence. -/
public theorem locally_martingale_iff_martingale_stoppedFamily
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω s, ContinuousWithinAt (fun u ↦ S j u ω) (Ici s) s)
    (hτ : ∀ j, IsLocalizingSequence 𝓕 (τ j) P)
    (hb : ∀ j n t, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ s ≤ t,
      ‖stoppedProcess (fun u ↦ {ω | ⊥ < τ j n ω}.indicator (S j u)) (τ j n) s ω‖ ≤ C) :
    (∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (S j) Q) ↔
      ∀ k, Martingale (stoppedFamily S τ k) 𝓕 Q := by
  let Z := stoppedFamily S τ
  have hz := stronglyAdapted_stoppedFamily ha hc (fun j ↦ (hτ j).isStoppingTime)
  constructor
  · intro hm k
    have hloc : Locally (fun Y ↦ Martingale Y 𝓕 Q ∧
        ∀ ω s, ContinuousWithinAt (fun u ↦ Y u ω) (Ici s) s) 𝓕 (S k.1) Q := by
      obtain ⟨σ, hσ, hM⟩ := hm k.1
      exact ⟨σ, hσ, fun n ↦ ⟨hM n, rightContinuous_stoppedIndicator (hc k.1) (σ n)⟩⟩
    have hl : Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (Z k) Q :=
      ((isStable_rightContinuous_martingale 𝓕 Q).locally _ hloc _
        ((hτ k.1).isStoppingTime k.2)).of_and.left
    refine hl.martingale_of_dominated (hz k) (fun t ↦ ?_)
    obtain ⟨C, hC⟩ := hb k.1 k.2 t
    exact ⟨fun _ ↦ C, integrable_const _, hQP.ae_le hC⟩
  · intro hm j
    refine ⟨τ j, ?_, fun n ↦ hm (j, n)⟩
    exact { isStoppingTime := (hτ j).isStoppingTime
            tendsto_top := hQP.ae_le (hτ j).tendsto_top
            mono := hQP.ae_le (hτ j).mono }

/-- **Locally bounded first FTAP with a weak-star closure.** Some equivalent law makes
every coordinate a local martingale exactly when the stopped family has no free lunch.
The forward implication allows the law to come with completely different stops. -/
public theorem exists_equivalent_local_martingale_iff_stopped_weakStarClosure
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω s, ContinuousWithinAt (fun u ↦ S j u ω) (Ici s) s)
    (hτ : ∀ j, IsLocalizingSequence 𝓕 (τ j) P)
    (hb : ∀ j n t, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ s ≤ t,
      ‖stoppedProcess (fun u ↦ {ω | ⊥ < τ j n ω}.indicator (S j u)) (τ j n) s ω‖ ≤ C) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (S j) Q) ↔
    let Z := fun k : J × ℕ ↦ stoppedProcess
      (fun u ↦ {ω | ⊥ < τ k.1 k.2 ω}.indicator (S k.1 u)) (τ k.1 k.2)
    ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
      {x | ∃ g ∈ Submodule.span ℝ (𝓕.elementaryIncrements Z P), x ≤ g} → f = 0 := by
  let Z := stoppedFamily S τ
  have hz := stronglyAdapted_stoppedFamily ha hc (fun j ↦ (hτ j).isStoppingTime)
  have hZ (k : J × ℕ) (t) : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖Z k t ω‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb k.1 k.2 t
    exact ⟨C, hC.mono fun _ hω ↦ hω t le_rfl⟩
  refine Iff.trans ?_ (exists_equivalent_martingale_iff_weakStarClosure hz hZ)
  refine exists_congr fun Q ↦ and_congr_right fun hQ ↦ and_congr_right fun hQP ↦ ?_
  exact and_congr_right fun _ ↦ locally_martingale_iff_martingale_stoppedFamily hQP ha hc hτ hb

/-- **Continuous-path first FTAP with no free lunch.** Use the elementary gains of
prices stopped at the first time their absolute value reaches each integer level.
The price paths may be unbounded and there is no moment condition under the reference law.
This includes the nonnegative real time axis. -/
public theorem exists_equivalent_local_martingale_iff_continuous_weakStarClosure
    {I : Type*} [ConditionallyCompleteLinearOrderBot I] [TopologicalSpace I]
    [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]
    {𝓖 : Filtration I m} {X : J → I → Ω → ℝ}
    (ha : ∀ j, StronglyAdapted 𝓖 (X j)) (hc : ∀ j ω, Continuous (fun t ↦ X j t ω)) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Locally (fun Y ↦ Martingale Y 𝓖 Q) 𝓖 (X j) Q) ↔
    let σ := fun j (n : ℕ) ↦ hittingAfter (X j) {x | n ≤ ‖x‖} ⊥
    let Z := fun k : J × ℕ ↦ stoppedProcess
      (fun u ↦ {ω | ⊥ < σ k.1 k.2 ω}.indicator (X k.1 u)) (σ k.1 k.2)
    ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
      {x | ∃ g ∈ Submodule.span ℝ (𝓖.elementaryIncrements Z P), x ≤ g} → f = 0 := by
  let σ := fun j (n : ℕ) ↦ hittingAfter (X j) {x | n ≤ ‖x‖} ⊥
  have hσ (j) : IsLocalizingSequence 𝓖 (σ j) P :=
    (ha j).isLocalizingSequence_hittingAfter_norm (hc j) P
  refine exists_equivalent_local_martingale_iff_stopped_weakStarClosure
    (P := P) (𝓕 := 𝓖) (S := X) (τ := σ) ha (fun j ω _ ↦ (hc j ω).continuousWithinAt) hσ ?_
  exact fun j n _ ↦ ⟨n, ae_of_all P fun ω s _ ↦
    norm_stoppedIndicator_hittingAfter_le (hc j) (Nat.cast_nonneg n) s ω⟩

end ProbabilityTheory
