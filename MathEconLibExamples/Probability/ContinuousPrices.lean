/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.EquivalentLocalMartingale

import Mathlib.Tactic.NormNum

/-!
# A sure gain from two continuous discounted prices

The two prices are `2` and `t`. At radius one the constant price exits immediately,
so the time-zero indicator makes its stopped path zero. At radius two the rising
price stays inside the ball through time one. Buying it at zero and selling it at
one gives a sure unit gain. The continuous weak-star criterion therefore rules out
an equivalent probability under which both prices are local martingales.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MathEconLib.Examples.ContinuousPrices

variable {Ω : Type*}

/-- The constant asset is indexed by `false` and the rising asset by `true`. -/
noncomputable def price (j : Bool) (t : ℝ≥0) (_ : Ω) : ℝ := if j then t else 2

private theorem continuous_price (j : Bool) (ω : Ω) :
    Continuous (fun t ↦ price j t ω) := by
  cases j
  · exact continuous_const
  · exact NNReal.continuous_coe

/-- The first date when the absolute price is at least the radius `n`. -/
noncomputable def exitTime (j : Bool) (n : ℕ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (price j) {x | (n : ℝ) ≤ ‖x‖} ⊥

/-- The stopped coordinate with the initial indicator used by `Locally`. -/
noncomputable def stopped (k : Bool × ℕ) : ℝ≥0 → Ω → ℝ :=
  stoppedProcess (fun u ↦ {ω | ⊥ < exitTime k.1 k.2 ω}.indicator (price k.1 u))
    (exitTime k.1 k.2)

/-- The first asset is already outside the radius-one ball at time zero. -/
theorem stopped_constant (t : ℝ≥0) (ω : Ω) : stopped (false, 1) t ω = 0 := by
  have h : exitTime false 1 ω ≤ ⊥ := by
    apply hittingAfter_le_of_mem bot_le
    norm_num [price]
  exact Set.indicator_of_notMem (fun h' : ⊥ < exitTime false 1 ω ↦ h'.not_ge h) _

/-- The radius-two stop leaves the second price unchanged up to time one. -/
theorem stopped_rising {t : ℝ≥0} (ht : t ≤ 1) (ω : Ω) : stopped (true, 2) t ω = t := by
  have h : (↑(1 : ℝ≥0) : WithTop ℝ≥0) < exitTime true 2 ω := by
    apply lt_of_not_ge
    intro he
    obtain ⟨u, hu, hx⟩ := (hittingAfter_bot_le_iff_of_continuous
      (continuous_price true ω) (isClosed_le continuous_const continuous_norm)).mp he
    have hle : (u : ℝ) ≤ 1 := by exact_mod_cast hu
    norm_num [price, Real.norm_eq_abs, abs_of_nonneg u.coe_nonneg] at hx
    exact (by norm_num : ¬(2 : ℝ) ≤ 1) (hx.trans hle)
  unfold stopped
  rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr ht).trans h.le),
    Set.indicator_of_mem (s := {ω | ⊥ < exitTime true 2 ω}) (bot_le.trans_lt h)]
  rfl

/-- No equivalent probability makes both discounted prices local martingales. -/
theorem no_common_local_law {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (price j) Q := by
  intro h
  have ha : ∀ j, StronglyAdapted 𝓕 (price j) := fun _ _ ↦ stronglyMeasurable_const
  have test := (exists_equivalent_local_martingale_iff_continuous_weakStarClosure
    (P := P) ha continuous_price).mp h
  let f := Lp.const ∞ P (1 : ℝ)
  have hf : f =ᵐ[P] fun _ ↦ (1 : ℝ) := Lp.coeFn_const ∞ P _
  have hpos : 0 ≤ f := by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [hf] with ω hω
    exact zero_le_one.trans hω.ge
  have htrade : f ∈ 𝓕.elementaryIncrements stopped P := by
    refine ⟨(true, 2), 0, 1, zero_le_one, Set.univ, MeasurableSet.univ, ?_⟩
    filter_upwards [hf] with ω hω
    rw [hω, Set.indicator_of_mem (Set.mem_univ ω), stopped_rising le_rfl,
      stopped_rising zero_le_one, NNReal.coe_one, NNReal.coe_zero, sub_zero]
  have hz : f = 0 := by
    apply test f hpos
    apply @subset_closure (WeakBilin (Lp.integralPairing P)) _
    exact ⟨f, Submodule.subset_span htrade, le_rfl⟩
  rw [hz] at hf
  obtain ⟨ω, hω⟩ := ((Lp.coeFn_zero ℝ ∞ P).symm.trans hf).exists
  exact zero_ne_one (show (0 : ℝ) = 1 from hω)

end MathEconLib.Examples.ContinuousPrices
