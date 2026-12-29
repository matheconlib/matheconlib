/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.RomanoShaikh.StepDown
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Order.Basic
public import MathEconLib.Statistics.Subsampling.Threshold

/-!
# Pilot regions for step-down inference

The single-update constructions and high-probability pilot containment discussed
in Romano and Shaikh (2010), Remarks 2.5–2.6. Tightness and the domination by a
scaled true-set statistic are assumptions here; no argmin consistency is asserted.
-/

@[expose] public section

namespace MathEconLib.Statistics.RomanoShaikh

open MeasureTheory Filter
open scoped Topology

variable {Ω Θ : Type*}

/-- A strict sublevel pilot, as in the slowly shrinking pilot construction. -/
def sublevelPilot (Q : Ω → Θ → ℝ) (η : ℝ) (ω : Ω) : Set Θ :=
  {θ | Q ω θ < η}

/-- The full set of global minimizers; it need not cover the true set. -/
def argminPilot (Q : Ω → Θ → ℝ) (ω : Ω) : Set Θ :=
  {θ | ∀ φ, Q ω θ ≤ Q ω φ}

/-- A single critical-value update from a pilot. -/
def oneStep (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ)
    (pilot : Ω → Set Θ) (ω : Ω) : Set Θ :=
  {θ | T ω θ ≤ c ω (pilot ω)}

theorem oneStep_eq_stage_one (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ)
    (pilot : Ω → Set Θ) (ω : Ω) :
    oneStep T c pilot ω = stages T c pilot ω 1 := rfl

/-- Containment in the argmin pilot requires a global minimum at every true
parameter. Flatness alone, without global minimality, does not suffice. -/
theorem true_subset_argminPilot (Q : Ω → Θ → ℝ) (I : Set Θ) (ω : Ω)
    (m : ℝ) (hflat : ∀ θ ∈ I, Q ω θ = m) (hmin : ∀ φ, m ≤ Q ω φ) :
    I ⊆ argminPilot Q ω := by
  intro θ hθ φ
  rw [hflat θ hθ]
  exact hmin φ

/-- Deterministic pilot failure implies a large scaled true-set statistic. -/
theorem sublevelPilot_miss_subset (Q : Ω → Θ → ℝ) (η a M : ℝ)
    (R : Ω → ℝ) (I : Set Θ) (ha : 0 ≤ a) (hthreshold : M < a * η)
    (hdom : ∀ ω θ, θ ∈ I → a * Q ω θ ≤ R ω) :
    {ω | ¬ I ⊆ sublevelPilot Q η ω} ⊆ {ω | M < R ω} := by
  classical
  intro ω hmiss
  have hex : ∃ θ ∈ I, η ≤ Q ω θ := by
    by_contra h
    apply hmiss
    intro θ hθ
    exact lt_of_not_ge (fun hge => h ⟨θ, hθ, hge⟩)
  obtain ⟨θ, hθ, hη⟩ := hex
  exact hthreshold.trans_le ((mul_le_mul_of_nonneg_left hη ha).trans (hdom ω θ hθ))

/-- Upper tightness of a dominating scaled true-set statistic makes a slowly
shrinking strict sublevel pilot cover the true set with probability tending to
one. Measures of arbitrary failure sets are interpreted as outer measures. -/
theorem sublevelPilot_miss_tendsto [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (Q : ℕ → Ω → Θ → ℝ) (η a : ℕ → ℝ) (R : ℕ → Ω → ℝ) (I : Set Θ)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ,
      ∀ᶠ n in atTop, μ.real {ω | M < R n ω} ≤ ε)
    (hpos : ∀ᶠ n in atTop, 0 < a n)
    (hscale : Tendsto (fun n => a n * η n) atTop atTop)
    (hdom : ∀ n ω θ, θ ∈ I → a n * Q n ω θ ≤ R n ω) :
    Tendsto (fun n => μ.real {ω | ¬ I ⊆ sublevelPilot (Q n) (η n) ω})
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact Eventually.of_forall (fun _ => hr.trans_le measureReal_nonneg)
  · intro ε hε
    obtain ⟨M, hM⟩ := htight (ε / 2) (half_pos hε)
    have hlarge : ∀ᶠ n in atTop, M < a n * η n := hscale.eventually (eventually_gt_atTop M)
    filter_upwards [hM, hpos, hlarge] with n hn hposn hlarge_n
    exact ((measureReal_mono (sublevelPilot_miss_subset (Q n) (η n) (a n) M
      (R n) I hposn.le hlarge_n (hdom n))).trans hn).trans_lt (half_lt_self hε)

export Subsampling (upper_tight_of_tendsto_probabilityMeasure)

end MathEconLib.Statistics.RomanoShaikh
