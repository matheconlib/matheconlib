/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.Probability.PathAtoms
public import Mathlib.Topology.UnitInterval

import Mathlib.Tactic.NormNum

/-!
# Interpolation changes the trading opportunities

A bond is the numéraire. A risky asset starts at one and ends at `1 + r` or
`1 - r` with equal probability. Buying and holding has mean gain zero, and
every intermediate price obtained by linear interpolation also has mean one.
At any positive time the direction is observable when `r ≠ 0`.

The continuous model satisfies the vanishing-risk test precisely at `r = 0`.
At `r = 1` the position chosen at the midpoint makes a sure gain of one half.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathEconLib.Examples.InterpolatedPrice

noncomputable section

/-- The two equally likely scenarios. -/
def law : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure law := by
  constructor
  rw [law, smul_apply, smul_eq_mul, add_apply, measure_univ, measure_univ,
    one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by simp)]

/-- The state is revealed immediately after the initial date. -/
def information : Filtration unitInterval (inferInstance : MeasurableSpace Bool) where
  seq t := if t = ⊥ then ⊥ else inferInstance
  mono' := by
    intro s t h
    by_cases hs : s = ⊥
    · simp [hs]
    · have ht : t ≠ ⊥ := fun he ↦ hs (le_bot_iff.mp (he ▸ h))
      simp [hs, ht]
  le' t := by split <;> simp

/-- Straight lines from the initial price to the two terminal payments. -/
def asset (r : ℝ) (_ : Unit) (t : unitInterval) (ω : Bool) : ℝ :=
  if ω then 1 + r * t else 1 - r * t

theorem start (r : ℝ) (ω : Bool) : asset r () ⊥ ω = 1 := by
  cases ω <;> simp [asset, show ((⊥ : unitInterval) : ℝ) = 0 from rfl]

theorem finish (r : ℝ) (ω : Bool) : asset r () ⊤ ω = if ω then 1 + r else 1 - r := by
  cases ω <;> simp [asset, show ((⊤ : unitInterval) : ℝ) = 1 from rfl]

theorem adapted (r : ℝ) (j) : StronglyAdapted information (asset r j) := by
  intro t
  by_cases ht : t = ⊥
  · subst t
    rw [show asset r j ⊥ = fun _ ↦ 1 from funext (start r)]
    exact stronglyMeasurable_const
  · have he : information t = (inferInstance : MeasurableSpace Bool) := by
      change (if t = ⊥ then ⊥ else _) = _
      rw [ite_eq_right ht]
    rw [he]
    exact (measurable_of_countable _).stronglyMeasurable

theorem continuous (r : ℝ) (j ω) : Continuous (fun t ↦ asset r j t ω) := by
  cases ω <;> simp only [asset, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

/-- All the prices have the same expectation. -/
theorem mean (r : ℝ) (t : unitInterval) : (∫ ω, asset r () t ω ∂law) = 1 := by
  rw [law, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  norm_num [asset]

/-- In the market traded just at the endpoints no fixed holding has a
nonnegative gain with a strict gain in some state. -/
theorem hold (r q : ℝ) (h : ∀ ω, 0 ≤ q * (asset r () ⊤ ω - asset r () ⊥ ω)) :
    ∀ ω, q * (asset r () ⊤ ω - asset r () ⊥ ω) = 0 := by
  have ht := h true
  have hf := h false
  intro ω
  cases ω <;> simp only [start, finish, Bool.false_eq_true, ↓reduceIte] at * <;> linarith

/-- Interpolation and continuous trading rule out every nonzero slope. -/
theorem noFreeLunch_iff (r : ℝ) :
    NoFreeLunchVanishingRisk information law (localizedGains information (asset r)) ↔
      r = 0 := by
  rw [noFreeLunchVanishingRisk_iff_constant_of_countable_paths (adapted r) (continuous r)
    (fun j ↦ ⟨range (fun ω t ↦ asset r j t ω), countable_range _, ae_of_all _ fun ω ↦ ⟨ω, rfl⟩⟩)]
  constructor
  · intro h
    obtain ⟨ω, hw⟩ := (h ()).exists
    have he := hw ⊤
    cases ω <;> simp only [finish, start, Bool.false_eq_true, ↓reduceIte] at he <;> linarith
  · rintro rfl j
    exact ae_of_all _ fun ω t ↦ by simp [asset]

/-- Constant unconditional means do not ensure that there is an equivalent
local martingale probability. -/
theorem pricing_law_iff (r : ℝ) :
    (∃ Q : Measure Bool, IsProbabilityMeasure Q ∧ Q ≪ law ∧ law ≪ Q ∧
      ∀ j, Locally (fun Y ↦ Martingale Y information Q) information (asset r j) Q) ↔
      r = 0 :=
  (exists_equivalent_local_martingale_iff_noFreeLunchVanishingRisk
    (adapted r) (continuous r)).trans (noFreeLunch_iff r)

/-- The radius-three stopped coordinate is the original asset. -/
theorem exit_three (t : unitInterval) (ω : Bool) :
    exitFamily (asset 1) ((), 3) t ω = asset 1 () t ω := by
  let τ := hittingAfter (asset 1 ()) {x | (↑(3 : ℕ) : ℝ) ≤ ‖x‖} ⊥
  have hτ : (t : WithTop unitInterval) < τ ω := by
    apply lt_of_not_ge
    intro hu
    obtain ⟨u, _, hs⟩ := (hittingAfter_bot_le_iff_of_continuous (continuous 1 () ω)
      (isClosed_le (continuous_const (y := (↑(3 : ℕ) : ℝ))) continuous_norm)).mp hu
    change (↑(3 : ℕ) : ℝ) ≤ ‖asset 1 () u ω‖ at hs
    rw [Real.norm_eq_abs] at hs
    apply hs.not_gt
    cases ω <;> norm_num [asset, abs_lt] <;> constructor <;> linarith [u.2.1, u.2.2]
  change stoppedProcess (fun w ↦ {ω | ⊥ < τ ω}.indicator (asset 1 () w)) τ t ω = asset 1 () t ω
  rw [stoppedProcess_eq_of_le hτ.le, indicator_of_mem (lt_of_le_of_lt bot_le hτ)]

/-- Buy one share after an up move and sell one after a down move.
The gain at the last date is a half in either state. -/
theorem midpoint_gain :
    ∃ Y ∈ localizedGains information (asset 1), ∀ ω, Y ⊤ ω = 1 / 2 := by
  let s : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hs : s ≠ ⊥ := by
    intro he
    have hh := congrArg Subtype.val he
    change (1 / 2 : ℝ) = 0 at hh
    norm_num at hh
  let H (ω : Bool) : ℝ := if ω then 1 else -1
  have hm : Measurable[information s] H := by
    have he : information s = (inferInstance : MeasurableSpace Bool) := by
      change (if s = ⊥ then ⊥ else _) = _
      rw [ite_eq_right hs]
    rw [he]
    exact measurable_of_countable _
  have hb : ∃ C : ℝ, ∀ ω, ‖H ω‖ ≤ C := ⟨1, fun ω ↦ by cases ω <;> simp [H]⟩
  let V := exitFamily (asset 1) ((), 3)
  have hv : (V - fun _ ↦ V ⊥) ∈ localizedGains information (asset 1) := .coord ((), 3)
  have hg := isStableProcessSpace_localizedGains (adapted 1) (continuous 1)
  refine ⟨_, hg.step hv (le_top : s ≤ ⊤) hm hb, fun ω ↦ ?_⟩
  simp only [Pi.sub_apply, min_self, min_eq_right le_top, V, exit_three, finish, start]
  cases ω <;> norm_num [H, asset, s]

/-- A unit payment on the up state. -/
def ticket : Lp ℝ ∞ law :=
  indicatorConstLp ∞ (measurableSet_singleton true) (measure_ne_top law _) (1 : ℝ)

private lemma ticket_repr : ticket =ᵐ[law] ({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ)) :=
  indicatorConstLp_coeFn

/-- In the flat market the expected ticket payment is one half. -/
theorem ticket_mean : (∫ ω, ticket ω ∂law) = 1 / 2 := by
  rw [integral_congr_ae ticket_repr, law, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  norm_num

/-- The least covering cost is one, even though the mean payment is one half.
This computes the supremum over all equivalent local martingale laws. -/
theorem ticket_upper_bound (a : ℝ) :
    (∀ Q : Measure Bool, IsProbabilityMeasure Q → Q ≪ law → law ≪ Q →
      (∀ j, Locally (fun Y ↦ Martingale Y information Q) information (asset 0 j) Q) →
        (∫ ω, ticket ω ∂Q) ≤ a) ↔ 1 ≤ a := by
  have h := (noFreeLunch_iff 0).mpr rfl
  have hg := isStableProcessSpace_localizedGains (adapted 0) (continuous 0)
  rw [← covered_sub_const_iff_forall_local_martingales (adapted 0) (continuous 0) h]
  change Covered information law _ _ ↔ _
  rw [hg.covered_iff_nonpos_of_countable h]
  have he : ∀ᵐ ω ∂law, (ticket - Lp.const ∞ law a : Lp ℝ ∞ law) ω =
      ({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ)) ω - a := by
    filter_upwards [Lp.coeFn_sub ticket (Lp.const ∞ law a), ticket_repr,
      Lp.coeFn_const ∞ law a] with ω h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, Function.const_apply]
  constructor
  · intro hc
    have hp : law {true} ≠ 0 := by simp [law]
    have hh := ae_iff_of_countable.mp hc true hp
    rw [ae_iff_of_countable.mp he true hp, indicator_of_mem (mem_singleton true)] at hh
    exact sub_nonpos.mp hh
  · intro ha
    filter_upwards [he] with ω hω
    rw [hω, sub_nonpos]
    exact le_trans (by cases ω <;> simp) ha

end

end MathEconLib.Examples.InterpolatedPrice
