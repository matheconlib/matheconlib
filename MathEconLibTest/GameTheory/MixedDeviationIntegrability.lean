/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# A mixed deviation with infinite expected payoff

The first player selects a Boolean action and the second randomizes on the natural numbers.
The first player's payoff is zero at `false`, and the second player's action plus one at
`true`. The law of the second player's action has a divergent mean. Thus the incumbent is
an equilibrium among integrable deviations, while the pure replacement `true` has infinite
extended expectation and violates the all-replacements integrability guard.

This regression follows the mixed-game reproduction in
[#242](https://github.com/matheconlib/matheconlib/issues/242).
-/

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace MathEconLibTest.GameTheory.MixedDeviationIntegrability

open MathEconLib.GameTheory

private def mass (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))

private lemma mass_nonneg (n : ℕ) : 0 ≤ mass n := by
  unfold mass
  positivity

private lemma mass_eq_sub (n : ℕ) :
    mass n = 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
  unfold mass
  rw [Nat.cast_add, Nat.cast_one]
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  have h₃ : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma mass_hasSum : HasSum mass 1 := by
  have hpartial (n : ℕ) : (∑ k ∈ Finset.range n, mass k) = 1 - 1 / ((n : ℝ) + 1) := by
    simp_rw [mass_eq_sub]
    rw [Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1))]
    norm_num
  apply (hasSum_iff_tendsto_nat_of_nonneg mass_nonneg 1).2
  simp_rw [hpartial]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The second player's probability mass at `n` is `1 / ((n + 1) * (n + 2))`. -/
private def opponentLaw : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (mass n), by
    have hsum : (∑' n, ENNReal.ofReal (mass n)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg mass_nonneg mass_hasSum.summable, mass_hasSum.tsum_eq,
        ENNReal.ofReal_one]
    rw [← hsum]
    exact CompleteLattice.summable.hasSum⟩

private lemma mass_mul_payoff (n : ℕ) :
    ENNReal.ofReal ((n : ℝ) + 1) * opponentLaw n = ENNReal.ofReal (1 / ((n : ℝ) + 2)) := by
  change ENNReal.ofReal ((n : ℝ) + 1) * ENNReal.ofReal (mass n) = _
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold mass
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp

private lemma harmonic_tsum :
    (∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 2))) = ⊤ := by
  by_contra h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 2).1
  refine (ENNReal.summable_toReal h).congr fun n ↦ ?_
  rw [ENNReal.toReal_ofReal (by positivity), Nat.cast_add, Nat.cast_ofNat]

/-- The first player chooses a Boolean and the second chooses a natural number. -/
public abbrev Action : Bool → Type
  | false => Bool
  | true => ℕ

/-- Each action space carries its discrete measurable structure. -/
public instance (i : Bool) : MeasurableSpace (Action i) :=
  match i with
  | false => inferInstanceAs (MeasurableSpace Bool)
  | true => inferInstanceAs (MeasurableSpace ℕ)

private instance (i : Bool) : MeasurableSingletonClass (Action i) :=
  match i with
  | false => inferInstanceAs (MeasurableSingletonClass Bool)
  | true => inferInstanceAs (MeasurableSingletonClass ℕ)

private instance (i : Bool) : Countable (Action i) :=
  match i with
  | false => inferInstanceAs (Countable Bool)
  | true => inferInstanceAs (Countable ℕ)

/-- Only the first player can earn a positive payoff, by choosing `true`. -/
public def game : StrategicGame Bool Action ℝ where
  payoff
    | false, a => if a false then (a true : ℝ) + 1 else 0
    | true, _ => 0

/-- The first player chooses `false` and the second plays the countable law. -/
public def incumbent : StrategicGame.MixedStrategy Action
  | false => ⟨Measure.dirac false, inferInstance⟩
  | true => ⟨opponentLaw.toMeasure, inferInstance⟩

/-- The independent product of the players' mixed strategies. -/
public def productLaw (σ : StrategicGame.MixedStrategy Action) : Measure (∀ i, Action i) :=
  Measure.pi fun i ↦ (σ i : Measure (Action i))

private def active (n : ℕ) : ∀ i, Action i
  | false => true
  | true => n

private lemma active_injective : Function.Injective active :=
  fun _ _ h ↦ congrFun h true

private lemma active_mass (τ : ProbabilityMeasure Bool) (n : ℕ) :
    productLaw (Function.update incumbent false τ) {active n} =
      opponentLaw n * (τ : Measure Bool) {true} := by
  rw [productLaw, Measure.pi_singleton, Fintype.prod_bool,
    Function.update_of_ne (by decide : true ≠ false),
    Function.update_self]
  change opponentLaw.toMeasure {n} * (τ : Measure Bool) {true} = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- Any replacement that assigns positive mass to `true` has infinite nonnegative integral. -/
private theorem lintegral_payoff_eq_top (τ : ProbabilityMeasure Bool)
    (hτ : (τ : Measure Bool) {true} ≠ 0) :
    (∫⁻ a, ENNReal.ofReal (game.payoff false a)
      ∂productLaw (Function.update incumbent false τ)) = ⊤ := by
  let f (a : ∀ i, Action i) :=
    ENNReal.ofReal (game.payoff false a) * productLaw (Function.update incumbent false τ) {a}
  have hterm (n : ℕ) :
      f (active n) = ENNReal.ofReal (1 / ((n : ℝ) + 2)) * (τ : Measure Bool) {true} := by
    change ENNReal.ofReal ((n : ℝ) + 1) * productLaw
      (Function.update incumbent false τ) {active n} = _
    rw [active_mass, ← mul_assoc, mass_mul_payoff]
  apply top_unique
  rw [lintegral_countable']
  change ⊤ ≤ ∑' a, f a
  calc
    ⊤ = ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 2)) * (τ : Measure Bool) {true} := by
      rw [ENNReal.tsum_mul_right, harmonic_tsum, ENNReal.top_mul hτ]
    _ = ∑' n, f (active n) := tsum_congr fun n ↦ (hterm n).symm
    _ ≤ ∑' a, f a := tsum_comp_le_tsum_of_injective active_injective f

private lemma payoff_nonneg (a : ∀ i, Action i) : 0 ≤ game.payoff false a := by
  change 0 ≤ if a false then (a true : ℝ) + 1 else 0
  split_ifs <;> positivity

private lemma not_integrable_of_positive_mass (τ : ProbabilityMeasure Bool)
    (hτ : (τ : Measure Bool) {true} ≠ 0) :
    ¬ Integrable (game.payoff false) (productLaw (Function.update incumbent false τ)) := by
  intro h
  have hfinite := (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall payoff_nonneg)).1 h.hasFiniteIntegral
  rw [lintegral_payoff_eq_top τ hτ] at hfinite
  exact (lt_irrefl ⊤) hfinite

private lemma inactive_payoff (σ : StrategicGame.MixedStrategy Action)
    (h : (σ false : Measure Bool) {true} = 0) :
    game.payoff false =ᵐ[productLaw σ] fun _ ↦ 0 := by
  have hb : ∀ᵐ b ∂(σ false : Measure Bool), b ≠ true := by
    rw [ae_iff]
    simpa using h
  have heval := measurePreserving_eval (fun i ↦ (σ i : Measure (Action i))) false
  filter_upwards [heval.quasiMeasurePreserving.ae hb] with a ha
  simp [game, show a false ≠ true from ha]

private lemma incumbent_false_mass_zero : (incumbent false : Measure Bool) {true} = 0 := by
  simp [incumbent]

private lemma inactive_mixed_payoff (σ : StrategicGame.MixedStrategy Action)
    (h : (σ false : Measure Bool) {true} = 0) :
    game.mixedExtension.payoff false σ = 0 := by
  change (∫ a, game.payoff false a ∂productLaw σ) = 0
  rw [integral_congr_ae (inactive_payoff σ h), integral_zero]

/-- The incumbent has integrable payoffs and maximizes among integrable deviations. -/
public theorem incumbent_isMixedNash : game.IsMixedNash incumbent := by
  rw [StrategicGame.isMixedNash_iff]
  constructor
  · intro i
    cases i with
    | false =>
      exact (integrable_const 0).congr (inactive_payoff incumbent incumbent_false_mass_zero).symm
    | true => exact integrable_const 0
  · intro i τ h
    cases i with
    | false =>
      have hzero : (τ : Measure Bool) {true} = 0 := by
        by_contra hne
        exact not_integrable_of_positive_mass τ hne h
      rw [inactive_mixed_payoff _ (by simpa only [Function.update_self] using hzero),
        inactive_mixed_payoff _ incumbent_false_mass_zero]
    | true => simp [StrategicGame.mixedExtension, game]

/-- The first player's pure replacement action `true`. -/
public def pureTrue : ProbabilityMeasure Bool := ⟨Measure.dirac true, inferInstance⟩

private lemma pureTrue_mass_ne_zero : (pureTrue : Measure Bool) {true} ≠ 0 := by
  simp [pureTrue]

/-- The pure replacement `true` has expected payoff positive infinity. -/
public theorem pureTrue_lintegral_eq_top :
    (∫⁻ a, ENNReal.ofReal (game.payoff false a)
      ∂productLaw (Function.update incumbent false pureTrue)) = ⊤ :=
  lintegral_payoff_eq_top pureTrue pureTrue_mass_ne_zero

/-- The pure replacement `true` gives a nonintegrable payoff to the first player. -/
public theorem pureTrue_not_integrable :
    ¬ Integrable (game.payoff false) (productLaw (Function.update incumbent false pureTrue)) :=
  not_integrable_of_positive_mass pureTrue pureTrue_mass_ne_zero

/-- The same replacement has totalized real mixed payoff zero. -/
public theorem pureTrue_mixed_payoff_eq_zero :
    game.mixedExtension.payoff false (Function.update incumbent false pureTrue) = 0 :=
  integral_undef pureTrue_not_integrable

/-- The incumbent fails the all-replacements guard at the pure replacement `true`. -/
public theorem not_mixedDeviationsIntegrable : ¬ game.MixedDeviationsIntegrable incumbent :=
  fun h ↦ pureTrue_not_integrable (h false pureTrue)

end MathEconLibTest.GameTheory.MixedDeviationIntegrability
