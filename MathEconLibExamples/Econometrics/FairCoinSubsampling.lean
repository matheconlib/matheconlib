/-
Copyright (c) 2026 Victor H. Aguiar, jingyuanli-hk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, jingyuanli-hk
-/
module

public import MathEconLibExamples.Econometrics.SubsampleMean
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-!
# Fair-coin applications of both subsampling mean intervals

Independent fair ±1 draws have a finite second moment and positive variance.
The two final theorems apply the all-subsets and partition mean coverage results
at 95% with the square-root block schedule.

The construction and proofs were supplied by `jingyuanli-hk` in the
[review of PR #748](https://github.com/matheconlib/matheconlib/pull/748#pullrequestreview-6518300992).
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open MathEconLib.Statistics MathEconLib.Statistics.Subsampling
open MathEconLib.Examples.Econometrics.SubsampleMean

namespace MathEconLib.Examples.Econometrics.FairCoinSubsampling

/-- The fair distribution on two outcomes. -/
noncomputable def coin : Measure Bool :=
  (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false

instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

local instance (b : Bool) : IsFiniteMeasure ((2 : ENNReal)⁻¹ • Measure.dirac b) :=
  Measure.smul_finite _ (by simp)

/-- Encode the coin outcomes as real values ±1. -/
def pay (b : Bool) : ℝ := if b then 1 else -1

/-- Every coordinate has the same fair ±1 law. -/
theorem coin_law (j : ℕ) :
    (Measure.infinitePi fun _ : ℕ => coin).map (fun ω => pay (ω j)) = coin.map pay := by
  have h := Measure.map_map (μ := Measure.infinitePi fun _ : ℕ => coin) (g := pay)
    (f := fun ω : ℕ → Bool => ω j) Measurable.of_discrete (measurable_pi_apply j)
  have e : (Measure.infinitePi fun _ : ℕ => coin).map (fun ω => ω j) = coin :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => coin) j).map_eq
  rw [e] at h
  exact h.symm

/-- A concrete infinite iid sample of fair ±1 draws. -/
noncomputable def fair : Sample (ℕ → Bool) ℝ where
  μ := Measure.infinitePi fun _ => coin
  probability := inferInstance
  X i ω := pay (ω i)
  measurable i := (Measurable.of_discrete (f := pay)).comp (measurable_pi_apply i)
  independent := iIndepFun_infinitePi (X := fun _ => pay) fun _ => Measurable.of_discrete
  identical i := by
    exact ⟨((Measurable.of_discrete (f := pay)).comp (measurable_pi_apply i)).aemeasurable,
      ((Measurable.of_discrete (f := pay)).comp (measurable_pi_apply 0)).aemeasurable,
      (coin_law i).trans (coin_law 0).symm⟩

/-- Bounded payoffs have finite second moment. -/
theorem fair_memLp : MemLp (fair.X 0) 2 fair.μ :=
  MemLp.of_bound (fair.measurable 0).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      change ‖pay (ω 0)‖ ≤ 1
      cases ω 0 <;> simp [pay])

/-- The fair ±1 sample has positive variance. -/
theorem fair_var : 0 < Var[fair.X 0; fair.μ] := by
  have hmap : fair.μ.map (fair.X 0) = coin.map pay := coin_law 0
  have h1 : Var[fair.X 0; fair.μ] = Var[pay; coin] := by
    rw [← variance_id_map (fair.measurable 0).aemeasurable, hmap,
      variance_id_map Measurable.of_discrete.aemeasurable]
  have hmean : ∫ b, pay b ∂coin = 0 := by
    unfold coin
    rw [integral_add_measure .of_finite .of_finite]
    simp [pay]
  rw [h1, variance_eq_integral Measurable.of_discrete.aemeasurable, hmean]
  unfold coin
  rw [integral_add_measure .of_finite .of_finite]
  norm_num [pay]

/-- The all-subsets interval has asymptotic coverage at least 95%. -/
theorem fair_interval_coverage (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
    19 / 20 - ε ≤ fair.μ.real {ω | |mean n (fair.data n ω) - ∫ ω, fair.X 0 ω ∂fair.μ| ≤
      centeredRadius fair mean (fun k => Real.sqrt (k : ℝ)) n n.sqrt (19 / 20) ω} :=
  mean_interval_coverage_of_pos fair fair_memLp fair_var sqrt_blockRate
    (by norm_num) (by norm_num) ε hε

/-- The partition interval has asymptotic coverage at least 95%. -/
theorem fair_partition_coverage (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
    19 / 20 - ε ≤ fair.μ.real {ω | |mean n (fair.data n ω) - ∫ ω, fair.X 0 ω ∂fair.μ| ≤
      partitionRadius fair mean (fun k => Real.sqrt (k : ℝ)) n n.sqrt (19 / 20) ω} :=
  mean_partition_coverage fair fair_memLp fair_var sqrt_blockRate
    (by norm_num) (by norm_num) ε hε

end MathEconLib.Examples.Econometrics.FairCoinSubsampling
