/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.OutageStudy
public import MathEconLibTest.Optimization.SharedOutage
import Mathlib.Tactic.NormNum

/-!
# Pricing a study of a shared feeder

Each site fails half the time. The existing outages coincide or alternate,
with equal prior weight. The proposed design always alternates. Unit demand,
a price of 12 and four periods give conditional capital thresholds 24 and 0.
-/

@[expose] public noncomputable section

namespace MathEconLibTest.OutageStudy

open MathEconLib.Probability MathEconLib.Optimization.OutageStudy
open MathEconLib.Optimization.SharedOutage MathEconLibTest.SharedOutage

/-- A symmetric study whose report is correct three quarters of the time. -/
def noisy (t : Bool) : FinDist Bool :=
  FinDist.mixture ⟨3 / 4, by constructor <;> norm_num⟩ (FinDist.pure t) (FinDist.pure (!t))

/-- Incremental value of changing dependence before the construction charge. -/
def gain := threshold outages (fun _ ↦ outages false) (fun _ ↦ 1) 1 1 12 4 0 0

private theorem cell (s : Bool) (b : Bool × Bool) :
    (outages s) b = if (b.1 == b.2) = s then 1 / 2 else 0 := rfl

private theorem gain_eq (s : Bool) : gain s = if s then 24 else 0 := by
  cases s <;> norm_num [gain, threshold, joint, overlap, cell]

-- Both studies start with the same prior.
example : FinDist.finMixture FinDist.uniform noisy = FinDist.uniform := by
  apply FinDist.ext
  intro s
  simp only [FinDist.finMixture_pmf, Fintype.sum_bool, noisy, FinDist.mixture_pmf,
    FinDist.pure_pmf, FinDist.uniform_pmf]
  cases s <;> norm_num [Fintype.card_bool]

example (s : Bool) : firstRate (outages s) = firstRate (outages false) ∧
    secondRate (outages s) = secondRate (outages false) := by
  cases s <;> norm_num [firstRate, secondRate, cell]

example : fee FinDist.uniform gain 12 = 6 := by
  norm_num [fee, FinDist.expect_eq_sum, Fintype.sum_bool, Fintype.card_bool, gain_eq]

example : fee FinDist.uniform (fun t ↦ (noisy t).expect gain) 12 = 3 := by
  simp only [noisy, FinDist.expect_mixture, FinDist.expect_pure]
  norm_num [fee, FinDist.expect_eq_sum, Fintype.sum_bool, Fintype.card_bool, gain_eq]

example : fee FinDist.uniform gain 0 = 0 ∧ fee FinDist.uniform gain 25 = 0 := by
  norm_num [fee, FinDist.expect_eq_sum, Fintype.sum_bool, Fintype.card_bool, gain_eq]

end MathEconLibTest.OutageStudy
