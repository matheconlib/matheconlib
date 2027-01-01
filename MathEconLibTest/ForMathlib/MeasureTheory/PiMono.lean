/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib.ForMathlib.MeasureTheory.PiMono

/-!
# Public interface of the comparison of product measures

These checks pin the signatures and apply the comparison to independent draws from strata with
different laws and different contamination rates.
-/

set_option linter.privateModule false

open MeasureTheory
open scoped ENNReal

section Signatures

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {μ ν : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]

example {c : ι → ℝ≥0∞} (h : ∀ i, c i • μ i ≤ ν i) :
    (∏ i, c i) • Measure.pi μ ≤ Measure.pi ν :=
  Measure.prod_smul_pi_le_pi h

example (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν :=
  Measure.pi_mono h

end Signatures

/-- In each of finitely many strata, stratum `i` draws from `P i` with probability `1 - ε i` and
from another law `R i` with probability `ε i`. These mixtures are probability laws, and the law of
one independent draw from each stratum is at least `∏ i, (1 - ε i)` times its law without
contamination. -/
example {ι : Type*} [Fintype ι] (P R : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (R i)] {ε : ι → ℝ} (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1) :
    let Q i := ENNReal.ofReal (1 - ε i) • P i + ENNReal.ofReal (ε i) • R i
    (∀ i, IsProbabilityMeasure (Q i)) ∧
      (∏ i, ENNReal.ofReal (1 - ε i)) • Measure.pi P ≤ Measure.pi Q := by
  intro Q
  have hQ (i : ι) : IsProbabilityMeasure (Q i) := by
    refine ⟨?_⟩
    simp only [Q, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hε i).2) (hε i).1]
    simp
  exact ⟨hQ, Measure.prod_smul_pi_le_pi fun i ↦ Measure.le_add_right le_rfl⟩
