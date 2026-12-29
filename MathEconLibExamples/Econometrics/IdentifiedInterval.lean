/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.RomanoShaikh.Coverage
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp

/-!
# Subsampling inference for interval-valued observations

An observation records lower and upper bounds on an outcome. If their population
means are L and U, the moment inequalities L - θ ≤ 0 and θ - U ≤ 0 identify [L,U].
The parameter lies in [0,1], as for a mean participation rate. The statistic
uses sample means and square-root normalization. Compactness of the parameter
interval gives global boundedness. Its supremum over
the identified interval is the larger endpoint statistic, so oracle
measurability requires no measurable selection over an uncountable set.

The coverage application assumes the oracle limiting law and quantile regularity;
this example proves neither a central limit theorem nor those assumptions.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
open MathEconLib.Statistics.RomanoShaikh

namespace MathEconLib.Examples.Econometrics.IdentifiedInterval

/-- A bounded economic parameter, such as a mean participation rate. -/
abbrev Parameter := Set.Icc (0 : ℝ) 1

/-- The population moment inequalities identify the entire interval. -/
theorem identified_eq (L U : Parameter) :
    {θ : Parameter | (L : ℝ) - θ ≤ 0 ∧ (θ : ℝ) - U ≤ 0} = Set.Icc L U := by
  ext θ
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, sub_nonpos]
  rfl

/-- Sample means of the observed lower and upper bounds. -/
def lowerMean {n : ℕ} (x : Fin n → ℝ × ℝ) : ℝ := (∑ i, (x i).1) / n

def upperMean {n : ℕ} (x : Fin n → ℝ × ℝ) : ℝ := (∑ i, (x i).2) / n

/-- The normalized maximum sample moment violation on the real line. -/
def violation : Score (ℝ × ℝ) ℝ := fun n x θ =>
  Real.sqrt n * max 0 (max (lowerMean x - θ) (θ - upperMean x))

/-- The statistic on the compact parameter space. -/
def statistic : Score (ℝ × ℝ) Parameter := fun n x θ => violation n x θ

/-- Every interior statistic is dominated by an endpoint statistic. -/
theorem statistic_le_endpoints {L U θ : ℝ} (hθ : θ ∈ Set.Icc L U)
    (n : ℕ) (x : Fin n → ℝ × ℝ) :
    violation n x θ ≤ max (violation n x L) (violation n x U) := by
  rcases le_total (lowerMean x - L) (U - upperMean x) with h | h
  · apply le_trans ?_ (le_max_right _ _)
    unfold violation
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply max_le_max_left
    apply max_le
    · exact (sub_le_sub_left hθ.1 _).trans (h.trans (le_max_right _ _))
    · exact (sub_le_sub_right hθ.2 _).trans (le_max_right _ _)
  · apply le_trans ?_ (le_max_left _ _)
    unfold violation
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply max_le_max_left
    apply max_le
    · exact (sub_le_sub_left hθ.1 _).trans (le_max_left _ _)
    · exact (sub_le_sub_right hθ.2 _).trans (h.trans (le_max_left _ _))

/-- An explicit finite formula for the supremum over the true interval. -/
theorem supremum_eq {L U : Parameter} (hLU : L ≤ U) (n : ℕ) (x : Fin n → ℝ × ℝ) :
    supremum statistic (Set.Icc L U) n x = max (statistic n x L) (statistic n x U) := by
  have hne : (Set.Icc L U).Nonempty := ⟨L, le_rfl, hLU⟩
  have hb : BddAbove (statistic n x '' Set.Icc L U) :=
    ⟨max (statistic n x L) (statistic n x U), by
      rintro _ ⟨θ, hθ, rfl⟩
      exact statistic_le_endpoints hθ n x⟩
  apply le_antisymm
  · apply csSup_le (hne.image _)
    rintro _ ⟨θ, hθ, rfl⟩
    exact statistic_le_endpoints hθ n x
  · exact max_le (le_csSup hb ⟨L, ⟨le_rfl, hLU⟩, rfl⟩)
      (le_csSup hb ⟨U, ⟨hLU, le_rfl⟩, rfl⟩)

/-- Nonemptiness, global boundedness and oracle measurability are proved here. -/
theorem regular {L U : Parameter} (hLU : L ≤ U) : Regular statistic (Set.Icc L U) where
  nonempty := ⟨L, le_rfl, hLU⟩
  bounded n x := ⟨max (violation n x 0) (violation n x 1), by
    rintro _ ⟨θ, rfl⟩
    exact statistic_le_endpoints θ.property n x⟩
  measurable n := by
    have heq : supremum statistic (Set.Icc L U) n =
        fun x => max (statistic n x L) (statistic n x U) :=
      funext (supremum_eq hLU n)
    rw [heq]
    unfold statistic violation lowerMean upperMean
    fun_prop

/-- A strict population gap gives at least two distinct identified values. -/
theorem non_singleton {L U : Parameter} (hLU : L < U) :
    ∃ θ₁ ∈ Set.Icc L U, ∃ θ₂ ∈ Set.Icc L U, θ₁ ≠ θ₂ :=
  ⟨L, ⟨le_rfl, hLU.le⟩, U, ⟨hLU.le, le_rfl⟩, ne_of_lt hLU⟩

/-- Simultaneous subsampling coverage of a non-singleton identified interval.
The weak limit is an explicit premise, not a consequence asserted by this example. -/
theorem coverage {Ω : Type*} [MeasurableSpace Ω] (P : Sample Ω (ℝ × ℝ))
    {L U : Parameter} (hLU : L < U) {b : ℕ → ℕ} (hb : BlockRate b)
    (F : ProbabilityMeasure ℝ)
    (hweak : Tendsto (oracleLaw P statistic (regular hLU.le)) atTop (𝓝 F))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      Guarantees P statistic (Set.Icc L U) n (b n) p ε :=
  pointwise P (regular hLU.le) hb F hweak hp0 hp1 hq hcont

end MathEconLib.Examples.Econometrics.IdentifiedInterval
