/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Public reserve information API and two-report value regression. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Welfare.ReserveInformation QuadraticKnapsack

universe u v

/-! ## API pins -/

noncomputable example : ∀ {S : Type u} {I : Type v} [Fintype S],
    FinDist S → (S → I → ℝ) → I → ℝ :=
  @meanWeight

noncomputable example : ∀ {S : Type u} {I : Type v} [Fintype S] [Fintype I],
    FinDist S → (S → I → ℝ) → (I → ℝ) → (S → I → ℝ) → ℝ :=
  @savings

example : ∀ {S : Type u} {I : Type v} [Fintype S] [Fintype I]
    (d : FinDist S) (η : S → I → ℝ) (v : I → ℝ),
    cost (meanWeight d η) v = d.expect (fun s => cost (η s) v) :=
  @cost_meanWeight

example : ∀ {S : Type u} {I : Type v} [Fintype S] [Fintype I]
    {η : S → I → ℝ} {c : I → ℝ} {X : ℝ} (d : FinDist S),
    (∀ s i, 0 < η s i) → (∀ i, 0 ≤ c i) → 0 ≤ X → X ≤ ∑ i, c i →
      ∃ (v : I → ℝ) (w : S → I → ℝ), IsOptimal (meanWeight d η) c X v ∧
        ∀ s, IsOptimal (η s) c X (w s) :=
  @exists_optima

example : ∀ {S : Type u} {I : Type v} [Fintype S] [Fintype I]
    {d : FinDist S} {η : S → I → ℝ} {c v : I → ℝ} {w : S → I → ℝ} {X : ℝ},
    IsOptimal (meanWeight d η) c X v → (∀ s, IsOptimal (η s) c X (w s)) →
    ∀ fee : ℝ,
      (∃ u : S → I → ℝ, (∀ s, IsFeasible c X (u s)) ∧
        ∀ z, IsFeasible c X z →
          fee + d.expect (fun s => cost (η s) (u s)) ≤ d.expect (fun s => cost (η s) z)) ↔
        fee ≤ savings d η v w :=
  @fee_iff

example : ∀ {S : Type u} {I : Type v} [Fintype S] [Fintype I]
    {c v : I → ℝ} {w : S → I → ℝ} {X : ℝ} (d : FinDist S) (η : S → I → ℝ),
    IsFeasible c X v → (∀ s, IsFeasible c X (w s)) → ∀ μ : S → ℝ,
    savings d η v w = d.expect (fun s =>
      (∑ i, η s i * (v i - w s i) ^ 2) +
        2 * ∑ i, (μ s - η s i * w s i) * (w s i - v i)) :=
  @value_eq

example : ∀ {S : Type u} {I : Type v} [Fintype S] [Fintype I]
    {η : S → I → ℝ} {c v : I → ℝ} {w : S → I → ℝ} {X : ℝ} (d : FinDist S),
    (∀ s i, 0 < η s i) → IsFeasible c X v → (∀ s, IsOptimal (η s) c X (w s)) →
    d.expect (fun s => ∑ i, η s i * (v i - w s i) ^ 2) ≤ savings d η v w :=
  @reallocation_le_savings

example : ∀ {S : Type u} {I : Type v} [Fintype S] [Fintype I]
    {d : FinDist S} {η : S → I → ℝ} {c v : I → ℝ} {w : S → I → ℝ} {X : ℝ},
    (∀ s i, 0 < η s i) → IsOptimal (meanWeight d η) c X v →
    (∀ s, IsOptimal (η s) c X (w s)) →
    (0 < savings d η v w ↔ ∃ s t, 0 < d.pmf s ∧ 0 < d.pmf t ∧ w s ≠ w t) :=
  @value_pos_iff

/-! ## Two equiprobable reports with reversed damage weights -/

namespace ReserveInformationTest

private noncomputable def reports : FinDist Bool := FinDist.uniform

private def weights (s i : Bool) : ℝ := if s = i then 3 else 1

private noncomputable def fixed : Bool → ℝ := fun _ => 1 / 2

private noncomputable def contingent (s i : Bool) : ℝ := if s = i then 1 / 4 else 3 / 4

private theorem mean_eq (i : Bool) : meanWeight reports weights i = 2 := by
  cases i <;> norm_num [meanWeight, reports, weights, FinDist.expect_eq_sum, FinDist.uniform_pmf,
    Fintype.sum_bool, smul_eq_mul]

private theorem fixed_optimal :
    IsOptimal (meanWeight reports weights) (fun _ => 1) 1 fixed := by
  have hm (i : Bool) : 0 < meanWeight reports weights i := by rw [mean_eq]; norm_num
  apply (isOptimal_iff hm (fun _ => zero_le_one)).mpr
  refine ⟨1, by norm_num, ?_, ?_⟩
  · norm_num [clipped, mean_eq, Fintype.sum_bool]
  · funext i
    norm_num [clipped, mean_eq, fixed]

private theorem contingent_optimal (s : Bool) :
    IsOptimal (weights s) (fun _ => 1) 1 (contingent s) := by
  have hp (i : Bool) : 0 < weights s i := by unfold weights; split <;> norm_num
  apply (isOptimal_iff hp (fun _ => zero_le_one)).mpr
  refine ⟨3 / 4, by norm_num, ?_, ?_⟩
  · cases s <;> norm_num [clipped, weights, Fintype.sum_bool]
  · funext i
    cases s <;> cases i <;> norm_num [clipped, weights, contingent]

private theorem savings_eq :
    savings reports weights fixed contingent = 1 / 4 := by
  have hfixed : cost (meanWeight reports weights) fixed = 1 := by
    norm_num [cost, mean_eq, fixed, Fintype.sum_bool]
  rw [savings, hfixed]
  norm_num [cost, contingent, reports, weights, FinDist.expect_eq_sum,
    FinDist.uniform_pmf, Fintype.sum_bool, smul_eq_mul]

example : IsOptimal (meanWeight reports weights) (fun _ => 1) 1 fixed ∧
    (∀ s, IsOptimal (weights s) (fun _ => 1) 1 (contingent s)) ∧
    savings reports weights fixed contingent = 1 / 4 :=
  ⟨fixed_optimal, contingent_optimal, savings_eq⟩

example (fee : ℝ) :
    (∃ u : Bool → Bool → ℝ, (∀ s, IsFeasible (fun _ => 1) 1 (u s)) ∧
      ∀ z, IsFeasible (fun _ => 1) 1 z →
        fee + reports.expect (fun s => cost (weights s) (u s)) ≤
          reports.expect (fun s => cost (weights s) z)) ↔ fee ≤ 1 / 4 := by
  rw [fee_iff fixed_optimal contingent_optimal, savings_eq]

end ReserveInformationTest
