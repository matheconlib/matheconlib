/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.RamseySavings
import Mathlib.Tactic

/-! Exact two-capital investment threshold, trial-value certificate,
and an affordability boundary that invalidates the closed form. -/

@[expose] public noncomputable section
namespace MathEconLibTest.RamseySavings

open MathEconLib.DynamicProgramming MathEconLibExamples.RamseySavings NNReal

/-- Low installed capital yields one unit; high capital yields three. -/
def resources : Bool → ℝ
  | false => 1
  | true => 3

/-- The low next capital is free, the high next capital costs one. -/
def cost : Bool → ℝ
  | false => 0
  | true => 1

/-- Both capital choices are feasible from both resource states. -/
theorem full : ∀ k j, cost j ≤ resources k := by
  intro k j
  cases k <;> cases j <;> norm_num [cost, resources]

/-- The common-price, fully affordable capital economy. -/
def economy : FiniteDecisionProblem Bool Bool :=
  model resources cost id (fun k => ⟨false, full k false⟩)

/-- The exact high-minus-low investment score is twice the discount
minus one, at every state and for every discount below one. Thus the
choice reverses at one half, not at the static current-payoff comparison. -/
theorem exact_threshold (β : ℝ≥0) (hβ : β < 1) (k : Bool) :
    economy.objective β (economy.valueFunction β hβ) k true -
      economy.objective β (economy.valueFunction β hβ) k false = 2 * (β : ℝ) - 1 := by
  obtain ⟨a, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset Bool)
    (reducedScore resources cost β) ⟨false, Finset.mem_univ _⟩
  have hv : economy.valueFunction β hβ =
      fun k => resources k + reducedScore resources cost β a / (1 - (β : ℝ)) :=
    full_affordability_value resources cost _ full β hβ a fun j => hm j (Finset.mem_univ j)
  rw [hv]
  simp only [economy, model, FiniteDecisionProblem.objective, consumption, id_eq, cost, resources]
  ring

/-- Investment beats the low capital choice precisely at discounts
weakly above one half. Equality allows a tie. -/
theorem high_beats_low_iff (β : ℝ≥0) (hβ : β < 1) (k : Bool) :
    economy.objective β (economy.valueFunction β hβ) k false ≤
      economy.objective β (economy.valueFunction β hβ) k true ↔ (1 / 2 : ℝ) ≤ (β : ℝ) := by
  have h := exact_threshold β hβ k
  constructor <;> intro hc <;> linarith

/-- At the threshold the exact Bellman values are two and four. -/
theorem value_at_half :
    economy.valueFunction (1 / 2) (by norm_num) = fun k => resources k + 1 := by
  have hv : economy.valueFunction (1 / 2) (by norm_num) =
      fun k => resources k + reducedScore resources cost (1 / 2) false /
        (1 - ((1 / 2 : ℝ≥0) : ℝ)) :=
    full_affordability_value resources cost _ full _ _ false (by
      intro j
      cases j <;> norm_num [reducedScore, resources, cost])
  rw [hv]
  funext k
  norm_num [reducedScore, resources, cost]

/-- A constant residual shift need not vanish to certify the exact
continuation comparison. Here the trial table is one unit too low. -/
theorem constant_residual (k : Bool) :
    resources k - economy.bellman (1 / 2) resources k = -(1 / 2 : ℝ) := by
  have hb : economy.bellman (1 / 2) resources k =
      economy.objective (1 / 2) resources k false := by
    apply economy.bellman_eq_of_isMax
    · simp [economy, model, full]
    · intro j _
      cases k <;> cases j <;> norm_num [economy, model, FiniteDecisionProblem.objective,
        resources, cost, consumption]
  rw [hb]
  cases k <;> norm_num [economy, model, FiniteDecisionProblem.objective, resources,
    cost, consumption]

/-- Actual native relative-residual certificate recovers the continuation
gap even without solving the value function. -/
theorem trial_tradeoff_exact (a b : Bool) :
    |(1 / 2 : ℝ) * (resources a - resources b) - (1 / 2 : ℝ) *
      (economy.valueFunction (1 / 2) (by norm_num) a -
        economy.valueFunction (1 / 2) (by norm_num) b)| ≤ 0 := by
  have hr (x y : Bool) : (resources x - economy.bellman (1 / 2) resources x) -
      (resources y - economy.bellman (1 / 2) resources y) ≤ 0 := by
    rw [constant_residual, constant_residual]
    norm_num
  have h := tradeoff_error_bound resources cost id (fun k => ⟨false, full k false⟩)
    (1 / 2) (by norm_num) resources 0 hr a b
  simpa [economy] using h

/-- Low installed capital now yields zero and cannot finance investment. -/
def scarceResources : Bool → ℝ
  | false => 0
  | true => 3

/-- The low next capital remains feasible from either state. -/
theorem low_available (k : Bool) : cost false ≤ scarceResources k := by
  cases k <;> norm_num [cost, scarceResources]

/-- Budget-constrained economy with the same high-state resources. -/
def scarceEconomy : FiniteDecisionProblem Bool Bool :=
  model scarceResources cost id (fun k => ⟨false, low_available k⟩)

/-- In the constrained economy, high capital has strictly positive
continuation value but is not purchasable from low capital. -/
theorem investment_unaffordable : true ∉ scarceEconomy.feasible false := by
  intro h
  have hc := (mem_menu_iff scarceResources cost id
    (fun k => ⟨false, low_available k⟩) false true).mp h
  norm_num [consumption, scarceResources, cost] at hc

/-- The constrained exact value table. -/
def scarceValue : Bool → ℝ
  | false => 0
  | true => 4

/-- The constrained value table solves the actual feasible Bellman problem. -/
theorem scarce_fixed : scarceEconomy.bellman (1 / 2) scarceValue = scarceValue := by
  funext k
  cases k
  · calc
      scarceEconomy.bellman (1 / 2) scarceValue false =
          scarceEconomy.objective (1 / 2) scarceValue false false := by
        apply scarceEconomy.bellman_eq_of_isMax
        · apply (mem_menu_iff scarceResources cost id
            (fun k => ⟨false, low_available k⟩) false false).mpr
          norm_num [consumption, scarceResources, cost]
        · intro b hb
          cases b
          · exact le_rfl
          · exact (investment_unaffordable hb).elim
      _ = scarceValue false := by
        norm_num [scarceEconomy, model, FiniteDecisionProblem.objective, scarceValue,
          scarceResources, cost, consumption]
  · calc
      scarceEconomy.bellman (1 / 2) scarceValue true =
          scarceEconomy.objective (1 / 2) scarceValue true true := by
        apply scarceEconomy.bellman_eq_of_isMax
        · apply (mem_menu_iff scarceResources cost id
            (fun k => ⟨false, low_available k⟩) true true).mpr
          norm_num [consumption, scarceResources, cost]
        · intro b _
          cases b <;> norm_num [scarceEconomy, model, FiniteDecisionProblem.objective,
            scarceValue, scarceResources, cost, consumption]
      _ = scarceValue true := by
        norm_num [scarceEconomy, model, FiniteDecisionProblem.objective, scarceValue,
          scarceResources, cost, consumption]

/-- Dropping full affordability invalidates the common additive
resource-shift formula. No constant can fit both true state values. -/
theorem no_common_resource_shift :
    ¬ ∃ C : ℝ, scarceEconomy.valueFunction (1 / 2) (by norm_num) =
      fun k => scarceResources k + C := by
  rintro ⟨C, hC⟩
  have hv := (scarceEconomy.eq_valueFunction (1 / 2) (by norm_num) scarce_fixed).symm
  rw [hv] at hC
  have h₀ := congrFun hC false
  have h₁ := congrFun hC true
  norm_num [scarceValue, scarceResources] at h₀ h₁
  linarith

end MathEconLibTest.RamseySavings
