/-
Copyright (c) 2026 Victor H. Aguiar, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Yuanhongde Wang
-/
module

import MathEconLibExamples.GeneralEquilibrium.PureExchange.Welfare

/-!
# Pure-exchange example regressions

The canonical two-household example supplies the preference and all regularity proofs.
These checks retain exact clearing and nonunique full-budget demand without copying that model.
-/

set_option linter.privateModule false

open scoped BigOperators
open MathEconLib.RevealedPreference MathEconLib.GeneralEquilibrium.PureExchange
open MathEconLib.GeneralEquilibrium.PureExchange.Examples.Linear

example :
    ∃ (p : Bundle 2) (x : Fin 2 → Orthant 2),
      IsWalrasianEquilibrium endowment (fun _ => sumPreference) p x ∧
      (∑ k, p k) = 1 ∧ (∀ k, 0 < p k) ∧
      (∀ i, dot p (x i).val = 1) ∧ (∀ k, ∑ i, (x i).val k = 2) :=
  exists_equilibrium

example :
    leftChoice ≠ rightChoice ∧
      leftChoice ∈ demand sumPreference (1 : Bundle 2) halfPrice ∧
      rightChoice ∈ demand sumPreference (1 : Bundle 2) halfPrice ∧
      sumPreference.le leftChoice rightChoice ∧ sumPreference.le rightChoice leftChoice :=
  distinct_tied_demand

example : ¬ (demand sumPreference (1 : Bundle 2) halfPrice).Subsingleton :=
  demand_not_subsingleton

open MathEconLib.Welfare MathEconLib.Preferences
open MathEconLib.GeneralEquilibrium.PureExchange.Examples.Welfare

example :
    ∃ (p : Bundle 2) (x : Fin 2 → Orthant 2),
      IsWalrasianEquilibrium endowment (fun _ => sumPreference) p x ∧
      IsParetoEfficient (allocationPreferences (fun _ : Fin 2 => sumPreference))
        (feasibleAllocations endowment) x :=
  linear_exists_efficient

example :
    IsParetoEfficient (allocationPreferences (fun _ : Fin 1 => firstPreference))
      (feasibleAllocations zeroEndowment) zeroAllocation :=
  zeroPrice_equilibrium.isParetoEfficient (fun _ => firstPreference_lns)

example :
    zeroPrice 1 = 0 ∧
      ¬ (∀ {x y : Orthant 2}, x.val < y.val → firstPreference.toPreference.lt x y) :=
  ⟨zeroPrice_second, firstPreference_not_strongMono⟩

example :
    IsWeaklyParetoEfficient (allocationPreferences satiatedPreference)
      (feasibleAllocations endowment) satiatedAllocation ∧
    ¬ IsParetoEfficient (allocationPreferences satiatedPreference)
      (feasibleAllocations endowment) satiatedAllocation :=
  satiated_weak_not_full

-- Give the indifferent household zero income. Even with pooling it cannot receive
-- any goods at unit prices without hurting the other household.
example (y : Fin 2 → Orthant 2)
    (hpool : (∑ i, dot 1 (y i).val) ≤ dot 1 unitBundle.val)
    (hkeep : sumPreference.le unitBundle (y 1)) :
    (y 0).val = 0 := by
  let x : Fin 2 → Orthant 2 := fun i => if i = 0 then ⟨0, le_rfl⟩ else unitBundle
  let e : Fin 2 → Bundle 2 := fun i => (x i).val
  have hx : ∀ i, x i ∈ demand (satiatedPreference i) (e i) 1 := by
    intro i
    refine ⟨show dot 1 (x i).val ≤ dot 1 (e i) from le_rfl, ?_⟩
    intro z hz
    fin_cases i
    · exact show (0 : ℝ) ≤ 0 from le_rfl
    · exact hz
  have hP : ∀ i, 0 < dot 1 (e i) → IsLocallyNonsatiated (satiatedPreference i) := by
    intro i hi
    fin_cases i
    · simp [e, x] at hi
    · exact isLocallyNonsatiated_of_strongMono (by decide) sumPreference
        sumPreference_regularity.strong_mono
  have hd := (forall_mem_demand_iff_pooled_budget_and_unanimousPreference
    (fun _ => by norm_num) hx hP y).mpr (by
      constructor
      · simpa [Fin.sum_univ_succ, e, x] using hpool
      · intro i
        fin_cases i
        · exact show (0 : ℝ) ≤ 0 from le_rfl
        · exact hkeep)
  have hzero : dot 1 (y 0).val ≤ dot 1 (0 : Bundle 2) := (hd 0).1
  by_contra hne
  exact (not_lt_of_ge hzero) (dot_strictlyIncreasing_of_pos (fun _ => by norm_num)
    (strictDominates_iff_lt.mpr (lt_of_le_of_ne (y 0).property (Ne.symm hne))))

-- At positive income the same indifferent household can fund a strict gain.
-- The transfer fits the pool and is unanimously weakly preferred, but is not demand.
example :
    (∑ i, dot 1 (satiatedTransfer i).val) ≤ (∑ i, dot 1 (endowment i)) ∧
    (unanimousPreference (allocationPreferences satiatedPreference)).le
      satiatedAllocation satiatedTransfer ∧
    ¬ (∀ i, satiatedTransfer i ∈ demand (satiatedPreference i) (endowment i) 1) := by
  obtain ⟨hweak, i, hstrict⟩ := satiatedTransfer_improves
  refine ⟨?_, hweak, fun hd => hstrict.2 (satiated_equilibrium.optimal i _ (hd i).1)⟩
  norm_num [dot, dotProduct, Fin.sum_univ_succ, satiatedTransfer, endowment]

-- Equal endowments let us compare any two equally large groups without solving for prices.
example (S T : Finset (Fin 2)) (hc : S.card = T.card) :
    ∃ (p : Bundle 2) (x : Fin 2 → Orthant 2),
      IsWalrasianEquilibrium endowment (fun _ => sumPreference) p x ∧
      ∀ y : S → Orthant 2, (∑ i : S, (y i).val) ≤ (∑ j : T, (x j).val) →
        ¬ ParetoImprovement (allocationPreferences fun _ : S => sumPreference)
          (fun i => x i) y := by
  obtain ⟨p, x, h, _⟩ := exists_equilibrium
  refine ⟨p, x, h, fun y hy => h.not_paretoImprovement_of_group_redistribution S T ?_ ?_ hy⟩
  · exact fun _ _ => isLocallyNonsatiated_of_strongMono (by decide) sumPreference
      sumPreference_regularity.strong_mono
  · simp [endowment, hc]

-- At half prices and unit coefficients, two additional utility units cost one dollar.
example (x : Unit → Orthant 2)
    (hx : ∀ i, x i ∈ demand sumPreference (1 : Bundle 2) halfPrice) :
    IsLeast {c : ℝ | ∃ y : Unit → Orthant 2,
        (∀ i, dot 1 (x i).val + 2 ≤ dot 1 (y i).val) ∧
        ∑ i, dot halfPrice (y i).val = c} 2 := by
  have hp : ∀ j, 0 < halfPrice j := by intro j; fin_cases j <;> norm_num [halfPrice]
  have hβ : IsGreatest (Set.range fun j => (1 : Bundle 2) j / halfPrice j) 2 := by
    refine ⟨⟨0, by norm_num [halfPrice]⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    fin_cases j <;> norm_num [halfPrice]
  convert isLeast_pooled_expenditure (e := fun _ => 1) (x := x) hp (fun _ => 1)
    (β := fun _ => 2) (Δ := fun _ => 2) (fun _ => hβ) (fun _ => by norm_num)
    (fun _ => by norm_num) hx using 1
  norm_num [dot, dotProduct, Fin.sum_univ_two, halfPrice]
