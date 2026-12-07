/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.GeneralEquilibrium.PureExchange.Linear

import Mathlib.Tactic.FinCases

/-!
# Welfare at competitive allocations

The existing linear economy exercises the full welfare theorem via strong monotonicity.
A second economy has a genuinely zero-priced good: the household values only the first
coordinate. Relative local nonsatiation suffices even though strong monotonicity fails.
-/

@[expose] public section

open scoped BigOperators
open MathEconLib.Preferences MathEconLib.RevealedPreference MathEconLib.Welfare

namespace MathEconLib.GeneralEquilibrium.PureExchange.Examples.Welfare

/-- The existing linear exchange economy has an efficient competitive allocation. -/
theorem linear_exists_efficient :
    ∃ (p : Bundle 2) (x : Fin 2 → Orthant 2),
      IsWalrasianEquilibrium Linear.endowment (fun _ => Linear.sumPreference) p x ∧
      IsParetoEfficient (allocationPreferences (fun _ : Fin 2 => Linear.sumPreference))
        (feasibleAllocations Linear.endowment) x := by
  obtain ⟨p, x, heq, _, _, _, _⟩ := Linear.exists_equilibrium
  exact ⟨p, x, heq, heq.isParetoEfficient (fun _ =>
    isLocallyNonsatiated_of_strongMono (by decide) Linear.sumPreference
      Linear.sumPreference_regularity.strong_mono)⟩

/-- The second commodity has no value to the household. -/
noncomputable def firstPreference : CompletePreference (Orthant 2) :=
  CompletePreference.ofUtility (fun x => x.val 0)

/-- One unit of each commodity. -/
def unitBundle : Orthant 2 := ⟨1, by intro k; norm_num⟩

/-- The first commodity is priced at one; the second is free. -/
def zeroPrice : Bundle 2 := ![1, 0]

def zeroEndowment : Fin 1 → Bundle 2 := fun _ => unitBundle.val

def zeroAllocation : Fin 1 → Orthant 2 := fun _ => unitBundle

theorem firstPreference_lns : IsLocallyNonsatiated firstPreference := by
  apply isLocallyNonsatiated_of_uniformIncrease
  intro x y δ hδ hy
  change x.val 0 ≤ y.val 0 ∧ ¬ y.val 0 ≤ x.val 0
  rw [hy 0]
  constructor <;> linarith

/-- Full-budget optimality still holds when one good has a zero price. -/
theorem zeroPrice_equilibrium :
    IsWalrasianEquilibrium zeroEndowment (fun _ => firstPreference)
      zeroPrice zeroAllocation := by
  refine ⟨fun _ => unitBundle.property, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [zeroPrice]
  · intro h
    have hk := congrFun h (0 : Fin 2)
    norm_num [zeroPrice] at hk
  · intro i
    change dot zeroPrice unitBundle.val ≤ dot zeroPrice unitBundle.val
    exact le_rfl
  · intro i y hy
    change y.val 0 ≤ unitBundle.val 0
    change dot zeroPrice y.val ≤ dot zeroPrice unitBundle.val at hy
    simpa [zeroPrice, dot, dotProduct, Fin.sum_univ_succ] using hy
  · rfl

/-- Full efficiency does not require strictly positive prices. -/
theorem zeroPrice_efficient :
    IsParetoEfficient (allocationPreferences (fun _ : Fin 1 => firstPreference))
      (feasibleAllocations zeroEndowment) zeroAllocation :=
  zeroPrice_equilibrium.isParetoEfficient (fun _ => firstPreference_lns)

theorem zeroPrice_second : zeroPrice 1 = 0 := by
  norm_num [zeroPrice]

/-- An increase only in the free good disproves strong monotonicity. -/
theorem firstPreference_not_strongMono :
    ¬ (∀ {x y : Orthant 2}, x.val < y.val → firstPreference.toPreference.lt x y) := by
  intro h
  let y : Orthant 2 := ⟨![1, 2], by intro k; fin_cases k <;> norm_num⟩
  have hlt : unitBundle.val < y.val := by
    apply lt_iff_le_and_ne.mpr
    refine ⟨?_, ?_⟩
    · intro k
      fin_cases k <;> norm_num [unitBundle, y]
    · intro he
      have hk := congrFun he (1 : Fin 2)
      norm_num [unitBundle, y] at hk
  have hs := h hlt
  exact hs.2 (by change y.val 0 ≤ unitBundle.val 0; norm_num [y, unitBundle])

end MathEconLib.GeneralEquilibrium.PureExchange.Examples.Welfare
