/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.Flow
import Mathlib.Tactic

/-!
# A three-alternative test of random utility

A consumer chooses option one over zero, then chooses zero when option two enters.
The change gives a negative Block–Marschak coefficient. The example applies both
the full-menu and the flow characterizations to the same rule. A point mass on the
order zero, one, two gives a feasible flow even when only some menus are observed.
-/

@[expose] public section

namespace MathEconLib.Examples.StochasticFlow

open MathEconLib.Probability MathEconLib.Choice.Stochastic
open Menus FullMenus RandomUtility

/-- Choose 1 from {0,1}; choose 0 from any other menu containing it. -/
noncomputable def reversal : FullRule (Fin 3) := fun A =>
  if h : A.val.val = {0, 1} then
    FinDist.pure ⟨1, by rw [h]; decide⟩
  else if h₀ : 0 ∈ A.val.val then FinDist.pure ⟨0, h₀⟩
  else FinDist.pure ⟨A.val.property.choose, A.val.property.choose_spec⟩

private theorem supersets_pair :
    Finset.univ.filter (fun B : Finset (Fin 3) => ({0, 1} : Finset (Fin 3)) ⊆ B) =
      {{0, 1}, Finset.univ} := by decide

/-- Option zero loses the binary comparison. -/
theorem pair_probability : raw reversal {0, 1} 0 = 0 := by
  rw [raw_of_mem reversal (by decide)]
  simp [reversal]

/-- Adding the third option makes zero the certain choice. -/
theorem full_probability : raw reversal Finset.univ 0 = 1 := by
  rw [raw_of_mem reversal (Finset.mem_univ _)]
  have h : (Finset.univ : Finset (Fin 3)) ≠ {0, 1} := by decide
  simp [reversal, h]

/-- The probability of 0 rises from 0 to 1 upon adding alternative 2. -/
theorem reversal_coefficient :
    Falmagne.blockMarschak (raw reversal) 0 {0, 1} = -1 := by
  have h : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have hc : ((Finset.univ : Finset (Fin 3)) \ {0, 1}).card = 1 := by decide
  unfold Falmagne.blockMarschak EconomicsNextProof.upperMobius
  rw [supersets_pair, Finset.sum_pair h]
  dsimp only
  rw [pair_probability, full_probability]
  simp [hc]

/-- No common distribution over rankings generates this rule. -/
theorem reversal_fails : ¬ IsCommonMixture Ranking.choose reversal := by
  intro hr
  have h := (fullMenu_iff_blockMarschak reversal).mp hr 0 {0, 1} (by decide)
  rw [reversal_coefficient] at h
  norm_num at h

/-- The same observed reversal makes the unit-flow constraints infeasible. -/
theorem reversal_has_no_flow :
    ¬ ∃ q, Flow.IsUnitFlow q ∧ Flow.Recovers q reversal :=
  fun h => reversal_fails ((Flow.fullMenu_iff_flow reversal).mpr h)

/-- A population sharing the order zero, one, two yields a unit flow on any menu domain. -/
theorem ranking012_has_flow (D : Set (Menu (Fin 3))) :
    let r : Ranking.Order (Fin 3) := ⟨[0, 1, 2], by constructor <;> decide⟩
    ∃ q, Flow.IsUnitFlow q ∧ Flow.Recovers q (mixedRule D Ranking.choose (FinDist.pure r)) := by
  dsimp only
  apply (Flow.partialMenu_iff_flow D _).mp
  exact ⟨_, rfl⟩

end MathEconLib.Examples.StochasticFlow
