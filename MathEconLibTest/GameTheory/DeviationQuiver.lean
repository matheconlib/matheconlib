/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.GameTheory.Strategic.DeviationQuiver
public import MathEconLibExamples.GameTheory.MatchingPennies
import Mathlib.Tactic.NormNum

/-!
# Exact potentials and the deviation quiver: worked checks

The public API is pinned in `PotentialPublicImport.lean`, which imports only the `MathEconLib`
umbrella. This file checks the bridge on matching pennies: the rectangle at `(heads, heads)` is a
closed path of the deviation quiver with weight `-8`, so the quiver has a negative cycle and the
game has no exact potential.
-/

open MathEconLib.GameTheory MathEconLib.GameTheory.StrategicGame

@[expose] public noncomputable section

namespace MathEconLibTest.GameTheory.DeviationQuiver

open MathEconLibExamples.GameTheory.MatchingPennies

/-- The rectangle at `(heads, heads)`. -/
abbrev rectangle : DeviationPath fun _ : Fin 2 ↦ Fin 2 :=
  [⟨p0, tails⟩, ⟨p1, tails⟩, ⟨p0, heads⟩, ⟨p1, heads⟩]

/-- Its path in the deviation quiver has weight `-8`. -/
example : (DeviationPath.toPath (fun _ ↦ heads) rectangle).addWeight
    (DeviationQuiver.weight matchingPennies) = -8 := by
  rw [DeviationQuiver.addWeight_toPath]
  norm_num [pathGain, Function.update]

/-- It is closed, so the deviation quiver of matching pennies has a negative cycle. -/
theorem not_hasNoNegativeCycle :
    ¬ Quiver.HasNoNegativeCycle (V := DeviationQuiver _) (DeviationQuiver.weight matchingPennies) :=
  fun h ↦ by
    have := DeviationQuiver.pathGain_nonneg h (a := fun _ ↦ heads) (γ := rectangle) (by decide)
    norm_num [pathGain, Function.update] at this

/-- By the bridge, matching pennies has no exact potential. -/
example : ¬ ∃ φ, matchingPennies.IsExactPotential φ :=
  fun h ↦ not_hasNoNegativeCycle ((exists_isExactPotential_iff_hasNoNegativeCycle _).1 h)

end MathEconLibTest.GameTheory.DeviationQuiver
