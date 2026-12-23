/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-!
# Computability boundary: controls

Controls for `MathEconLib.GameTheory.Strategic.ComputabilityBoundary`
(the existence/computability marker after anthropics/crypto-notes
note 000054, CC0-1.0).

* The two markers are decidable apart (`decide`).
* The existence theorem's claim is a genuine equilibrium claim whose
  status is `existenceOnly`, on a concrete finite game.
* Axiom audit for the boundary declarations.
-/

set_option linter.privateModule false

open MathEconLib.GameTheory

/-- The boundary is machine-distinguishable: the two statuses are
different, and `decide` can see it. -/
example : ComputabilityStatus.existenceOnly ≠ ComputabilityStatus.effective := by
  decide

/-- A concrete game wearing the marker: the two-player, two-action
zero game. Its existence claim exists, is an equilibrium claim, and is
marked `existenceOnly`. -/
example :
    let G : StrategicGame (Fin 2) (fun _ ↦ Fin 2) ℝ :=
      ⟨fun _ _ ↦ 0⟩
    (StrategicGame.exists_equilibriumClaim G).status =
      ComputabilityStatus.existenceOnly ∧
    G.IsFiniteMixedNash (StrategicGame.exists_equilibriumClaim G).profile :=
  ⟨StrategicGame.exists_equilibriumClaim_status _,
   StrategicGame.EquilibriumClaim.isNash_of_status _⟩

-- Audit the dependencies of the public declarations in CI.
#print axioms StrategicGame.exists_equilibriumClaim
#print axioms StrategicGame.exists_equilibriumClaim_status
#print axioms StrategicGame.EquilibriumClaim.isNash_of_status
#print axioms StrategicGame.EquilibriumAlgorithm.toClaim_status
#print axioms StrategicGame.existenceOnly_ne_effective
#print axioms EndOfLineReduction.toSolver
