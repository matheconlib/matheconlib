/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.RevealedPreference.RenyData

/-! # Regular rationalization interface without the finite or infinite proof -/

set_option linter.privateModule false

assert_not_exists MathEconLib.RevealedPreference.hasFiniteRegularRenyRationalization_of_graphGARP
assert_not_exists MathEconLib.RevealedPreference.InfiniteAfriat.UtilityCube

open MathEconLib.RevealedPreference

example {L : ℕ} {T : Type*} (p q : T → Bundle L) :
    HasFiniteRegularRenyRationalization p q ↔ ∃ u : Utility L,
      Continuous u ∧ ConcaveOn ℝ Set.univ u ∧
      MonotoneOn u {x | Nonnegative x} ∧
      SemiStrictlyIncreasingOnNonnegative u ∧ RenyRationalizes p q u :=
  Iff.rfl

example {L : ℕ} {T : Type*} (p q : T → Bundle L) :
    HasRegularRenyRationalization p q ↔ ∃ u : Utility L,
      MonotoneOn u {x | Nonnegative x} ∧ QuasiconcaveOn ℝ {x | Nonnegative x} u ∧
      SemiStrictlyIncreasingOnNonnegative u ∧ RenyRationalizes p q u :=
  Iff.rfl

example {L : ℕ} {T : Type*} (p q : T → Bundle L)
    (h : HasFiniteRegularRenyRationalization p q) : HasRegularRenyRationalization p q :=
  finiteRegularRenyRationalization_implies_regularRenyRationalization p q h
