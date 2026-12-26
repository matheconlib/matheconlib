/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.RevealedPreference.Basic

/-! # Expenditure clients independent of Afriat and GARP -/

set_option linter.privateModule false

assert_not_exists MathEconLib.RevealedPreference.globalAfriatSupport
assert_not_exists MathEconLib.RevealedPreference.GraphGARP

open MathEconLib.RevealedPreference

example {L : ℕ} {p : Bundle L} (hp : Nonnegative p) (hne : p ≠ 0) :
    ∃ i, 0 < p i :=
  exists_positive_coordinate_of_nonnegative_ne_zero hp hne

example {L : ℕ} {p x y : Bundle L} (hp : Nonnegative p) (hne : p ≠ 0)
    (hxy : ∀ i, x i < y i) : dot p x < dot p y :=
  dot_lt_of_all_coordinates_lt hp hne hxy
