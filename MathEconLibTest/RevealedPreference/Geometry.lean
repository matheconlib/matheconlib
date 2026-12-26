/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.RevealedPreference.AfriatGeometry

/-!
# Independent Afriat geometry clients

This architectural regression deliberately imports the geometry module alone.
Envelope interpolation and halfspace maximization do not depend on GARP, positive
prices, or nonnegative observed choices. Strict increase adds positive prices.
-/

set_option linter.privateModule false

assert_not_exists MathEconLib.RevealedPreference.GraphGARP
assert_not_exists MathEconLib.RevealedPreference.RenyPriceAdmissible

open MathEconLib.RevealedPreference

-- Only the selected support has sign restrictions; no finite observation type is needed.
example {L : ℕ} {T : Type*} (U lam : T → ℝ) (p q : T → Bundle L) (t : T)
    (hp : Nonnegative (p t)) (hne : p t ≠ 0) (hlam : 0 < lam t)
    {x y : Bundle L} (hxy : ∀ i, x i < y i) :
    globalAfriatSupport U lam p q t x < globalAfriatSupport U lam p q t y :=
  globalAfriatSupport_lt_of_all_coordinates_lt U lam p q t hp hne hlam hxy

example {L : ℕ} {T : Type*} [Fintype T] [Nonempty T]
    (U lam : T → ℝ) (p q : T → Bundle L) :
    Continuous (globalAfriatUtility U lam p q) ∧
      ConcaveOn ℝ Set.univ (globalAfriatUtility U lam p q) :=
  ⟨globalAfriatUtility_continuous U lam p q, globalAfriatUtility_concaveOn U lam p q⟩

example {L : ℕ} {T : Type*} [Fintype T] [Nonempty T]
    (U lam : T → ℝ) (p q : T → Bundle L)
    (hA : AfriatInequalities U lam p q) (t : T) :
    globalAfriatUtility U lam p q (q t) = U t :=
  globalAfriatUtility_eq_observed U lam p q hA t

example {L : ℕ} {T : Type*} [Fintype T] [Nonempty T]
    (U lam : T → ℝ) (p q : T → Bundle L)
    (hA : AfriatInequalities U lam p q) (t : T) (hlam : 0 ≤ lam t)
    {y : Bundle L} (hy : dot (p t) y ≤ dot (p t) (q t)) :
    globalAfriatUtility U lam p q y ≤ globalAfriatUtility U lam p q (q t) :=
  globalAfriatUtility_le_observed_of_dot_le U lam p q hA t hlam hy

example {L : ℕ} {T : Type*} [Fintype T] [Nonempty T]
    (U lam : T → ℝ) (p q : T → Bundle L)
    (hA : AfriatInequalities U lam p q) (t : T) (hlam : 0 < lam t)
    {y : Bundle L} (hy : dot (p t) y < dot (p t) (q t)) :
    globalAfriatUtility U lam p q y < globalAfriatUtility U lam p q (q t) :=
  globalAfriatUtility_lt_observed_of_dot_lt U lam p q hA t hlam hy

example {L : ℕ} {T : Type*} [Fintype T] [Nonempty T]
    (U lam : T → ℝ) (p q : T → Bundle L)
    (hp : ∀ t i, 0 < p t i) (hpos : PositiveMultipliers lam) :
    StrictMono (globalAfriatUtility U lam p q) :=
  strictlyIncreasing_iff_strictMono.mp
    (globalAfriatUtility_strictlyIncreasing U lam p q hp hpos)
