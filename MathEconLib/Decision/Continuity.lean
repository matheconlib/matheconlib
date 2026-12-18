/-
Copyright (c) 2026 Ritik Jain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ritik Jain
-/
module

public import MathEconLib.Decision.Lottery
public import MathEconLib.Preferences.Representation.Basic

/-!
# Continuity of preferences over lotteries

A preference `R` over lotteries is *continuous in mixtures* on `S` if, for `r ≺ q ≺ p` in `S`,
some `α · p ⊕ (1 − α) · r` with `0 < α < 1` is indifferent to `q` (von Neumann–Morgenstern
continuity).

## Main definitions

* `IsMixtureContinuousOn`, `IsMixtureContinuous`: continuity in mixtures on `S` and on all
  lotteries.

## Main statements

* `isMixtureContinuousOn_of_not_exists`: a preference without a chain `r ≺ q ≺ p` in `S` is
  continuous in mixtures on `S`.

## References

* M. J. Osborne, A. Rubinstein, *Models in Microeconomic Theory* (2023), Definition 3.2
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability MathEconLib.Preferences

universe u

variable {Z : Type u} [Fintype Z] {R : Preference (FinDist Z)} {S S' : Set (FinDist Z)}

/-- *Continuity in mixtures on `S`*: `r ≺ q ≺ p` in `S` give `q ∼ mix α p r` for a `0 < α < 1`. -/
def IsMixtureContinuousOn (S : Set (FinDist Z)) (R : Preference (FinDist Z)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, q ≺[R] p → r ≺[R] q →
    ∃ α : unitInterval, 0 < (α : ℝ) ∧ (α : ℝ) < 1 ∧ q ~[R] FinDist.mixture α p r

/-- *Continuity in mixtures* on all lotteries. -/
def IsMixtureContinuous (R : Preference (FinDist Z)) : Prop :=
  IsMixtureContinuousOn Set.univ R

theorem isMixtureContinuousOn_iff : IsMixtureContinuousOn S R ↔
    ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, q ≺[R] p → r ≺[R] q →
      ∃ α : unitInterval, 0 < (α : ℝ) ∧ (α : ℝ) < 1 ∧ q ~[R] FinDist.mixture α p r :=
  Iff.rfl

theorem isMixtureContinuous_iff : IsMixtureContinuous R ↔
    ∀ p q r : FinDist Z, q ≺[R] p → r ≺[R] q →
      ∃ α : unitInterval, 0 < (α : ℝ) ∧ (α : ℝ) < 1 ∧ q ~[R] FinDist.mixture α p r :=
  ⟨fun h p q r => h p trivial q trivial r trivial, fun h p _ q _ r _ => h p q r⟩

theorem IsMixtureContinuousOn.mono (h : IsMixtureContinuousOn S R) (hS : S' ⊆ S) :
    IsMixtureContinuousOn S' R :=
  fun p hp q hq r hr => h p (hS hp) q (hS hq) r (hS hr)

theorem IsMixtureContinuous.isMixtureContinuousOn (h : IsMixtureContinuous R)
    (S : Set (FinDist Z)) : IsMixtureContinuousOn S R :=
  h.mono (Set.subset_univ S)

theorem isMixtureContinuousOn_of_not_exists
    (h : ¬ ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, q ≺[R] p ∧ r ≺[R] q) :
    IsMixtureContinuousOn S R :=
  fun p hp q hq r hr hpq hqr => absurd ⟨p, hp, q, hq, r, hr, hpq, hqr⟩ h

end MathEconLib.Decision
