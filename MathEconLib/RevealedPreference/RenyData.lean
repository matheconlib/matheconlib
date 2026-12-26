/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.RevealedPreference.GARP
public import MathEconLib.RevealedPreference.Choice
public import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Raw data and rationalization for the infinite-data Afriat problem

These definitions follow Reny's 2015 rationalization convention, including
strict utility comparisons for strictly cheaper bundles. The observation type
is arbitrary. Admissibility is stated separately from the raw observations:
zero-price goods and zero choices are allowed. The finite and infinite regularity
predicates and their implication are available here without the compactness proof.
No infinite-data sufficiency theorem is asserted in this file.

Mathematical reference: Philip J. Reny, "A Characterization of Rationalizable
Consumer Behavior", Econometrica 83 (2015), 175–192, doi:10.3982/ECTA12345.

## References and Lean provenance

Ported from Victor H. Aguiar's Apache-2.0 Lean development
[WGARP Lean](https://github.com/vaguiarl/wgarp-lean), modules `RenyData`,
`RenyFinite`, and `InfiniteAfriat` (regularity predicates and their bridge).
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.RevealedPreference

variable {L : ℕ} {T : Type*}

/-- Prices may have zero coordinates, but a price vector is not identically zero. -/
def RenyPriceAdmissible (p : T → Bundle L) : Prop :=
  ∀ t, Nonnegative (p t) ∧ p t ≠ 0

/-- Observed choices may lie anywhere in the nonnegative orthant, including zero. -/
def RenyChoiceAdmissible (q : T → Bundle L) : Prop :=
  ∀ t, Nonnegative (q t)

/-- Weak maximization at every observed budget, without a strictness clause. -/
def WeakUtilityRationalizes (p q : T → Bundle L) (u : Utility L) : Prop :=
  ∀ t y, Nonnegative y → dot (p t) y ≤ dot (p t) (q t) → u y ≤ u (q t)

/-- Reny's rationalization convention distinguishes strict affordability from
weak affordability. It does not require a unique maximizer. -/
def RenyRationalizes (p q : T → Bundle L) (u : Utility L) : Prop :=
  ∀ t y, Nonnegative y →
    (dot (p t) y ≤ dot (p t) (q t) → u y ≤ u (q t)) ∧
    (dot (p t) y < dot (p t) (q t) → u y < u (q t))

/-- Reny's strict-affordability convention implies weak utility maximization. -/
theorem RenyRationalizes.weakUtilityRationalizes {p q : T → Bundle L} {u : Utility L}
    (h : RenyRationalizes p q u) : WeakUtilityRationalizes p q u :=
  fun t y hy => (h t y hy).1

/-- On a `Dataset`, raw weak maximization agrees with the existing rationalization API. -/
theorem weakUtilityRationalizes_iff_utilityRationalizes (D : Dataset L T) (u : Utility L) :
    WeakUtilityRationalizes D.price D.choice u ↔ UtilityRationalizes D u := by
  constructor
  · intro h t y hy
    exact h t y hy.1 hy.2
  · intro h t y hy hb
    exact h t y ⟨hy, hb⟩

/-- With feasible observed bundles, raw weak rationalization is membership in
all utility maximizers on each nonnegative budget. The existing choice carrier
retains ties, and neither price positivity nor finite observations are needed. -/
theorem weakUtilityRationalizes_iff_mem_utilityChoice
    (p q : T → Bundle L) (u : Utility L) (hq : RenyChoiceAdmissible q) :
    WeakUtilityRationalizes p q u ↔
      ∀ t, q t ∈ utilityChoice u {y | Nonnegative y ∧ dot (p t) y ≤ dot (p t) (q t)} := by
  constructor
  · intro h t
    apply (mem_utilityChoice _ _ _).mpr
    exact ⟨⟨hq t, le_rfl⟩, isMaxOn_iff.mpr (fun y hy => h t y hy.1 hy.2)⟩
  · intro h t y hy hb
    exact isMaxOn_iff.mp ((mem_utilityChoice _ _ _).mp (h t)).2 y ⟨hy, hb⟩

/-- Utility increases strictly when every commodity coordinate increases.
When `0 < L`, this is weaker than the package's `StrictlyIncreasing` predicate.
For `L = 0`, this predicate is impossible, while `StrictlyIncreasing` is vacuous. -/
def SemiStrictlyIncreasingOnNonnegative (u : Utility L) : Prop :=
  ∀ x y, Nonnegative x → Nonnegative y →
    (∀ i, x i < y i) → u x < u y

/-- The full regular finite-Afriat conclusion under Reny's raw-data
admissibility conventions. -/
def HasFiniteRegularRenyRationalization (p q : T → Bundle L) : Prop :=
  ∃ u : Utility L,
    Continuous u ∧
    ConcaveOn ℝ Set.univ u ∧
    MonotoneOn u {x | Nonnegative x} ∧
    SemiStrictlyIncreasingOnNonnegative u ∧
    RenyRationalizes p q u

/-- Reny's infinite-data regularity: nondecreasing, quasiconcave and strictly
increasing when every coordinate increases. Continuity, concavity and unique
maximization are deliberately not part of this conclusion. -/
def HasRegularRenyRationalization (p q : T → Bundle L) : Prop :=
  ∃ u : Utility L,
    MonotoneOn u {x | Nonnegative x} ∧
    QuasiconcaveOn ℝ {x | Nonnegative x} u ∧
    SemiStrictlyIncreasingOnNonnegative u ∧ RenyRationalizes p q u

/-- Finite regular rationalization entails the regularity required by the
infinite-data theorem, without any assumption on the observation type. -/
theorem finiteRegularRenyRationalization_implies_regularRenyRationalization
    (p q : T → Bundle L) (h : HasFiniteRegularRenyRationalization p q) :
    HasRegularRenyRationalization p q := by
  obtain ⟨u, _hcontinuous, hconcave, hmono, hsemi, hrat⟩ := h
  refine ⟨u, hmono, ?_, hsemi, hrat⟩
  exact Convex.quasiconcaveOn_restrict hconcave.quasiconcaveOn
    (Set.subset_univ _) (convex_Ici (0 : Bundle L))

/-- A Reny rationalization propagates weak utility comparisons along revealed
preference paths, even when the observation type is infinite. -/
theorem revealedPreferred_mono_of_renyRationalizes
    (p q : T → Bundle L) (u : Utility L)
    (hchoice : RenyChoiceAdmissible q)
    (hrat : RenyRationalizes p q u)
    {s t : T} (hst : RevealedPreferred p q s t) :
    u (q t) ≤ u (q s) := by
  exact revealedPreferred_mono p q (fun t => u (q t))
    (fun {a b} hab => (hrat a (q b) (hchoice b)).1 hab) hst

/-- Necessity of GARP uses no finiteness or price-positivity assumption. -/
theorem graphGARP_of_renyRationalizes
    (p q : T → Bundle L) (u : Utility L)
    (hchoice : RenyChoiceAdmissible q)
    (hrat : RenyRationalizes p q u) :
    GraphGARP p q := by
  intro s t hst hcheap
  have hweak := revealedPreferred_mono_of_renyRationalizes p q u hchoice hrat hst
  have hstrict : u (q s) < u (q t) := (hrat t (q s) (hchoice s)).2 hcheap
  exact (not_lt_of_ge hweak) hstrict

end MathEconLib.RevealedPreference
