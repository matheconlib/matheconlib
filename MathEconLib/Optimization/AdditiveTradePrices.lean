/-
Copyright (c) 2026 Sven Hardy Benson (adaptation). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, anonymous constantterm/gln contributors
-/
/-
Adapted from the anonymous constantterm/gln contributors, Apache-2.0:
https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Analysis/Normed/MarkovKakutani.lean
Source blob: 15dc8cc9797a64af832dbaa16ae152d78dc2afc6.
Released under Apache 2.0 as described in LICENSE.
Modified: isolate the necessary Mathlib imports, scope the fixed-point argument,
and add economically interpretable no-negative-loop and bid–ask tests.
-/
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Filter.Ultrafilter.Basic

import Mathlib.Tactic.Choose
import Mathlib.Tactic.Field
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Additive valuations under transaction price bounds

An increment bound `R b a x` says a feasible transaction from portfolio `a` to `b`
costs at most `x`. Composition and translation of transactions impose structural
restrictions on the admissible bounds. Bidirectional accessibility of zero makes
pointwise price intervals bounded. Averaging commuting translations over the
compact set of normalized feasible valuations produces an additive valuation.

This is an additive supporting-price result, not a claim about strictly positive
state prices, portfolio continuity, or a complete financial market. It does not
duplicate the finite state positive extension result in PositiveExtension.lean.
-/

@[expose] public section

namespace MathEconLib.AdditiveTradePrices


open Set Filter Topology Finset

section FixedPoints

variable {E M : Type*} [AddCommMonoid E] [DistribMulAction ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] [T2Space E]
  [FunLike M E E] [DistribMulActionHomClass M ℝ E E] {C : Set E}
  (compact : IsCompact C) (convex : Convex ℝ C) (nonempty : C.Nonempty)
include compact convex nonempty

private theorem exists_apply_eq (T : M) (maps : MapsTo T C C) (continuous : Continuous T)
    (zero_smul : ∀ x : E, (0 : ℝ) • x = 0) : ∃ x ∈ C, T x = x := by
  obtain ⟨x, hx⟩ := nonempty
  let ε (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹
  let y (n : ℕ) := ε n • ∑ k ∈ range (n + 1), T^[k] x
  have moved (n) : T (y n) + ε n • x = y n + ε n • T^[n + 1] x := by
    simp only [y, map_smul, map_sum, ← smul_add, ← Function.iterate_succ_apply' T]
    exact congrArg _ ((sum_range_succ' (T^[·] x) _).symm.trans (sum_range_succ ..))
  have mem (n) : y n ∈ C := by
    induction n with
    | zero => simpa [y, ε]
    | succ n ih =>
      have weight : (n + 1) * ε (n + 1) * ε n = ε (n + 1) := by simp [ε, field]
      have mean : y (n + 1) = ((n + 1) * ε (n + 1)) • y n + ε (n + 1) • T^[n + 1] x := by
        simp only [y, sum_range_succ _ (n + 1), smul_add, smul_smul, weight]
      rw [mean]
      exact convex ih (maps.iterate _ hx) (by positivity) (by positivity) (by simp [ε, field])
  have converges {u : ℕ → E} (hu : ∀ n, u n ∈ C) : ∃ z ∈ C, Tendsto u (hyperfilter ℕ) (𝓝 z) :=
    compact.ultrafilter_le_nhds' (.map u _) (univ_mem' (s := u ⁻¹' C) hu)
  obtain ⟨z, hz, means⟩ := converges mem
  obtain ⟨w, -, last⟩ := converges fun n => maps.iterate (n + 1) hx
  have small : Tendsto ε (hyperfilter ℕ) (𝓝 0) :=
    .mono_left (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      Nat.hyperfilter_le_atTop
  have limit : T z + (0 : ℝ) • x = z + (0 : ℝ) • w := tendsto_nhds_unique
    (.congr moved (((continuous.tendsto z).comp means).add (small.smul_const x)))
    (means.add (small.smul last))
  exact ⟨z, hz, by simpa [zero_smul] using limit⟩

private theorem exists_forall_apply_eq_of_commute {A : Type*} (T : A → M)
    (maps : ∀ a, MapsTo (T a) C C) (comm : ∀ a b, ∀ x ∈ C, T a (T b x) = T b (T a x))
    (continuous : ∀ a, Continuous (T a) := by fun_prop)
    (zero_smul : ∀ x : E, (0 : ℝ) • x = 0 := by simp) : ∃ x ∈ C, ∀ a, T a x = x := by
  classical
  have closed (a) : IsClosed {x | T a x = x} := isClosed_eq (continuous a) continuous_id
  have fixes (a) : Convex ℝ {x | T a x = x} :=
    fun x (hx : _ = _) y (hy : _ = _) _ _ _ _ _ => by simp [hx, hy]
  have finite (s : Finset A) : (C ∩ ⋂ a ∈ s, {x | T a x = x}).Nonempty := by
    induction s using Finset.induction with
    | empty => simpa
    | insert b s _ ih =>
      let D := C ∩ ⋂ a ∈ s, {x | T a x = x}
      have compact_D : IsCompact D := compact.inter_right (isClosed_biInter fun a _ => closed a)
      have convex_D : Convex ℝ D := convex.inter (convex_iInter₂ fun a _ => fixes a)
      have maps_D : MapsTo (T b) D D := fun x hx => ⟨maps b hx.1, mem_iInter₂.2 fun a ha =>
        (comm a b x hx.1).trans (congrArg _ (mem_iInter₂.1 hx.2 a ha))⟩
      obtain ⟨x, hx, fixed⟩ :=
        exists_apply_eq compact_D convex_D ih (T b) maps_D (continuous b) zero_smul
      exact ⟨x, hx.1, by simpa [fixed] using hx.2⟩
  simpa [Set.Nonempty] using compact.inter_iInter_nonempty _ closed finite

end FixedPoints

variable {X : Type*} [Add X] [Zero X] {R : X → X → ℝ → Prop}

variable (R) in
/-- Structural transaction bounds, including a lower bound on costs of closed transactions. -/
structure IsIncrementBoundRelationPrice : Prop where
  trans {a b c x y} : R b a x → R c b y → R c a (y + x)
  add_right {a b x} : R b a x → ∀ e, R (b + e) (a + e) x
  add_right_comm a d e : R (a + d + e) (a + e + d) 0
  zero_add a : R (0 + a) a 0 ∧ R a (0 + a) 0
  from_zero a : ∃ x, R a 0 x
  to_zero a : ∃ x, R 0 a x
  bddBelow : BddBelow {x | R 0 0 x}

variable (R) in
/-- All zero-normalized valuations that respect the transaction bounds. -/
def respectingPriceIncrementBounds : Set (X → ℝ) :=
  {η | η 0 = 0 ∧ ∀ a b x, R b a x → η b ≤ η a + x}

variable (R) in
/-- All feasible normalized valuations that are additive across portfolios. -/
def additiveValues : Set (X → ℝ) :=
  respectingPriceIncrementBounds R ∩ {η | ∀ a b, η (a + b) = η a + η b}

omit [Add X] in
/-- Pointwise convex combinations preserve every bound. -/
theorem convex_respectingPriceIncrementBounds : Convex ℝ (respectingPriceIncrementBounds R) := by
  intro η hη η' hη' s t hs ht sum
  refine ⟨by simp [hη.1, hη'.1], fun a b x price => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination s * hη.2 a b x price + t * hη'.2 a b x price + x * sum

/-- Additive supporting prices form a convex set. -/
theorem convex_additiveValues : Convex ℝ (additiveValues R) :=
  convex_respectingPriceIncrementBounds.inter fun η hη η' hη' _ _ _ _ _ a b => by
    simp [hη a b, hη' a b, mul_add, add_add_add_comm]

namespace IsIncrementBoundRelationPrice

variable (h : IsIncrementBoundRelationPrice R)
include h

/-- Accessibility in both directions bounds each valuation coordinate;
    the constraints are closed. -/
theorem isCompact_respectingPriceIncrementBounds :
    IsCompact (respectingPriceIncrementBounds R) := by
  choose upper from_zero using h.from_zero
  choose lower to_zero using h.to_zero
  have bounded : respectingPriceIncrementBounds R ⊆ Icc (-lower) upper := fun η hη =>
    ⟨fun a => by simpa [hη.1, neg_le_iff_add_nonneg] using hη.2 a 0 _ (to_zero a),
      fun a => by simpa [hη.1] using hη.2 0 a _ (from_zero a)⟩
  refine isCompact_Icc.of_isClosed_subset ?_ bounded
  simp only [respectingPriceIncrementBounds, ofPred_and, ofPred_forall]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter <| isClosed_iInter fun a =>
    isClosed_iInter fun b => isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)

/-- Feasible additive valuations form a compact set in the product topology. -/
theorem isCompact_additiveValues : IsCompact (additiveValues R) := by
  refine h.isCompact_respectingPriceIncrementBounds.inter_right ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (by fun_prop) (by fun_prop)

/-- Least costs from zero give a normalized feasible valuation, before imposing additivity. -/
theorem respectingPriceIncrementBounds_nonempty : (respectingPriceIncrementBounds R).Nonempty := by
  let γ (a) := sInf {x | R a 0 x}
  refine ⟨(γ · - γ 0), sub_self _, fun a b x price => ?_⟩
  obtain ⟨m, hm⟩ := h.bddBelow
  obtain ⟨z, back⟩ := h.to_zero b
  have bounded : m - z ∈ lowerBounds {y | R b 0 y} :=
    fun y hy => sub_le_iff_le_add'.2 (hm (h.trans hy back))
  have least : γ b - x ≤ γ a := le_csInf (h.from_zero a) fun y hy =>
    sub_le_iff_le_add'.2 (csInf_le ⟨_, bounded⟩ (h.trans hy price))
  linarith

/-- Commuting normalized translations select an additive supporting valuation. -/
theorem additiveValues_nonempty : (additiveValues R).Nonempty := by
  let T (e : X) : (X → ℝ) →L[ℝ] X → ℝ := .pi fun a => .proj (a + e) - .proj (0 + e)
  have maps (e) : MapsTo (T e) (respectingPriceIncrementBounds R)
      (respectingPriceIncrementBounds R) := fun η hη =>
    ⟨sub_self _, fun a b x price => by
      simpa [T, sub_add_eq_add_sub] using hη.2 _ _ x (h.add_right price e)⟩
  have comm (d e) : ∀ η ∈ respectingPriceIncrementBounds R,
      T d (T e η) = T e (T d η) := fun η hη => by
    have le (a d e) : η (a + d + e) ≤ η (a + e + d) := by
      simpa using hη.2 _ _ 0 (h.add_right_comm a d e)
    simp [T, (le _ d e).antisymm (le _ e d)]
  obtain ⟨η, hη, fixed⟩ := exists_forall_apply_eq_of_commute
    h.isCompact_respectingPriceIncrementBounds convex_respectingPriceIncrementBounds
    h.respectingPriceIncrementBounds_nonempty T maps comm
  refine ⟨η, hη, fun a b => ?_⟩
  have increment : η (a + b) - η (0 + b) = η a := congrFun (fixed b) a
  linarith [hη.2 _ _ _ (h.zero_add b).1, hη.2 _ _ _ (h.zero_add b).2]

end IsIncrementBoundRelationPrice

omit [Add X] in
/-- A negative-cost closed transaction rules out every supporting valuation.
No compactness or additivity assumption is needed for this obstruction. -/
theorem not_nonempty_of_negativeLoop {x : ℝ} (hx : R 0 0 x) (hn : x < 0) :
    ¬ (respectingPriceIncrementBounds R).Nonempty := by
  rintro ⟨η, hη⟩
  linarith [hη.2 0 0 x hx]

/-- The market assumptions exclude every negative-cost closed transaction. -/
theorem IsIncrementBoundRelationPrice.closedCost_nonneg
    (h : IsIncrementBoundRelationPrice R) {x : ℝ} (hx : R 0 0 x) : 0 ≤ x := by
  obtain ⟨η, hη⟩ := h.respectingPriceIncrementBounds_nonempty
  linarith [hη.2 0 0 x hx]

end MathEconLib.AdditiveTradePrices
