/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Order and chain polytopes: exact objective transport

For a finite poset `P`, Stanley's order polytope `O(P)` collects the monotone
maps `P → [0, 1]`, and his chain polytope `C(P)` collects the nonnegative maps
whose sum along every chain is at most one. Stanley's transfer map
`x ↦ (p ↦ x p - max {x q | q < p})` is a bijection `O(P) → C(P)`
(R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986),
9–23, doi:10.1007/BF02187680, Theorem 3.2; there the maximum runs over the
elements covered by `p`, which is the same number on `O(P)`).

In economic language, `O(P)` is the set of cumulative adoption profiles that
respect a precedence order and `C(P)` the set of increments that respect a unit
budget on every precedence chain. This file proves the transfer theorem and
derives the exact transport of an arbitrary objective between the two
polytopes. The chamber geometry of transported welfare is a separate follow-up.

## Main results

* `orderToChain_bijOn`: Stanley's transfer map is a bijection `O(P) → C(P)`,
  with explicit inverse `chainToOrder` (maximal chain sums below a point).
* `image_comp_orderToChain`, `isMaxOn_comp_orderToChain_iff`: exact objective
  transport. For any objective `F`, the values of `F ∘ orderToChain` on `O(P)`
  are exactly the values of `F` on `C(P)`, and maximizers correspond.
-/

@[expose] public section

namespace MathEconLib.Order

open Finset

variable {P : Type*} [PartialOrder P] [Fintype P]

/-! ### The two polytopes and the transfer map -/

variable (P) in
/-- Stanley's order polytope: monotone maps into `[0, 1]`. -/
def orderPolytope : Set (P → ℝ) :=
  {x | (∀ p, 0 ≤ x p ∧ x p ≤ 1) ∧ Monotone x}

variable (P) in
/-- Stanley's chain polytope: nonnegative maps with sum at most one on every chain. -/
def chainPolytope : Set (P → ℝ) :=
  {y | (∀ p, 0 ≤ y p) ∧ ∀ s : Finset P, IsChain (· ≤ ·) (s : Set P) → ∑ q ∈ s, y q ≤ 1}

open Classical in
/-- The largest value of `x` strictly below `p`, or `0` if it is smaller. -/
noncomputable def lowerMax (x : P → ℝ) (p : P) : ℝ :=
  (univ.filter (· < p)).fold max 0 x

/-- Stanley's transfer map from order coordinates to chain coordinates. -/
noncomputable def orderToChain (x : P → ℝ) (p : P) : ℝ :=
  x p - lowerMax x p

open Classical in
/-- The chains all of whose elements lie below `p`. -/
noncomputable def chainsBelow (p : P) : Finset (Finset P) :=
  univ.filter fun s => IsChain (· ≤ ·) (s : Set P) ∧ ∀ q ∈ s, q ≤ p

open Classical in
/-- The inverse transfer map: the largest chain sum among chains below `p`. -/
noncomputable def chainToOrder (y : P → ℝ) (p : P) : ℝ :=
  (chainsBelow p).fold max 0 fun s => ∑ q ∈ s, y q

theorem lowerMax_nonneg (x : P → ℝ) (p : P) : 0 ≤ lowerMax x p := by
  classical
  unfold lowerMax
  exact (le_fold_max _).2 (Or.inl le_rfl)

theorem le_lowerMax (x : P → ℝ) {p q : P} (hqp : q < p) : x q ≤ lowerMax x p := by
  classical
  unfold lowerMax
  exact (le_fold_max _).2 (Or.inr ⟨q, by simpa using hqp, le_rfl⟩)

theorem lowerMax_le_iff (x : P → ℝ) (p : P) (c : ℝ) :
    lowerMax x p ≤ c ↔ 0 ≤ c ∧ ∀ q, q < p → x q ≤ c := by
  classical
  unfold lowerMax
  rw [fold_max_le]
  simp

theorem mem_chainsBelow {p : P} {s : Finset P} :
    s ∈ chainsBelow p ↔ IsChain (· ≤ ·) (s : Set P) ∧ ∀ q ∈ s, q ≤ p := by
  classical
  unfold chainsBelow
  simp

theorem chainToOrder_nonneg (y : P → ℝ) (p : P) : 0 ≤ chainToOrder y p := by
  classical
  unfold chainToOrder
  exact (le_fold_max _).2 (Or.inl le_rfl)

theorem sum_le_chainToOrder (y : P → ℝ) {p : P} {s : Finset P}
    (hs : s ∈ chainsBelow p) : ∑ q ∈ s, y q ≤ chainToOrder y p := by
  classical
  unfold chainToOrder
  exact (le_fold_max _).2 (Or.inr ⟨s, hs, le_rfl⟩)

theorem chainToOrder_le_iff (y : P → ℝ) (p : P) (c : ℝ) :
    chainToOrder y p ≤ c ↔ 0 ≤ c ∧ ∀ s ∈ chainsBelow p, ∑ q ∈ s, y q ≤ c := by
  classical
  unfold chainToOrder
  exact fold_max_le _

omit [Fintype P] in
/-- In a finite chain, a maximal element lies above every other element. -/
theorem lt_of_mem_erase_maximal [DecidableEq P] {s : Finset P} (hs : IsChain (· ≤ ·) (s : Set P))
    {a : P} (ha : Maximal (· ∈ s) a) {q : P} (hq : q ∈ s.erase a) : q < a := by
  obtain ⟨hqa, hqs⟩ := mem_erase.1 hq
  have hle : q ≤ a := by
    rcases hs.total (mem_coe.2 hqs) (mem_coe.2 ha.prop) with h | h
    · exact h
    · exact ha.2 hqs h
  exact lt_of_le_of_ne hle hqa

/-! ### The transfer map lands in the chain polytope -/

/-- The chain sum of the transfer of any `x` is bounded by the lower maximum of
any strict upper bound of the chain. No monotonicity is needed. -/
theorem sum_orderToChain_le_lowerMax (x : P → ℝ) :
    ∀ s : Finset P, IsChain (· ≤ ·) (s : Set P) → ∀ m : P, (∀ q ∈ s, q < m) →
      ∑ q ∈ s, orderToChain x q ≤ lowerMax x m := by
  classical
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs m hm
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using lowerMax_nonneg x m
    obtain ⟨a, ha⟩ := s.exists_maximal hne
    have has : a ∈ s := ha.prop
    have hsub : (↑(s.erase a) : Set P) ⊆ ↑s := coe_subset.2 (erase_subset a s)
    have hrest : ∑ q ∈ s.erase a, orderToChain x q ≤ lowerMax x a :=
      ih (s.erase a) (erase_ssubset has) (hs.mono hsub) a
        (fun q hq => lt_of_mem_erase_maximal hs ha hq)
    have htop : x a ≤ lowerMax x m := le_lowerMax x (hm a has)
    have hdef : orderToChain x a = x a - lowerMax x a := rfl
    rw [← add_sum_erase s _ has]
    linarith

/-- The chain sum of the transfer of `x` is at most the largest value of `x`. -/
theorem sum_orderToChain_le_one (x : P → ℝ) (hx : ∀ p, x p ≤ 1) (s : Finset P)
    (hs : IsChain (· ≤ ·) (s : Set P)) : ∑ q ∈ s, orderToChain x q ≤ 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨a, ha⟩ := s.exists_maximal hne
  have has : a ∈ s := ha.prop
  have hsub : (↑(s.erase a) : Set P) ⊆ ↑s := coe_subset.2 (erase_subset a s)
  have hrest : ∑ q ∈ s.erase a, orderToChain x q ≤ lowerMax x a :=
    sum_orderToChain_le_lowerMax x (s.erase a) (hs.mono hsub) a
      (fun q hq => lt_of_mem_erase_maximal hs ha hq)
  have htop := hx a
  have hdef : orderToChain x a = x a - lowerMax x a := rfl
  rw [← add_sum_erase s _ has]
  linarith

theorem orderToChain_nonneg {x : P → ℝ} (hx : x ∈ orderPolytope P) (p : P) :
    0 ≤ orderToChain x p := by
  have h : lowerMax x p ≤ x p :=
    (lowerMax_le_iff x p (x p)).2 ⟨(hx.1 p).1, fun q hq => hx.2 hq.le⟩
  unfold orderToChain
  linarith

theorem orderToChain_mem_chainPolytope {x : P → ℝ} (hx : x ∈ orderPolytope P) :
    orderToChain x ∈ chainPolytope P :=
  ⟨orderToChain_nonneg hx, fun s hs => sum_orderToChain_le_one x (fun p => (hx.1 p).2) s hs⟩

/-- The transfer map is injective on all of `P → ℝ`. -/
theorem orderToChain_injective : Function.Injective (orderToChain (P := P)) := by
  intro x x' h
  funext p
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    have hlow : lowerMax x p = lowerMax x' p := by
      classical
      unfold lowerMax
      exact fold_congr fun q hq => ih q (by simpa using hq)
    have hp := congrFun h p
    unfold orderToChain at hp
    linarith

/-! ### The inverse map -/

/-- The recursion that defines the inverse transfer map. -/
theorem chainToOrder_eq (y : P → ℝ) (hy : ∀ p, 0 ≤ y p) (p : P) :
    chainToOrder y p = y p + lowerMax (chainToOrder y) p := by
  classical
  apply le_antisymm
  · rw [chainToOrder_le_iff]
    refine ⟨add_nonneg (hy p) (lowerMax_nonneg _ p), fun s hs => ?_⟩
    obtain ⟨hsc, hsp⟩ := mem_chainsBelow.1 hs
    -- The sum over `s` is at most `y p` plus the sum over `s.erase p`.
    have hsplit : ∑ q ∈ s, y q ≤ y p + ∑ q ∈ s.erase p, y q := by
      by_cases hp : p ∈ s
      · exact (add_sum_erase s y hp).ge
      · rw [erase_eq_of_notMem hp]
        linarith [hy p]
    have hrest : ∑ q ∈ s.erase p, y q ≤ lowerMax (chainToOrder y) p := by
      have htc : IsChain (· ≤ ·) ((s.erase p : Finset P) : Set P) :=
        hsc.mono (coe_subset.2 (erase_subset p s))
      rcases (s.erase p).eq_empty_or_nonempty with he | hne
      · rw [he, sum_empty]
        exact lowerMax_nonneg _ p
      obtain ⟨a, ha⟩ := (s.erase p).exists_maximal hne
      have hat : a ∈ s.erase p := ha.prop
      obtain ⟨hap, has⟩ := mem_erase.1 hat
      have halt : a < p := lt_of_le_of_ne (hsp a has) hap
      have htbelow : s.erase p ∈ chainsBelow a := by
        refine mem_chainsBelow.2 ⟨htc, fun q hq => ?_⟩
        by_cases hqa : q = a
        · exact hqa.le
        · exact (lt_of_mem_erase_maximal htc ha (mem_erase.2 ⟨hqa, hq⟩)).le
      exact (sum_le_chainToOrder y htbelow).trans (le_lowerMax _ halt)
    linarith
  · have hsingle : y p ≤ chainToOrder y p := by
      have hs : ({p} : Finset P) ∈ chainsBelow p := by
        refine mem_chainsBelow.2 ⟨?_, fun q hq => ?_⟩
        · rw [coe_singleton]
          exact IsChain.singleton
        · exact (mem_singleton.1 hq).le
      simpa using sum_le_chainToOrder y hs
    have hlow : lowerMax (chainToOrder y) p ≤ chainToOrder y p - y p := by
      rw [lowerMax_le_iff]
      refine ⟨by linarith, fun q hqp => ?_⟩
      rw [chainToOrder_le_iff]
      refine ⟨by linarith, fun s hs => ?_⟩
      obtain ⟨hsc, hsq⟩ := mem_chainsBelow.1 hs
      have hpns : p ∉ s := fun hp => (lt_irrefl p) ((hsq p hp).trans_lt hqp)
      have hins : insert p s ∈ chainsBelow p := by
        refine mem_chainsBelow.2 ⟨?_, fun r hr => ?_⟩
        · rw [coe_insert]
          exact hsc.insert fun b hb _ => Or.inr ((hsq b (mem_coe.1 hb)).trans hqp.le)
        · rcases mem_insert.1 hr with rfl | hr
          · exact le_rfl
          · exact (hsq r hr).trans hqp.le
      have h := sum_le_chainToOrder y hins
      rw [sum_insert hpns] at h
      linarith
    linarith

theorem chainToOrder_mem_orderPolytope {y : P → ℝ} (hy : y ∈ chainPolytope P) :
    chainToOrder y ∈ orderPolytope P := by
  refine ⟨fun p => ⟨chainToOrder_nonneg y p, ?_⟩, fun q p hqp => ?_⟩
  · rw [chainToOrder_le_iff]
    exact ⟨zero_le_one, fun s hs => hy.2 s (mem_chainsBelow.1 hs).1⟩
  · rw [chainToOrder_le_iff]
    refine ⟨chainToOrder_nonneg y p, fun s hs => ?_⟩
    obtain ⟨hsc, hsq⟩ := mem_chainsBelow.1 hs
    exact sum_le_chainToOrder y (mem_chainsBelow.2 ⟨hsc, fun r hr => (hsq r hr).trans hqp⟩)

theorem orderToChain_chainToOrder {y : P → ℝ} (hy : y ∈ chainPolytope P) :
    orderToChain (chainToOrder y) = y := by
  funext p
  have h := chainToOrder_eq y hy.1 p
  unfold orderToChain
  linarith

theorem chainToOrder_orderToChain {x : P → ℝ} (hx : x ∈ orderPolytope P) :
    chainToOrder (orderToChain x) = x :=
  orderToChain_injective (orderToChain_chainToOrder (orderToChain_mem_chainPolytope hx))

/-- **Stanley's transfer theorem.** The transfer map is a bijection from the
order polytope onto the chain polytope. -/
theorem orderToChain_bijOn :
    Set.BijOn orderToChain (orderPolytope P) (chainPolytope P) :=
  ⟨fun _ hx => orderToChain_mem_chainPolytope hx,
    orderToChain_injective.injOn,
    fun y hy => ⟨chainToOrder y, chainToOrder_mem_orderPolytope hy,
      orderToChain_chainToOrder hy⟩⟩

theorem image_orderToChain : orderToChain '' orderPolytope P = chainPolytope P :=
  orderToChain_bijOn.image_eq

/-! ### Exact objective transport -/

/-- **Exact objective transport.** Any objective on chain coordinates, read
through the transfer map, takes on the order polytope exactly the values it
takes on the chain polytope. -/
theorem image_comp_orderToChain {β : Type*} (F : (P → ℝ) → β) :
    (F ∘ orderToChain) '' orderPolytope P = F '' chainPolytope P := by
  rw [Set.image_comp, image_orderToChain]

/-- Maximizers correspond exactly under the transfer map, for any objective. -/
theorem isMaxOn_comp_orderToChain_iff {β : Type*} [Preorder β] (F : (P → ℝ) → β)
    (x : P → ℝ) :
    IsMaxOn (F ∘ orderToChain) (orderPolytope P) x ↔
      IsMaxOn F (chainPolytope P) (orderToChain x) := by
  simp only [isMaxOn_iff, Function.comp_apply]
  constructor
  · intro h y hy
    have := h (chainToOrder y) (chainToOrder_mem_orderPolytope hy)
    rwa [orderToChain_chainToOrder hy] at this
  · intro h x' hx'
    exact h _ (orderToChain_mem_chainPolytope hx')

/-- The reverse transport: an objective on order coordinates, read through the
inverse map, has corresponding maximizers on the chain polytope. -/
theorem isMaxOn_comp_chainToOrder_iff {β : Type*} [Preorder β] (G : (P → ℝ) → β)
    (y : P → ℝ) :
    IsMaxOn (G ∘ chainToOrder) (chainPolytope P) y ↔
      IsMaxOn G (orderPolytope P) (chainToOrder y) := by
  simp only [isMaxOn_iff, Function.comp_apply]
  constructor
  · intro h x hx
    have := h (orderToChain x) (orderToChain_mem_chainPolytope hx)
    rwa [chainToOrder_orderToChain hx] at this
  · intro h y' hy'
    exact h _ (chainToOrder_mem_orderPolytope hy')

end MathEconLib.Order
