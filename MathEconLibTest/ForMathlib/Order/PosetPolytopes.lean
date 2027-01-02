/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib

/-!
# Exact objective transport for branching adoption

The five-point precedence order of Hibi and Li is represented by subsets of
`Fin 4`. For comparable adoption increments b<c, the chain budget is one.
The transferred objective has exactly the same value set, and the bound is attained.
-/

namespace MathEconLibTest.Order.PosetPolytopes

open MathEconLib.Order

/-- The five subsets that realize the poset. -/
def bowtieSets : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {0, 1}, {0, 1, 2}, {0, 1, 3}}

/-- The five-point poset `a, b < c < g, h`, ordered by inclusion. -/
abbrev Bowtie : Type := {s : Finset (Fin 4) // s ∈ bowtieSets}

/-- The first minimal element. -/
def Bowtie.a : Bowtie := ⟨{0}, by decide⟩
/-- The second minimal element. -/
def Bowtie.b : Bowtie := ⟨{1}, by decide⟩
/-- The middle element. -/
def Bowtie.c : Bowtie := ⟨{0, 1}, by decide⟩
/-- The first maximal element. -/
def Bowtie.g : Bowtie := ⟨{0, 1, 2}, by decide⟩
/-- The second maximal element. -/
def Bowtie.h : Bowtie := ⟨{0, 1, 3}, by decide⟩

theorem Bowtie.b_not_le_a : ¬ Bowtie.b ≤ Bowtie.a := by decide

theorem Bowtie.a_not_le_b : ¬ Bowtie.a ≤ Bowtie.b := by decide

theorem Bowtie.g_not_le_h : ¬ Bowtie.g ≤ Bowtie.h := by decide

theorem Bowtie.h_not_le_g : ¬ Bowtie.h ≤ Bowtie.g := by decide

theorem Bowtie.a_lt_c : Bowtie.a < Bowtie.c :=
  lt_of_le_of_ne (by decide) (by decide)

theorem Bowtie.b_lt_c : Bowtie.b < Bowtie.c :=
  lt_of_le_of_ne (by decide) (by decide)

theorem Bowtie.c_lt_g : Bowtie.c < Bowtie.g :=
  lt_of_le_of_ne (by decide) (by decide)

theorem Bowtie.c_lt_h : Bowtie.c < Bowtie.h :=
  lt_of_le_of_ne (by decide) (by decide)

/-- `c` is the least common upper bound of `a` and `b`. -/
theorem Bowtie.join (q : Bowtie) (ha : Bowtie.a ≤ q) (hb : Bowtie.b ≤ q) :
    Bowtie.c ≤ q := by
  have hunion : ({0, 1} : Finset (Fin 4)) = {0} ∪ {1} := by decide
  change ({0, 1} : Finset (Fin 4)) ⊆ q.val
  rw [hunion]
  exact Finset.union_subset ha hb

/-- Checked application of exact objective transport: on the poset of Hibi and
Li, the transported welfare `y b + y c` has the same value set as on the chain
polytope, so its order-polytope maximizers are exactly the preimages of the
chain-polytope maximizers. -/
example :
    (fun x : Bowtie → ℝ => orderToChain x Bowtie.b + orderToChain x Bowtie.c) ''
        orderPolytope Bowtie =
      (fun y : Bowtie → ℝ => y Bowtie.b + y Bowtie.c) '' chainPolytope Bowtie :=
  image_comp_orderToChain (fun y : Bowtie → ℝ => y Bowtie.b + y Bowtie.c)

example (x : Bowtie → ℝ) :
    IsMaxOn (fun x : Bowtie → ℝ => orderToChain x Bowtie.b + orderToChain x Bowtie.c)
        (orderPolytope Bowtie) x ↔
      IsMaxOn (fun y : Bowtie → ℝ => y Bowtie.b + y Bowtie.c) (chainPolytope Bowtie)
        (orderToChain x) :=
  isMaxOn_comp_orderToChain_iff (fun y : Bowtie → ℝ => y Bowtie.b + y Bowtie.c) x

/-- Stanley's transfer theorem on the poset of Hibi and Li. -/
example : Set.BijOn orderToChain (orderPolytope Bowtie) (chainPolytope Bowtie) :=
  orderToChain_bijOn


/-- Comparable increments share the unit precedence-chain budget. -/
theorem bowtie_chain_budget (y : Bowtie → ℝ) (hy : y ∈ chainPolytope Bowtie) :
    y Bowtie.b+y Bowtie.c ≤ 1 := by
  classical
  have hs : IsChain (· ≤ ·) (({Bowtie.b,Bowtie.c} : Finset Bowtie) : Set Bowtie) := by
    rw [Finset.coe_pair]
    exact IsChain.pair Bowtie.b_lt_c.le
  have h := hy.2 {Bowtie.b,Bowtie.c} hs
  rwa [Finset.sum_pair Bowtie.b_lt_c.ne] at h

/-- The exact upper bound transfers to cumulative adoption profiles. -/
example (x : Bowtie → ℝ) (hx : x ∈ orderPolytope Bowtie) :
    orderToChain x Bowtie.b + orderToChain x Bowtie.c ≤ 1 :=
  bowtie_chain_budget _ (orderToChain_mem_chainPolytope hx)

/-- The upper bound is attained by allocating the unit increment to b. -/
example : ∃ x ∈ orderPolytope Bowtie,
    orderToChain x Bowtie.b + orderToChain x Bowtie.c = 1 := by
  classical
  let y : Bowtie → ℝ := fun p => if p=Bowtie.b then 1 else 0
  have hy : y ∈ chainPolytope Bowtie := by
    constructor
    · intro p
      by_cases h : p=Bowtie.b <;> simp [y,h]
    · intro s _
      by_cases h : Bowtie.b ∈ s <;> simp [y,h]
  refine ⟨chainToOrder y,chainToOrder_mem_orderPolytope hy,?_⟩
  rw [orderToChain_chainToOrder hy]
  simp [y,Ne.symm Bowtie.b_lt_c.ne]

#print axioms orderToChain_bijOn
#print axioms orderToChain_chainToOrder
#print axioms chainToOrder_orderToChain
#print axioms image_comp_orderToChain
#print axioms isMaxOn_comp_orderToChain_iff
#print axioms isMaxOn_comp_chainToOrder_iff
#print axioms bowtie_chain_budget

end MathEconLibTest.Order.PosetPolytopes
