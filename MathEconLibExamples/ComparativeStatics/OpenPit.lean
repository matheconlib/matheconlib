/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ComparativeStatics.Topkis
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Price sensitivity of optimal open pits

A pit is a finite collection of blocks. Removing a block requires removing all its
prerequisites, which may include unprofitable overburden. The mine sells all recovered
output at one price. Costs and prerequisites stay fixed. There is no capacity constraint,
discounting or production schedule.

The closure model follows Lerchs and Grossmann (1965).
For the connection to cuts see [Hochbaum (2001)](https://doi.org/10.1002/net.1012).
Here we apply MEL's Topkis theorem to compare all optima without computing a cut.

Assume `0 ≤ output i` for every block. A price increase permits nested optimal choices.
For a strict increase, any blocks lost
between two optima must collectively have zero output and zero cost. With nonnegative
costs, even a barren block with positive removal cost must therefore be retained.

## References

* H. Lerchs and I. F. Grossmann (1965), *Optimum Design of Open-Pit Mines*,
  CIM Bulletin **58**(633), 47–54.
* D. S. Hochbaum (2001), *A new–old algorithm for minimum-cut and maximum-flow in closure
  graphs*, Networks **37**(4), 171–193. [DOI](https://doi.org/10.1002/net.1012).
-/

@[expose] public section

open MathEconLib.ComparativeStatics MathEconLib.Choice

namespace MathEconLibExamples.ComparativeStatics.OpenPit

variable {B R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A pit containing block `i` must also contain every `j` with `needs i j`. -/
def feasible (needs : B → B → Prop) : Set (Finset B) :=
  {s | ∀ i ∈ s, ∀ j, needs i j → j ∈ s}

/-- Revenue from recovered output less the cost of removing all selected blocks. -/
def profit (output cost : B → R) (s : Finset B) (p : R) : R :=
  p * (∑ i ∈ s, output i) - ∑ i ∈ s, cost i

/-- All profit maximizers, including ties. -/
def optimal (needs : B → B → Prop) (output cost : B → R) (p : R) : Set (Finset B) :=
  ChoiceFunction.ofValue (profit output cost · p) (feasible needs)

omit [IsStrictOrderedRing R] in
/-- With finitely many blocks, the empty pit guarantees a nonempty menu. -/
theorem optimal_nonempty [Finite B] (needs : B → B → Prop) (output cost : B → R)
    (p : R) : (optimal needs output cost p).Nonempty := by
  classical
  let := Fintype.ofFinite B
  let menu := Finset.univ.filter fun s ↦ s ∈ feasible needs
  have hm (s : Finset B) : s ∈ menu ↔ s ∈ feasible needs := by simp [menu]
  have he : ∅ ∈ menu := (hm ∅).mpr (by simp [feasible])
  obtain ⟨s, hs, h⟩ := menu.exists_max_image (profit output cost · p) ⟨∅, he⟩
  exact ⟨s, (ChoiceFunction.mem_ofValue _).mpr ⟨(hm s).mp hs, fun t ht ↦ h t ((hm t).mpr ht)⟩⟩

variable [DecidableEq B]

/-- Intersections and unions preserve all prerequisites, even in the presence of cycles. -/
theorem feasible_strongSetLE (needs : B → B → Prop) :
    StrongSetLE (feasible needs) (feasible needs) := by
  intro s hs t ht
  constructor
  · intro i hi j hij
    obtain ⟨his, hit⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_inter.mpr ⟨hs i his j hij, ht i hit j hij⟩
  · intro i hi j hij
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hi).imp
      (fun h ↦ hs i h j hij) (fun h ↦ ht i h j hij))

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem modular (output cost : B → R) (p : R) (s t : Finset B) :
    profit output cost s p + profit output cost t p =
      profit output cost (s ⊔ t) p + profit output cost (s ⊓ t) p := by
  unfold profit
  rw [sub_add_sub_comm, sub_add_sub_comm, ← mul_add, ← mul_add,
    ← Finset.sum_union_inter, ← Finset.sum_union_inter (f := cost)]

variable {needs : B → B → Prop} {output cost : B → R} {p q : R} {s t : Finset B}

/-- With nonnegative output, the intersection is optimal
 at the lower price and the union at the higher price. -/
theorem optimal_strongSetLE (ho : ∀ i, 0 ≤ output i) (hp : p ≤ q) :
    StrongSetLE (optimal needs output cost p) (optimal needs output cost q) := by
  apply strongSetLE_ofValue_of_supermodular
    (f := profit output cost) (fun r a b ↦ (modular output cost r a b).le) _ hp
    (feasible_strongSetLE needs)
  intro a b r u hab hru
  have h : ∑ i ∈ a, output i ≤ ∑ i ∈ b, output i :=
    Finset.sum_le_sum_of_subset_of_nonneg hab (fun i _ _ ↦ ho i)
  unfold profit
  linarith only [mul_nonneg (sub_nonneg.mpr hru) (sub_nonneg.mpr h)]

/-- With nonnegative output and strictly increasing prices, the discarded bundle has
zero aggregate output and zero aggregate cost. -/
theorem discarded_totals (ho : ∀ i, 0 ≤ output i) (hp : p < q)
    (hs : s ∈ optimal needs output cost p) (ht : t ∈ optimal needs output cost q) :
    (∑ i ∈ s \ t, output i) = 0 ∧ (∑ i ∈ s \ t, cost i) = 0 := by
  obtain ⟨hi, hu⟩ := optimal_strongSetLE ho hp.le hs ht
  have low := (ChoiceFunction.mem_ofValue _).mp hs
  have high := (ChoiceFunction.mem_ofValue _).mp ht
  have h₁ := low.2 ((ChoiceFunction.mem_ofValue _).mp hi).1
  have h₂ := high.2 ((ChoiceFunction.mem_ofValue _).mp hu).1
  have h₃ := modular output cost q s t
  have split (f : B → R) : ∑ i ∈ s \ t, f i + ∑ i ∈ s ⊓ t, f i = ∑ i ∈ s, f i := by
    have e : s \ t = s \ (s ⊓ t) := by ext i; simp
    rw [e]
    exact Finset.sum_sdiff (inf_le_left : s ⊓ t ≤ s)
  change profit output cost (s ⊓ t) p ≤ profit output cost s p at h₁
  change profit output cost (s ⊔ t) q ≤ profit output cost t q at h₂
  unfold profit at h₁ h₂ h₃
  rw [← split output, ← split cost] at h₁ h₃
  have hz : (∑ i ∈ s \ t, output i) = 0 := by
    refine le_antisymm (le_of_not_gt fun h ↦ ?_) (Finset.sum_nonneg fun i _ ↦ ho i)
    linarith only [h₁, h₂, h₃, mul_pos (sub_pos.mpr hp) h]
  rw [hz] at h₁ h₃
  exact ⟨hz, by linarith only [h₁, h₂, h₃]⟩

/-- With nonnegative output and costs, each block discarded after a strict price rise
has zero output and zero cost. -/
theorem discarded_block (ho : ∀ i, 0 ≤ output i) (hc : ∀ i, 0 ≤ cost i) (hp : p < q)
    (hs : s ∈ optimal needs output cost p) (ht : t ∈ optimal needs output cost q)
    {i : B} (hi : i ∈ s \ t) : output i = 0 ∧ cost i = 0 := by
  obtain ⟨h, k⟩ := discarded_totals ho hp hs ht
  exact ⟨(Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ ho j)).mp h i hi,
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hc j)).mp k i hi⟩

omit [DecidableEq B] in
/-- With nonnegative output, if each block produces output or costs money to remove,
all optimal pits nest
across strictly ordered prices, without any tie-breaking convention. -/
theorem subset_of_price_lt (ho : ∀ i, 0 ≤ output i)
    (hpos : ∀ i, 0 < output i ∨ 0 < cost i) (hp : p < q)
    (hs : s ∈ optimal needs output cost p) (ht : t ∈ optimal needs output cost q) :
    s ⊆ t := by
  classical
  obtain ⟨h, k⟩ := discarded_totals ho hp hs ht
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ ho j)).mp h
  have pos : ∀ j ∈ s \ t, 0 < cost j :=
    fun j hj ↦ (hpos j).resolve_left (not_lt.mpr (hz j hj).le)
  intro i hi
  by_contra hn
  exact (Finset.sum_pos pos ⟨i, Finset.mem_sdiff.mpr ⟨hi, hn⟩⟩).ne' k

-- A free barren block may disappear at a higher price.
example :
    let best := optimal (fun _ _ : Unit ↦ False) (fun _ ↦ (0 : ℤ)) (fun _ ↦ 0)
    {()} ∈ best 1 ∧ ∅ ∈ best 2 ∧ ¬ ({()} : Finset Unit) ⊆ ∅ := by
  simp [optimal, feasible, profit, IsMaxOn, IsMaxFilter]

end MathEconLibExamples.ComparativeStatics.OpenPit
