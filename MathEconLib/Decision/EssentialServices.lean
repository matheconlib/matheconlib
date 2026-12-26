/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Data.Finset.Max

/-!
# Essential services under supply shocks

The authority promises delivery in every listed state. Capacity is given. The budget
finances bill credits only. A pooled budget can be reassigned after observing the state.
Earmarks are household credit limits reserved before the state is known, so unused
amounts cannot be reassigned. Neither guarantee requires a probability law.
-/

@[expose] public section

namespace MathEconLib.Decision.EssentialServices

section Aggregation

variable {S I K : Type*} [Fintype S] [Nonempty S] [Fintype I]
    [AddCommMonoid K] [LinearOrder K] (g : S → I → K)

/-- Highest aggregate requirement in a single state. -/
def pooled : K := Finset.univ.sup' Finset.univ_nonempty fun s => ∑ i, g s i

/-- Total of the individual peak requirements. -/
def earmarked : K := ∑ i, Finset.univ.sup' Finset.univ_nonempty fun s => g s i

variable [IsOrderedCancelAddMonoid K]

/-- A common budget never requires more than household-specific reserves. -/
theorem pooled_le_earmarked : pooled g ≤ earmarked g := by
  apply (Finset.sup'_le_iff _ _).mpr
  intro s _
  exact Finset.sum_le_sum fun i _ => Finset.le_sup' (fun t => g t i) (Finset.mem_univ s)

/-- Flexibility has zero budget value exactly when all individual peaks can coincide.
This criterion holds for any finite table, including ties and zero requirements. -/
theorem pooled_eq_iff :
    pooled g = earmarked g ↔ ∃ s, ∀ i t, g t i ≤ g s i := by
  constructor
  · intro h
    obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s => ∑ i, g s i)
    have he : (∑ i, g s i) = earmarked g := hs.symm.trans h
    have hi := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ =>
      Finset.le_sup' (fun t => g t i) (Finset.mem_univ s))).mp he
    refine ⟨s, fun i t => ?_⟩
    exact (Finset.le_sup' (fun u => g u i) (Finset.mem_univ t)).trans
      (hi i (Finset.mem_univ i)).ge
  · rintro ⟨s, hs⟩
    refine le_antisymm (pooled_le_earmarked g) (le_trans ?_
      (Finset.le_sup' (fun t => ∑ i, g t i) (Finset.mem_univ s)))
    exact Finset.sum_le_sum fun i _ => (Finset.sup'_le_iff _ _).mpr fun t _ => hs i t

end Aggregation

variable {I J K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- State-specific data. A bill takes total delivery and its backup component.
The second argument allows a premium for emergency supply. -/
structure System (I J K : Type*) [Zero K] [LE K] where
  /-- Essential quantities. -/
  need : I → K
  /-- Ordinary service available at each connection. -/
  ordinary : I → K
  /-- Available household spending. -/
  funds : I → K
  /-- Bill for total delivery and backup quantity, respectively. -/
  bill : I → K → K → K
  /-- Resource j consumed per unit of backup delivered to i. -/
  load : J → I → K
  /-- Available units of each shared resource. -/
  capacity : J → K
  need_nonneg : ∀ i, 0 ≤ need i
  ordinary_nonneg : ∀ i, 0 ≤ ordinary i
  load_nonneg : ∀ j i, 0 ≤ load j i
  bill_mono : ∀ i {x y x' y'}, 0 ≤ y → y ≤ x → x ≤ x' → y ≤ y' → y' ≤ x' →
    bill i x y ≤ bill i x' y'

namespace System

variable (P : System I J K)

/-- Minimum backup quantity required for essential delivery. -/
def backup (i : I) : K := max 0 (P.need i - P.ordinary i)

/-- Least household credit after using all useful ordinary supply. -/
def credit (i : I) : K := max 0 (P.bill i (P.need i) (P.backup i) - P.funds i)

variable [Fintype I]

/-- Joint feasibility of backup dispatch. Resources can include local delivery limits. -/
def Fits (y : I → K) : Prop := ∀ j, (∑ i, P.load j i * y i) ≤ P.capacity j

/-- A credit schedule supports actual deliveries meeting the essential quantities.
The ordinary component is total delivery x less backup y. -/
def Covers (aid : I → K) : Prop :=
  ∃ x y : I → K, P.Fits y ∧ ∀ i, P.need i ≤ x i ∧ 0 ≤ y i ∧ y i ≤ x i ∧
    x i - y i ≤ P.ordinary i ∧ 0 ≤ aid i ∧ P.bill i (x i) (y i) ≤ P.funds i + aid i

/-- Minimum backup simultaneously minimizes every resource load and each required credit. -/
theorem covers_iff (aid : I → K) :
    P.Covers aid ↔ P.Fits P.backup ∧ ∀ i, P.credit i ≤ aid i := by
  have hb (i) : P.backup i ≤ P.need i :=
    max_le (P.need_nonneg i) (sub_le_self _ (P.ordinary_nonneg i))
  constructor
  · rintro ⟨x, y, hy, h⟩
    have hmin (i) : P.backup i ≤ y i := by
      obtain ⟨hx, h0, _, ho, _⟩ := h i
      exact max_le h0 (sub_le_comm.mp ((sub_le_sub_right hx _).trans ho))
    constructor
    · exact fun j => le_trans (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hmin i) (P.load_nonneg j i)) (hy j)
    · intro i
      obtain ⟨hx, _, hs, _, ha, hp⟩ := h i
      have hm := P.bill_mono i (le_max_left _ _) (hb i) hx (hmin i) hs
      exact max_le ha (sub_le_iff_le_add.mpr (by rw [add_comm]; exact hm.trans hp))
  · rintro ⟨hy, h⟩
    refine ⟨P.need, P.backup, hy, fun i => ⟨le_rfl, le_max_left _ _, hb i, ?_, ?_, ?_⟩⟩
    · exact sub_le_comm.mp (le_max_right _ _)
    · exact (le_max_left _ _).trans (h i)
    · rw [add_comm]
      exact sub_le_iff_le_add.mp ((le_max_right _ _).trans (h i))

end System

variable {S : Type*} [Fintype S] [Nonempty S] [Fintype I] (P : S → System I J K)

/-- Aid may be allocated after the state is observed. The right side is a capacity
test and the exact minimum budget, with a separate delivery plan in every state. -/
theorem adaptive_iff (budget : K) :
    (∀ s, ∃ aid, (P s).Covers aid ∧ ∑ i, aid i ≤ budget) ↔
      (∀ s, (P s).Fits (P s).backup) ∧ pooled (fun s => (P s).credit) ≤ budget := by
  constructor
  · intro h
    constructor
    · intro s
      obtain ⟨a, ha, _⟩ := h s
      exact (((P s).covers_iff a).mp ha).1
    · apply (Finset.sup'_le_iff _ _).mpr
      intro s _
      obtain ⟨a, ha, hb⟩ := h s
      exact (Finset.sum_le_sum fun i _ => (((P s).covers_iff a).mp ha).2 i).trans hb
  · rintro ⟨hf, hb⟩ s
    exact ⟨(P s).credit, ((P s).covers_iff _).mpr ⟨hf s, fun _ => le_rfl⟩,
      ((Finset.sup'_le_iff _ _).mp hb) s (Finset.mem_univ s)⟩

/-- Advance earmarks must cover each household's peak. The physical test is unchanged
because delivery quantities can still adapt to supply. -/
theorem earmarked_iff (budget : K) :
    (∃ aid, (∑ i, aid i) ≤ budget ∧ ∀ s, (P s).Covers aid) ↔
      (∀ s, (P s).Fits (P s).backup) ∧ earmarked (fun s => (P s).credit) ≤ budget := by
  constructor
  · rintro ⟨a, hb, ha⟩
    refine ⟨fun s => (((P s).covers_iff a).mp (ha s)).1, le_trans ?_ hb⟩
    exact Finset.sum_le_sum fun i _ => (Finset.sup'_le_iff _ _).mpr fun s _ =>
      (((P s).covers_iff a).mp (ha s)).2 i
  · rintro ⟨hf, hb⟩
    refine ⟨fun i => Finset.univ.sup' Finset.univ_nonempty (fun s => (P s).credit i),
      hb, fun s => ((P s).covers_iff _).mpr ⟨hf s, fun i => ?_⟩⟩
    exact Finset.le_sup' (fun t => (P t).credit i) (Finset.mem_univ s)

end MathEconLib.Decision.EssentialServices
