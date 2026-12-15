/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cheapest refusal explanations for laminar observed menus

Fix a baseline menu `X` and a family of observed fixed menus `Y`. A candidate refusal set `R`
(contracts outside `X` that would be refused when offered alone against `X`) explains the data
exactly when `|(X ∪ R) ∩ Y| ≤ |X|` for every observed `Y` (the capacity test of the
observed-contract-rejections development). This is a budget on the
outside part of each menu: `|R ∩ (Y \ X)| ≤ |X| - |X ∩ Y|` (`capacity_iff_budget`).

So the explanations are the sets satisfying a family of budget constraints `|R ∩ E| ≤ b`. When
the outside parts `E` are *laminar* (any two are nested or disjoint), these sets satisfy the
augmentation property (`exists_insert_of_card_lt`), and the greedy rule, which scans contracts
from heaviest to lightest and refuses a contract whenever the refusals remain feasible, returns a
maximum-weight explanation (`greedy_optimal`). Equivalently its complement is a cheapest set of
accepted contracts (`greedy_cheapest_acceptances`).

Laminarity cannot be dropped. Two crossing menus with outside parts `{a, b}` and `{b, c}`, each
with budget one, and weights `b = 3`, `a = c = 2`, make greedy refuse only `b` (weight `3`)
although `{a, c}` (weight `4`) is feasible (`crossing_greedy_suboptimal`). The three-menu triangle
with unit budgets is not such an example: its feasible refusal sets are the empty set and the
singletons, which form a uniform matroid (`triangle_feasible_iff`). More generally, a family of
menus is laminar exactly when every choice of budgets has the augmentation property
(`laminarFamily_iff_augmentable`).

The greedy argument here is the classical one for matroids (Rado, Edmonds), specialized to
laminar budget systems and proved directly on finite sets.
-/

@[expose] public section

namespace MathEconLib.Matching.LaminarRefusals

open Finset

variable {α : Type*} [DecidableEq α]

/-- Budget constraints `|R ∩ E| ≤ b`, one for each pair `(E, b)`. -/
def Feasible (C : Finset (Finset α × ℕ)) (R : Finset α) : Prop :=
  ∀ p ∈ C, (R ∩ p.1).card ≤ p.2

instance (C : Finset (Finset α × ℕ)) : DecidablePred (Feasible C) := fun R => by
  unfold Feasible; infer_instance

/-- Any two constrained sets are nested or disjoint. -/
def Laminar (C : Finset (Finset α × ℕ)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, p.1 ⊆ q.1 ∨ q.1 ⊆ p.1 ∨ Disjoint p.1 q.1

variable {C : Finset (Finset α × ℕ)}

theorem feasible_empty : Feasible C ∅ := fun p _ => by simp

theorem Feasible.mono {R S : Finset α} (h : Feasible C R) (hSR : S ⊆ R) : Feasible C S :=
  fun p hp => (card_le_card (inter_subset_inter_right hSR)).trans (h p hp)

/-- Counting over a laminar family of sets: if every member meets `J` in no more elements than
it meets `I`, so does their union. -/
theorem card_inter_sup_le (𝒮 : Finset (Finset α))
    (hlam : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) (I J : Finset α)
    (h : ∀ S ∈ 𝒮, (J ∩ S).card ≤ (I ∩ S).card) :
    (J ∩ 𝒮.sup id).card ≤ (I ∩ 𝒮.sup id).card := by
  induction 𝒮 using Finset.strongInduction with
  | H 𝒮 ih =>
  rcases 𝒮.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨S₀, hS₀, hmax⟩ := Finset.exists_max_image 𝒮 Finset.card hne
  set 𝒯 := 𝒮.filter (fun T => Disjoint T S₀ ∧ T ≠ S₀) with h𝒯
  have hsub : 𝒯 ⊂ 𝒮 := by
    refine ⟨filter_subset _ _, fun hle => ?_⟩
    have := hle hS₀
    simp [h𝒯] at this
  have hU : 𝒮.sup id = S₀ ∪ 𝒯.sup id := by
    ext x
    simp only [mem_union, mem_sup, id]
    constructor
    · rintro ⟨T, hT, hx⟩
      rcases hlam T hT S₀ hS₀ with hTS | hST | hdis
      · exact Or.inl (hTS hx)
      · have : T = S₀ := (eq_of_subset_of_card_le hST (hmax T hT)).symm
        exact Or.inl (this ▸ hx)
      · by_cases hTS : T = S₀
        · exact Or.inl (hTS ▸ hx)
        · exact Or.inr ⟨T, mem_filter.mpr ⟨hT, hdis, hTS⟩, hx⟩
    · rintro (hx | ⟨T, hT, hx⟩)
      · exact ⟨S₀, hS₀, hx⟩
      · exact ⟨T, (mem_filter.mp hT).1, hx⟩
  have hdisj : Disjoint S₀ (𝒯.sup id) := by
    rw [Finset.disjoint_sup_right]
    intro T hT
    exact (mem_filter.mp hT).2.1.symm
  have hlam' : ∀ S ∈ 𝒯, ∀ T ∈ 𝒯, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T := fun S hS T hT =>
    hlam S (mem_filter.mp hS).1 T (mem_filter.mp hT).1
  have h' : ∀ S ∈ 𝒯, (J ∩ S).card ≤ (I ∩ S).card := fun S hS => h S (mem_filter.mp hS).1
  have hrec := ih 𝒯 hsub hlam' h'
  have hsplit : ∀ K : Finset α, (K ∩ 𝒮.sup id).card = (K ∩ S₀).card + (K ∩ 𝒯.sup id).card := by
    intro K
    rw [hU, inter_union_distrib_left, card_union_of_disjoint]
    exact (hdisj.mono inter_subset_right inter_subset_right)
  rw [hsplit, hsplit]
  exact Nat.add_le_add (h S₀ hS₀) hrec

/-- **Augmentation.** For laminar budgets, a feasible set can always be enlarged from any larger
feasible set. -/
theorem exists_insert_of_card_lt (hlam : Laminar C) {I J : Finset α} (hI : Feasible C I)
    (hJ : Feasible C J) (hlt : I.card < J.card) :
    ∃ x ∈ J, x ∉ I ∧ Feasible C (insert x I) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  set 𝒮 := (C.filter (fun p => p.2 ≤ (I ∩ p.1).card)).image Prod.fst with h𝒮
  have hlam𝒮 : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T := by
    intro S hS T hT
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hS
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hT
    exact hlam p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  have htight : ∀ S ∈ 𝒮, (J ∩ S).card ≤ (I ∩ S).card := by
    intro S hS
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hS
    obtain ⟨hpC, hpt⟩ := mem_filter.mp hp
    exact (hJ p hpC).trans hpt
  set U := 𝒮.sup id
  have hcover : J \ I ⊆ U := by
    intro x hx
    obtain ⟨hxJ, hxI⟩ := mem_sdiff.mp hx
    have hnf := hno x hxJ hxI
    simp only [Feasible, not_forall, not_le] at hnf
    obtain ⟨p, hpC, hpgt⟩ := hnf
    have hxp : x ∈ p.1 := by
      by_contra hxp
      have : insert x I ∩ p.1 = I ∩ p.1 := by
        rw [insert_inter_of_notMem hxp]
      rw [this] at hpgt
      exact absurd (hI p hpC) (not_le.mpr hpgt)
    have hcard : (insert x I ∩ p.1).card = (I ∩ p.1).card + 1 := by
      rw [insert_inter_of_mem hxp, card_insert_of_notMem (fun h => hxI (mem_inter.mp h).1)]
    have hpS : p.1 ∈ 𝒮 := mem_image.mpr ⟨p, mem_filter.mpr ⟨hpC, by omega⟩, rfl⟩
    exact mem_sup.mpr ⟨p.1, hpS, hxp⟩
  have hU : (J ∩ U).card ≤ (I ∩ U).card := card_inter_sup_le 𝒮 hlam𝒮 I J htight
  have hJU : (J \ U).card ≤ (I \ U).card := by
    apply card_le_card
    intro x hx
    obtain ⟨hxJ, hxU⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨?_, hxU⟩
    by_contra hxI
    exact hxU (hcover (mem_sdiff.mpr ⟨hxJ, hxI⟩))
  have hJ' := card_inter_add_card_sdiff J U
  have hI' := card_inter_add_card_sdiff I U
  omega

/-- A feasible set that cannot be enlarged within `P` has maximum size among feasible subsets
of `P`. -/
theorem card_le_of_maximal (hlam : Laminar C) {P G I : Finset α} (hG : Feasible C G)
    (hmax : ∀ y ∈ P, y ∉ G → ¬ Feasible C (insert y G)) (hI : Feasible C I) (hIP : I ⊆ P) :
    I.card ≤ G.card := by
  by_contra hlt
  obtain ⟨x, hxI, hxG, hfx⟩ := exists_insert_of_card_lt hlam hG hI (not_le.mp hlt)
  exact hmax x (hIP hxI) hxG hfx

/-- The greedy rule. The list is scanned from its end to its head, so a list sorted from light to
heavy is scanned from heavy to light; each contract is refused when the refusals stay feasible. -/
def greedy (C : Finset (Finset α × ℕ)) : List α → Finset α
  | [] => ∅
  | x :: l => if Feasible C (insert x (greedy C l)) then insert x (greedy C l) else greedy C l

/-- The greedy output is feasible, uses only listed contracts, and cannot be enlarged by any
listed contract. -/
theorem greedy_spec (l : List α) :
    Feasible C (greedy C l) ∧ greedy C l ⊆ l.toFinset ∧
      ∀ y ∈ l.toFinset, y ∉ greedy C l → ¬ Feasible C (insert y (greedy C l)) := by
  induction l with
  | nil => exact ⟨feasible_empty, by simp [greedy], by simp [greedy]⟩
  | cons x l ih =>
    obtain ⟨hF, hsub, hmax⟩ := ih
    by_cases hx : Feasible C (insert x (greedy C l))
    · rw [greedy, ite_eq_left hx]
      refine ⟨hx, ?_, ?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · simp
        · simpa using Or.inr (List.mem_toFinset.mp (hsub hy))
      · intro y hy hyG hfy
        have hyx : y ≠ x := fun h => hyG (h ▸ mem_insert_self _ _)
        have hyl : y ∈ l.toFinset := by
          simp only [List.toFinset_cons, mem_insert] at hy
          exact hy.resolve_left hyx
        have hyG' : y ∉ greedy C l := fun h => hyG (mem_insert_of_mem h)
        exact hmax y hyl hyG' (hfy.mono (insert_subset_insert _ (subset_insert _ _)))
    · rw [greedy, ite_eq_right hx]
      refine ⟨hF, ?_, ?_⟩
      · intro y hy; simpa using Or.inr (List.mem_toFinset.mp (hsub hy))
      · intro y hy hyG
        simp only [List.toFinset_cons, mem_insert] at hy
        rcases hy with rfl | hy
        · exact hx
        · exact hmax y hy hyG

/-- The weight inequality behind greedy optimality: for any `c` no larger than every listed
weight, padding a feasible set with phantom contracts of weight `c` up to the greedy size never
beats greedy. -/
theorem greedy_optimal_aux (hlam : Laminar C) (w : α → ℝ) :
    ∀ l : List α, l.Nodup → l.Pairwise (fun a b => w a ≤ w b) →
      ∀ c : ℝ, (∀ y ∈ l, c ≤ w y) → ∀ I : Finset α, Feasible C I → I ⊆ l.toFinset →
        (∑ i ∈ I, w i) + c * ((greedy C l).card - I.card : ℝ) ≤ ∑ i ∈ greedy C l, w i := by
  intro l
  induction l with
  | nil =>
    intro _ _ c _ I _ hI
    have : I = ∅ := subset_empty.mp (by simpa using hI)
    subst this; simp [greedy]
  | cons x l ih =>
    intro hnd hsort c hc I hIF hIl
    have hxl : x ∉ l := (List.nodup_cons.mp hnd).1
    have hnd' := (List.nodup_cons.mp hnd).2
    have hsort' := (List.pairwise_cons.mp hsort).2
    have hxle : ∀ y ∈ l, w x ≤ w y := (List.pairwise_cons.mp hsort).1
    have hcx : c ≤ w x := hc x (by simp)
    have hc' : ∀ y ∈ l, c ≤ w y := fun y hy => hc y (by simp [hy])
    obtain ⟨hGF, hGsub, hGmax⟩ := greedy_spec (C := C) l
    have hxG : x ∉ greedy C l := fun h => hxl (List.mem_toFinset.mp (hGsub h))
    -- the part of `I` inside the tail
    set I' := I.erase x with hI'
    have hI'F : Feasible C I' := hIF.mono (erase_subset _ _)
    have hI'l : I' ⊆ l.toFinset := by
      intro y hy
      obtain ⟨hyx, hyI⟩ := mem_erase.mp hy
      have := hIl hyI
      simp only [List.toFinset_cons, mem_insert] at this
      exact this.resolve_left hyx
    by_cases hxI : x ∈ I
    · have hsumI : ∑ i ∈ I, w i = w x + ∑ i ∈ I', w i := (add_sum_erase I w hxI).symm
      have hcardI : (I.card : ℝ) = I'.card + 1 := by
        rw [← card_erase_add_one hxI]; push_cast; ring
      by_cases hacc : Feasible C (insert x (greedy C l))
      · rw [greedy, ite_eq_left hacc]
        rw [sum_insert hxG, card_insert_of_notMem hxG, hsumI, hcardI]
        have := ih hnd' hsort' c hc' I' hI'F hI'l
        push_cast
        linarith
      · rw [greedy, ite_eq_right hacc]
        -- greedy on the tail cannot be enlarged by `x` either
        have hmax : ∀ y ∈ (x :: l).toFinset, y ∉ greedy C l →
            ¬ Feasible C (insert y (greedy C l)) := by
          intro y hy hyG
          simp only [List.toFinset_cons, mem_insert] at hy
          rcases hy with rfl | hy
          · exact hacc
          · exact hGmax y hy hyG
        have hle : I.card ≤ (greedy C l).card := card_le_of_maximal hlam hGF hmax hIF hIl
        have hleR : (I.card : ℝ) ≤ (greedy C l).card := by exact_mod_cast hle
        have := ih hnd' hsort' (w x) hxle I' hI'F hI'l
        rw [hsumI]
        rw [hcardI] at hleR ⊢
        nlinarith [mul_le_mul_of_nonneg_right hcx
          (by linarith : (0 : ℝ) ≤ (greedy C l).card - (I'.card + 1))]
    · have hIl' : I ⊆ l.toFinset := by
        intro y hy
        have := hIl hy
        simp only [List.toFinset_cons, mem_insert] at this
        exact this.resolve_left (fun h => hxI (h ▸ hy))
      have := ih hnd' hsort' c hc' I hIF hIl'
      by_cases hacc : Feasible C (insert x (greedy C l))
      · rw [greedy, ite_eq_left hacc]
        rw [sum_insert hxG, card_insert_of_notMem hxG]
        push_cast
        linarith
      · rw [greedy, ite_eq_right hacc]
        exact this

/-- **Greedy optimality.** For laminar budgets and nonnegative weights, scanning contracts from
heaviest to lightest yields a maximum-weight feasible refusal set. -/
theorem greedy_optimal (hlam : Laminar C) (w : α → ℝ) (l : List α) (hnd : l.Nodup)
    (hsort : l.Pairwise (fun a b => w a ≤ w b)) (hw : ∀ y ∈ l, 0 ≤ w y)
    {I : Finset α} (hI : Feasible C I) (hIl : I ⊆ l.toFinset) :
    ∑ i ∈ I, w i ≤ ∑ i ∈ greedy C l, w i := by
  have := greedy_optimal_aux hlam w l hnd hsort 0 hw I hI hIl
  simpa using this

/-- **Cheapest acceptances.** The contracts greedy does not refuse form a cheapest set of
accepted contracts among all feasible explanations. -/
theorem greedy_cheapest_acceptances (hlam : Laminar C) (w : α → ℝ) (l : List α)
    (hnd : l.Nodup) (hsort : l.Pairwise (fun a b => w a ≤ w b)) (hw : ∀ y ∈ l, 0 ≤ w y)
    {R : Finset α} (hR : Feasible C R) (hRl : R ⊆ l.toFinset) :
    ∑ i ∈ l.toFinset \ greedy C l, w i ≤ ∑ i ∈ l.toFinset \ R, w i := by
  have hG := (greedy_spec (C := C) l).2.1
  have h1 := sum_sdiff hG (f := w)
  have h2 := sum_sdiff hRl (f := w)
  have := greedy_optimal hlam w l hnd hsort hw hR hRl
  linarith

/-! ### The bridge to the capacity test -/

/-- The capacity test `|(X ∪ R) ∩ Y| ≤ |X|` is the budget
`|R ∩ (Y \ X)| ≤ |X| - |X ∩ Y|` on the outside part of `Y`. -/
theorem capacity_iff_budget {X R Y : Finset α} :
    (Y ∩ (X ∪ R)).card ≤ X.card ↔ (R ∩ (Y \ X)).card ≤ X.card - (X ∩ Y).card := by
  have hsplit : (Y ∩ (X ∪ R)).card = (X ∩ Y).card + (R ∩ (Y \ X)).card := by
    have : Y ∩ (X ∪ R) = (X ∩ Y) ∪ (R ∩ (Y \ X)) := by
      ext a
      simp only [mem_inter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hY, hX | hR⟩
        · exact Or.inl ⟨hX, hY⟩
        · by_cases hX : a ∈ X
          · exact Or.inl ⟨hX, hY⟩
          · exact Or.inr ⟨hR, hY, hX⟩
      · rintro (⟨hX, hY⟩ | ⟨hR, hY, _⟩)
        · exact ⟨hY, Or.inl hX⟩
        · exact ⟨hY, Or.inr hR⟩
    rw [this, card_union_of_disjoint]
    exact disjoint_left.mpr fun a ha hb => (mem_sdiff.mp (mem_inter.mp hb).2).2 (mem_inter.mp ha).1
  have hXY : (X ∩ Y).card ≤ X.card := card_le_card inter_subset_left
  rw [hsplit]
  omega

/-- The budget system of a baseline and a family of observed menus. -/
def menuBudgets (X : Finset α) (Menus : Finset (Finset α)) : Finset (Finset α × ℕ) :=
  Menus.image fun Y => (Y \ X, X.card - (X ∩ Y).card)

/-- Refusals pass the capacity test on every observed menu exactly when they
are feasible for the menu budget system. -/
theorem feasible_menuBudgets_iff {X R : Finset α} (Menus : Finset (Finset α)) :
    Feasible (menuBudgets X Menus) R ↔ ∀ Y ∈ Menus, (Y ∩ (X ∪ R)).card ≤ X.card := by
  constructor
  · intro h Y hY
    exact capacity_iff_budget.mpr (h _ (mem_image.mpr ⟨Y, hY, rfl⟩))
  · intro h p hp
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hp
    exact capacity_iff_budget.mp (h Y hY)

/-! ### Laminarity cannot be dropped -/

/-- Two crossing menus with outside parts `{0, 1}` and `{1, 2}` and unit budgets. -/
def crossing : Finset (Finset (Fin 3) × ℕ) := {({0, 1}, 1), ({1, 2}, 1)}

/-- Weights `2, 3, 2`. -/
def crossingWeight (i : Fin 3) : ℕ := if i = 1 then 3 else 2

/-- Contracts listed from light to heavy, so greedy scans `1`, then `2`, then `0`. -/
def crossingOrder : List (Fin 3) := [0, 2, 1]

theorem crossing_not_laminar : ¬ Laminar crossing := by
  unfold Laminar crossing; decide

theorem crossingOrder_sorted :
    crossingOrder.Pairwise (fun a b => crossingWeight a ≤ crossingWeight b) := by decide

theorem greedy_crossing : greedy crossing crossingOrder = {1} := by decide

/-- **Greedy fails on crossing menus.** Greedy refuses only the heavy middle contract
(weight `3`), while refusing both outer contracts (weight `4`) is feasible. -/
theorem crossing_greedy_suboptimal :
    Feasible crossing ({0, 2} : Finset (Fin 3)) ∧
      ∑ i ∈ greedy crossing crossingOrder, crossingWeight i <
        ∑ i ∈ ({0, 2} : Finset (Fin 3)), crossingWeight i := by
  refine ⟨by unfold Feasible crossing; decide, ?_⟩
  rw [greedy_crossing, sum_singleton, sum_pair (by decide)]
  decide

/-- Three menus forming a triangle with unit budgets. -/
def triangle : Finset (Finset (Fin 3) × ℕ) := {({0, 1}, 1), ({1, 2}, 1), ({0, 2}, 1)}

/-- **The triangle is not a counterexample.** Its feasible refusal sets are exactly the sets of
size at most one, a uniform matroid, on which greedy is optimal. -/
theorem triangle_feasible_iff (R : Finset (Fin 3)) : Feasible triangle R ↔ R.card ≤ 1 := by
  revert R; unfold Feasible triangle; decide

/-! ### Laminarity is exactly what augmentation needs -/

/-- A family of menu outside parts is laminar: any two are nested or disjoint. -/
def LaminarFamily (𝓕 : Finset (Finset α)) : Prop :=
  ∀ S ∈ 𝓕, ∀ T ∈ 𝓕, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T

/-- The budget system that gives each set `E` of the family the budget `β E`. -/
def budgetsOf (𝓕 : Finset (Finset α)) (β : Finset α → ℕ) : Finset (Finset α × ℕ) :=
  𝓕.image fun E => (E, β E)

/-- The augmentation property of a budget system. -/
def Augmentable (C : Finset (Finset α × ℕ)) : Prop :=
  ∀ I J : Finset α, Feasible C I → Feasible C J → I.card < J.card →
    ∃ x ∈ J, x ∉ I ∧ Feasible C (insert x I)

/-- **Laminarity characterizes augmentation.** A family of sets is laminar exactly when every
choice of budgets yields a budget system with the augmentation property. For a crossing pair
`S`, `T`, unit budgets on both (and non-binding budgets elsewhere) make `{b}` with
`b ∈ S ∩ T` a feasible set that no element of the larger feasible set `{a, c}` with
`a ∈ S \ T`, `c ∈ T \ S` can enlarge. By the Rado–Edmonds theorem, augmentation is in turn
exactly what greedy needs to be optimal for every weighting. -/
theorem laminarFamily_iff_augmentable (𝓕 : Finset (Finset α)) :
    LaminarFamily 𝓕 ↔ ∀ β : Finset α → ℕ, Augmentable (budgetsOf 𝓕 β) := by
  constructor
  · intro hlam β I J hI hJ hlt
    refine exists_insert_of_card_lt ?_ hI hJ hlt
    intro p hp q hq
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hp
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hq
    exact hlam S hS T hT
  · intro haug
    by_contra hnot
    simp only [LaminarFamily, not_forall, not_or] at hnot
    obtain ⟨S, hS, T, hT, hST, hTS, hdis⟩ := hnot
    obtain ⟨a, haS, haT⟩ := not_subset.mp hST
    obtain ⟨c, hcT, hcS⟩ := not_subset.mp hTS
    obtain ⟨b, hbS, hbT⟩ := not_disjoint_iff.mp hdis
    have hab : a ≠ b := fun h => haT (h ▸ hbT)
    have hcb : c ≠ b := fun h => hcS (h ▸ hbS)
    have hac : a ≠ c := fun h => hcS (h ▸ haS)
    let β : Finset α → ℕ := fun E => if E = S ∨ E = T then 1 else E.card
    have hfeas : ∀ R : Finset α, (R ∩ S).card ≤ 1 → (R ∩ T).card ≤ 1 →
        Feasible (budgetsOf 𝓕 β) R := by
      intro R hRS hRT p hp
      obtain ⟨E, _, rfl⟩ := mem_image.mp hp
      simp only [β]
      split_ifs with hE
      · rcases hE with rfl | rfl
        · exact hRS
        · exact hRT
      · exact card_le_card inter_subset_right
    have hone : ∀ (R : Finset α) (x : α) (E : Finset α), R ∩ E ⊆ {x} → (R ∩ E).card ≤ 1 :=
      fun R x E h => (card_le_card h).trans (by simp)
    have hI : Feasible (budgetsOf 𝓕 β) {b} :=
      hfeas _ (hone _ b _ inter_subset_left) (hone _ b _ inter_subset_left)
    have hJ : Feasible (budgetsOf 𝓕 β) {a, c} := by
      refine hfeas _ (hone _ a _ ?_) (hone _ c _ ?_)
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
        rcases mem_insert.mp hx1 with rfl | hx1
        · simp
        · exact absurd (mem_singleton.mp hx1 ▸ hx2) hcS
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
        rcases mem_insert.mp hx1 with rfl | hx1
        · exact absurd hx2 haT
        · simpa using hx1
    have hlt : ({b} : Finset α).card < ({a, c} : Finset α).card := by
      rw [card_singleton, card_pair hac]; norm_num
    obtain ⟨x, hx, _, hfx⟩ := haug β _ _ hI hJ hlt
    have hβS : β S = 1 := by simp [β]
    have hβT : β T = 1 := by simp [β]
    rcases mem_insert.mp hx with rfl | hx
    · have h := hfx (S, β S) (mem_image.mpr ⟨S, hS, rfl⟩)
      rw [hβS] at h
      simp only at h
      have : ({x, b} : Finset α) ⊆ insert x {b} ∩ S := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl <;> simp [haS, hbS]
      have h2 := card_le_card this
      rw [card_pair hab] at h2
      omega
    · rw [mem_singleton.mp hx] at hfx
      have h := hfx (T, β T) (mem_image.mpr ⟨T, hT, rfl⟩)
      rw [hβT] at h
      simp only at h
      have : ({c, b} : Finset α) ⊆ insert c {b} ∩ T := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl <;> simp [hcT, hbT]
      have h2 := card_le_card this
      rw [card_pair hcb] at h2
      omega

end MathEconLib.Matching.LaminarRefusals
