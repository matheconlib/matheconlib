/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Matching.Contracts.StableSizeBound
import Mathlib.Tactic.FinCases

/-!
# Stable size bound: tightness and sharpness of the hypotheses

* `tightMarket`: a one-to-one market where a stable outcome of size `1`
  coexists with an individually rational outcome of size `2`, disjoint from
  it, so `|Y| + |A ∩ Y| = 2|A|` and the bound cannot be improved.
* `dropLADMarket n`: substitutable choice, no law of aggregate demand,
  stable size `1`, individually rational size `n`.
* `dropSubMarket n`: law of aggregate demand, no substitutability,
  stable size `1`, individually rational size `n`.

The two families show each hypothesis is necessary and that without either
one the ratio is unbounded.
-/

namespace MathEconLibTest.Matching.StableSizeBound

open MathEconLib.Matching MathEconLib.Choice

/-! ### Ranked unit-demand choice on an agent's own contracts -/

/-- Choose the lowest-ranked own contract in the menu, if any. -/
def topChoice {X : Type*} (own : Set X) (r : X → ℕ) : ChoiceFunction X where
  toFun Y := {x ∈ Y ∩ own | ∀ y ∈ Y ∩ own, r x ≤ r y}
  choose_subset _Y _ hx := hx.1.1

@[simp] theorem mem_topChoice {X : Type*} {own : Set X} {r : X → ℕ}
    {Y : Set X} {x : X} :
    x ∈ topChoice own r Y ↔ x ∈ Y ∩ own ∧ ∀ y ∈ Y ∩ own, r x ≤ r y :=
  Iff.rfl

theorem topChoice_unitDemand {X : Type*} {own : Set X} {r : X → ℕ}
    (hr : Set.InjOn r own) : (topChoice own r).UnitDemand := by
  intro Y x hx y hy
  exact hr hx.1.2 hy.1.2 (le_antisymm (hx.2 y hy.1) (hy.2 x hx.1))

theorem topChoice_consistent {X : Type*} [Finite X] {own : Set X} {r : X → ℕ}
    (hr : Set.InjOn r own) : (topChoice own r).Consistent := by
  intro Y Z hCY hZY
  ext x
  constructor
  · intro hx
    -- A minimizer of `Y ∩ own` is chosen from `Y`, hence lies in `Z`;
    -- minimality on both sides and injectivity identify it with `x`.
    have hne : (Y ∩ own).Nonempty := ⟨x, hZY hx.1.1, hx.1.2⟩
    obtain ⟨w, hw, hwmin⟩ :=
      (Set.toFinite (Y ∩ own)).exists_minimalFor r (Y ∩ own) hne
    have hwle : ∀ y ∈ Y ∩ own, r w ≤ r y := by
      intro y hy
      by_contra h
      exact absurd (hwmin hy (le_of_not_ge h)) (not_le_of_gt (lt_of_not_ge h))
    have hwC : w ∈ topChoice own r Y := ⟨hw, hwle⟩
    have hwZ : w ∈ Z ∩ own := ⟨hCY hwC, hw.2⟩
    have h1 : r x ≤ r w := hx.2 w hwZ
    have h2 : r w ≤ r x := hwle x ⟨hZY hx.1.1, hx.1.2⟩
    have : x = w := hr hx.1.2 hw.2 (le_antisymm h1 h2)
    rw [this]; exact hwC
  · intro hx
    exact ⟨⟨hCY hx, hx.1.2⟩,
      fun y hy => hx.2 y ⟨hZY hy.1, hy.2⟩⟩

/-! ### Tightness: stable size 1, individually rational size 2 -/

/-- Contracts `0, 1, 2` are `m₁w₁, m₁w₂, m₂w₁`. Buyer `0` prefers `0` to `1`;
seller `0` prefers `0` to `2`. The stable outcome `{0}` and the individually
rational outcome `{1, 2}` attain equality in the size bound. -/
def tightMarket : Market (Fin 2) (Fin 2) (Fin 3) where
  buyer x := if x = 2 then 1 else 0
  seller x := if x = 1 then 1 else 0
  choiceB b := topChoice {x | (if x = 2 then (1 : Fin 2) else 0) = b}
    (fun x => if b = 0 then x.val else if x = 2 then 0 else x.val + 1)
  choiceS s := topChoice {x | (if x = 1 then (1 : Fin 2) else 0) = s}
    (fun x => if s = 0 then (if x = 0 then 0 else if x = 2 then 1 else 2)
      else if x = 1 then 0 else x.val + 1)
  buyer_eq_of_mem := by
    intro b _Y _x hx; exact (mem_topChoice.mp hx).1.2
  seller_eq_of_mem := by
    intro s _Y _x hx; exact (mem_topChoice.mp hx).1.2

theorem tightMarket_substitutable : tightMarket.Substitutable := by
  constructor <;> intro b
  · exact ChoiceFunction.UnitDemand.substitutable
      (topChoice_unitDemand (by
        intro x hx y hy h
        fin_cases b <;> fin_cases x <;> fin_cases y <;>
          simp_all))
      (topChoice_consistent (by
        intro x hx y hy h
        fin_cases b <;> fin_cases x <;> fin_cases y <;>
          simp_all))
  · exact ChoiceFunction.UnitDemand.substitutable
      (topChoice_unitDemand (by
        intro x hx y hy h
        fin_cases b <;> fin_cases x <;> fin_cases y <;>
          simp_all))
      (topChoice_consistent (by
        intro x hx y hy h
        fin_cases b <;> fin_cases x <;> fin_cases y <;>
          simp_all))

theorem tightMarket_sizeMonotone : tightMarket.SizeMonotone := by
  constructor <;> intro b
  · exact ChoiceFunction.UnitDemand.sizeMonotone
      (topChoice_unitDemand (by
        intro x hx y hy h
        fin_cases b <;> fin_cases x <;> fin_cases y <;>
          simp_all))
      (topChoice_consistent (by
        intro x hx y hy h
        fin_cases b <;> fin_cases x <;> fin_cases y <;>
          simp_all))
  · exact ChoiceFunction.UnitDemand.sizeMonotone
      (topChoice_unitDemand (by
        intro x hx y hy h
        fin_cases b <;> fin_cases x <;> fin_cases y <;>
          simp_all))
      (topChoice_consistent (by
        intro x hx y hy h
        fin_cases b <;> fin_cases x <;> fin_cases y <;>
          simp_all))

theorem tightMarket_stable : tightMarket.Stable {0} := by
  refine Market.PairwiseStable.stable_of_substitutable tightMarket
    tightMarket_substitutable ⟨?_, ?_⟩
  · constructor <;> intro b <;> fin_cases b <;>
      ext x <;> fin_cases x <;>
      simp [tightMarket, Market.buyerSide, Market.sellerSide]
  · intro z hz
    fin_cases z <;>
      simp [tightMarket, Market.blocks_singleton_iff] at hz

theorem tightMarket_indRational : tightMarket.IndRational {1, 2} := by
  constructor <;> intro b <;> fin_cases b <;>
    ext x <;> fin_cases x <;>
    simp [tightMarket, Market.buyerSide, Market.sellerSide]

/-- The bound is attained: `|{1,2}| + |{0} ∩ {1,2}| = 2 * |{0}|`. -/
theorem tightMarket_equality :
    ({1, 2} : Set (Fin 3)).ncard + ({0} ∩ {1, 2} : Set (Fin 3)).ncard
      = 2 * ({0} : Set (Fin 3)).ncard := by
  have h1 : ({1, 2} : Set (Fin 3)).ncard = 2 :=
    Set.ncard_pair (by decide)
  have h2 : ({0} ∩ {1, 2} : Set (Fin 3)) = ∅ := by
    ext x; fin_cases x <;> simp
  simp [h1, h2]

/-! ### Dropping one hypothesis: unbounded ratio -/

/-- A seller who accepts exactly their own contract. -/
def ownChoice {n : ℕ} (s : Option (Fin n)) :
    ChoiceFunction (Option (Fin n)) where
  toFun Y := Y ∩ {s}
  choose_subset _ _ hx := hx.1

@[simp] theorem mem_ownChoice {n : ℕ} {s : Option (Fin n)}
    {Y : Set (Option (Fin n))} {x : Option (Fin n)} :
    x ∈ ownChoice s Y ↔ x ∈ Y ∧ x = s := Iff.rfl

theorem ownChoice_substitutable {n : ℕ} (s : Option (Fin n)) :
    (ownChoice s).Substitutable := by
  rw [ChoiceFunction.substitutable_iff_chernoff]
  intro W V hWV x hx
  exact ⟨hx.2, hx.1.2⟩

theorem ownChoice_sizeMonotone {n : ℕ} (s : Option (Fin n)) :
    (ownChoice s).SizeMonotone := by
  intro Y Z hZ hYZ
  exact Set.ncard_le_ncard (Set.inter_subset_inter_left _ hYZ)
    (hZ.subset Set.inter_subset_left)

/-- Buyer choice with substitutability but no law of aggregate demand:
the special contract `none` crowds out everything else. -/
def crowdOutChoice (n : ℕ) : ChoiceFunction (Option (Fin n)) where
  toFun Y := {x ∈ Y | none ∈ Y → x = none}
  choose_subset _Y _ hx := hx.1

@[simp] theorem mem_crowdOutChoice {n : ℕ}
    {Y : Set (Option (Fin n))} {x : Option (Fin n)} :
    x ∈ crowdOutChoice n Y ↔ x ∈ Y ∧ (none ∈ Y → x = none) := Iff.rfl

theorem crowdOutChoice_eq_of_none_mem {n : ℕ}
    {Y : Set (Option (Fin n))} (h : none ∈ Y) :
    crowdOutChoice n Y = {none} := by
  ext x
  constructor
  · intro hx; exact hx.2 h
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨hx ▸ h, fun _ => hx⟩

theorem crowdOutChoice_eq_of_none_not_mem {n : ℕ}
    {Y : Set (Option (Fin n))} (h : none ∉ Y) :
    crowdOutChoice n Y = Y := by
  ext x; simp [h]

theorem crowdOutChoice_substitutable (n : ℕ) :
    (crowdOutChoice n).Substitutable := by
  rw [ChoiceFunction.substitutable_iff_chernoff]
  intro W V hWV x hx
  by_cases hV : none ∈ V
  · have hxnone : x = none := hx.1.2 hV
    have hW : none ∈ W := hxnone ▸ hx.2
    exact ⟨hx.2, fun _ => hxnone⟩
  · have hW : none ∉ W := fun h => hV (hWV h)
    exact ⟨hx.2, fun h => absurd h hW⟩

theorem crowdOutChoice_not_sizeMonotone {n : ℕ} (hn : 2 ≤ n) :
    ¬ (crowdOutChoice n).SizeMonotone := by
  intro h
  have hle := h (Set.toFinite (Set.univ : Set (Option (Fin n))))
    (Set.subset_univ (Set.range some))
  have h1 : (crowdOutChoice n (Set.range some)).ncard = n := by
    rw [crowdOutChoice_eq_of_none_not_mem (by simp)]
    simp [Set.ncard_range_of_injective (Option.some_injective (Fin n))]
  have h2 : (crowdOutChoice n (Set.univ : Set (Option (Fin n)))).ncard = 1 := by
    rw [crowdOutChoice_eq_of_none_mem (by simp)]; simp
  omega

/-- One buyer, one seller per contract; the buyer's choice is the parameter. -/
def oneBuyerMarket {n : ℕ} (C : ChoiceFunction (Option (Fin n))) :
    Market Unit (Option (Fin n)) (Option (Fin n)) where
  buyer _ := ()
  seller := id
  choiceB _ := C
  choiceS := ownChoice
  buyer_eq_of_mem := by
    intro _b _Y _x _hx; exact Subsingleton.elim _ _
  seller_eq_of_mem := by
    intro _s _Y _x hx; exact (mem_ownChoice.mp hx).2

theorem oneBuyerMarket_stable {n : ℕ} {C : ChoiceFunction (Option (Fin n))}
    (hCsub : C.Substitutable)
    (hCnone : C {none} = {none})
    (hCblock : ∀ i : Fin n, some i ∉ C (insert (some i) {none})) :
    (oneBuyerMarket C).Stable {none} := by
  have hsub : (oneBuyerMarket C).Substitutable :=
    ⟨fun _ => hCsub, fun s => ownChoice_substitutable s⟩
  refine Market.PairwiseStable.stable_of_substitutable _ hsub ⟨?_, ?_⟩
  · constructor
    · intro b
      simp [oneBuyerMarket, Market.buyerSide, hCnone]
    · intro s
      ext x
      simp [oneBuyerMarket, ownChoice, Market.sellerSide]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · intro z hz
    rw [Market.blocks_singleton_iff] at hz
    obtain ⟨hzA, hzB, -⟩ := hz
    cases z with
    | none => exact hzA rfl
    | some i => exact hCblock i hzB

theorem oneBuyerMarket_indRational {n : ℕ}
    {C : ChoiceFunction (Option (Fin n))}
    (hCrange : C (Set.range some) = Set.range some) :
    (oneBuyerMarket C).IndRational (Set.range some) := by
  constructor
  · intro b
    ext x
    simp only [oneBuyerMarket, Market.buyerSide, and_true]
    rw [hCrange]
    exact Iff.rfl
  · intro s
    ext x
    simp [oneBuyerMarket, Market.sellerSide]

theorem oneBuyerMarket_sizes {n : ℕ} {_C : ChoiceFunction (Option (Fin n))} :
    (Set.range (some : Fin n → Option (Fin n))).ncard = n
      ∧ ({none} : Set (Option (Fin n))).ncard = 1
      ∧ ({none} ∩ Set.range some : Set (Option (Fin n))).ncard = 0 := by
  refine ⟨?_, by simp, by simp⟩
  simp [Set.ncard_range_of_injective (Option.some_injective (Fin n))]

/-- Without the law of aggregate demand the ratio is unbounded, even with
substitutability on both sides. -/
def dropLADMarket (n : ℕ) :
    Market Unit (Option (Fin n)) (Option (Fin n)) :=
  oneBuyerMarket (crowdOutChoice n)

theorem dropLAD_unbounded (k : ℕ) :
    ∃ n, k < n ∧ (dropLADMarket n).Substitutable
      ∧ ¬ (dropLADMarket n).SizeMonotone
      ∧ (dropLADMarket n).Stable {none}
      ∧ (dropLADMarket n).IndRational (Set.range some)
      ∧ ¬ (Set.range (some : Fin n → Option (Fin n))).ncard
          + ({none} ∩ Set.range some : Set (Option (Fin n))).ncard
          ≤ 2 * ({none} : Set (Option (Fin n))).ncard := by
  refine ⟨k + 3, by omega, ⟨fun _ => crowdOutChoice_substitutable _,
    fun s => ownChoice_substitutable s⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    exact crowdOutChoice_not_sizeMonotone (n := k + 3) (by omega) (h.1 ())
  · refine oneBuyerMarket_stable (crowdOutChoice_substitutable _) ?_ ?_
    · exact crowdOutChoice_eq_of_none_mem rfl
    · intro i hx
      rw [crowdOutChoice_eq_of_none_mem (by simp)] at hx
      simp at hx
  · refine oneBuyerMarket_indRational ?_
    exact crowdOutChoice_eq_of_none_not_mem (by simp)
  · obtain ⟨h1, h2, h3⟩ := oneBuyerMarket_sizes (n := k + 3)
      (_C := crowdOutChoice (k + 3))
    omega

/-! ### Dropping substitutability: the maximal contract is rejected -/

/-- Index of a contract: `none` is `0`, `some i` is `i + 1`. -/
def contractIndex {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val + 1

theorem contractIndex_injective {n : ℕ} :
    Function.Injective (contractIndex (n := n)) := by
  intro x y h
  cases x <;> cases y <;> simp [contractIndex] at h ⊢
  exact Fin.ext h

/-- Seller choice satisfying the law of aggregate demand but not
substitutability: when the special contract `none` is present, the
highest-indexed other contract is rejected; otherwise everything is chosen.
Any blocking set therefore loses its maximal contract. -/
def maxRemoveChoice (n : ℕ) : ChoiceFunction (Option (Fin n)) where
  toFun S := {x ∈ S | ¬ (none ∈ S ∧ x ≠ none
    ∧ ∀ y ∈ S, y ≠ none → contractIndex y ≤ contractIndex x)}
  choose_subset _ _ hx := hx.1

@[simp] theorem mem_maxRemoveChoice {n : ℕ}
    {S : Set (Option (Fin n))} {x : Option (Fin n)} :
    x ∈ maxRemoveChoice n S ↔ x ∈ S ∧ ¬ (none ∈ S ∧ x ≠ none
      ∧ ∀ y ∈ S, y ≠ none → contractIndex y ≤ contractIndex x) :=
  Iff.rfl

theorem maxRemoveChoice_eq_of_none_not_mem {n : ℕ}
    {S : Set (Option (Fin n))} (h : none ∉ S) :
    maxRemoveChoice n S = S := by
  ext x; simp [h]

theorem maxRemoveChoice_sizeMonotone (n : ℕ) :
    (maxRemoveChoice n).SizeMonotone := by
  intro Y Z hZ hYZ
  have hsub : maxRemoveChoice n Z ⊆ Z := (maxRemoveChoice n).choose_subset Z
  have hle : (maxRemoveChoice n Y).ncard ≤ Y.ncard :=
    Set.ncard_le_ncard ((maxRemoveChoice n).choose_subset Y)
      (hZ.subset hYZ)
  -- The chosen set from `Z` removes at most one contract.
  have hge : Z.ncard ≤ (maxRemoveChoice n Z).ncard + 1 := by
    by_cases htrig : none ∈ Z ∧ (Z \ {none}).Nonempty
    · obtain ⟨m, hm, hmmax⟩ :=
        (hZ.subset Set.sdiff_subset).exists_maximalFor contractIndex
          (Z \ {none}) htrig.2
      have hCeq : maxRemoveChoice n Z = Z \ {m} := by
        ext x
        constructor
        · intro hx
          refine ⟨hx.1, ?_⟩
          intro hxm
          apply hx.2
          refine ⟨htrig.1, ?_, ?_⟩
          · rw [hxm]; exact hm.2
          · intro y hy hyne
            rw [hxm]
            by_contra h
            exact absurd (hmmax ⟨hy, hyne⟩ (le_of_not_ge h))
              (not_le_of_gt (lt_of_not_ge h))
        · intro hx
          refine ⟨hx.1, ?_⟩
          rintro ⟨-, hxne, hxmax⟩
          apply hx.2
          apply contractIndex_injective
          exact le_antisymm
            (by
              by_contra h
              exact absurd (hmmax ⟨hx.1, hxne⟩ (le_of_not_ge h))
                (not_le_of_gt (lt_of_not_ge h)))
            (hxmax m hm.1 hm.2)
      rw [hCeq]
      have := Set.ncard_sdiff_singleton_add_one (a := m) (s := Z)
        hm.1 hZ
      omega
    · have hCeq : maxRemoveChoice n Z = Z := by
        ext x
        constructor
        · intro hx; exact hx.1
        · intro hx
          refine ⟨hx, fun hbad => htrig ⟨hbad.1, x, hx, hbad.2.1⟩⟩
      rw [hCeq]; omega
  by_cases hEq : Y = Z
  · rw [hEq]
  · have hlt : Y.ncard < Z.ncard :=
      Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hYZ, hEq⟩) hZ
    omega

theorem maxRemoveChoice_not_substitutable {n : ℕ} (hn : 2 ≤ n) :
    ¬ (maxRemoveChoice n).Substitutable := by
  rw [ChoiceFunction.substitutable_iff_chernoff]
  intro hch
  have hsub : ({none, some ⟨0, by omega⟩} : Set (Option (Fin n)))
      ⊆ {none, some ⟨0, by omega⟩, some ⟨1, by omega⟩} := by
    intro x hx; simp at hx ⊢; tauto
  have hmem : some ⟨0, by omega⟩
      ∈ maxRemoveChoice n {none, some ⟨0, by omega⟩, some ⟨1, by omega⟩}
      ∩ {none, some ⟨0, by omega⟩} := by
    constructor
    · refine ⟨by simp, ?_⟩
      rintro ⟨-, -, hmax⟩
      have := hmax (some ⟨1, by omega⟩) (by simp) (by simp)
      simp only [contractIndex] at this
      omega
    · simp
  have := hch hsub hmem
  apply this.2
  refine ⟨by simp, by simp, ?_⟩
  intro y hy hyne
  simp at hy
  rcases hy with rfl | rfl
  · exact absurd rfl hyne
  · exact le_rfl

/-- One buyer who accepts everything, one seller with `maxRemoveChoice`. -/
def dropSubMarket (n : ℕ) :
    Market Unit Unit (Option (Fin n)) where
  buyer _ := ()
  seller _ := ()
  choiceB _ := ⟨id, fun _ => Set.Subset.rfl⟩
  choiceS _ := maxRemoveChoice n
  buyer_eq_of_mem := by
    intro _b _Y _x _hx; exact Subsingleton.elim _ _
  seller_eq_of_mem := by
    intro _s _Y _x _hx; exact Subsingleton.elim _ _

theorem dropSubMarket_stable (n : ℕ) :
    (dropSubMarket n).Stable {none} := by
  constructor
  · constructor <;> intro b
    · ext x
      simp only [dropSubMarket, Market.buyerSide, Set.mem_singleton_iff,
        and_true]
      exact Iff.rfl
    · ext x
      simp only [dropSubMarket, Market.sellerSide, mem_maxRemoveChoice,
        Set.mem_singleton_iff, and_true]
      constructor
      · intro hx; exact hx.1
      · intro hx; exact ⟨hx, fun hbad => hbad.2.1 hx⟩
  · rintro Z ⟨hZne, hZdisj, -, hS⟩
    obtain ⟨m, hmZ, hmmax⟩ :=
      (Set.toFinite Z).exists_maximalFor contractIndex Z hZne
    have hmne : m ≠ none := by
      intro h
      rw [h] at hmZ
      exact Set.disjoint_left.mp hZdisj hmZ rfl
    have hmem := hS () (show m ∈ (dropSubMarket n).sellerSide () Z from
      ⟨hmZ, rfl⟩)
    apply hmem.2
    refine ⟨by simp, hmne, ?_⟩
    intro y hy hyne
    simp at hy
    rcases hy with rfl | hyZ
    · exact absurd rfl hyne
    · by_contra h
      exact absurd (hmmax hyZ (le_of_not_ge h))
        (not_le_of_gt (lt_of_not_ge h))

theorem dropSubMarket_indRational (n : ℕ) :
    (dropSubMarket n).IndRational (Set.range some) := by
  constructor <;> intro b
  · ext x
    simp only [dropSubMarket, Market.buyerSide, and_true]
    exact Iff.rfl
  · ext x
    have h : maxRemoveChoice n (Set.range some) = Set.range some :=
      maxRemoveChoice_eq_of_none_not_mem (by simp)
    simp [dropSubMarket, Market.sellerSide, h]

/-- Without substitutability the ratio is unbounded, even with the law of
aggregate demand on both sides. -/
theorem dropSub_unbounded (k : ℕ) :
    ∃ n, k < n ∧ (dropSubMarket n).SizeMonotone
      ∧ ¬ (dropSubMarket n).Substitutable
      ∧ (dropSubMarket n).Stable {none}
      ∧ (dropSubMarket n).IndRational (Set.range some)
      ∧ ¬ (Set.range (some : Fin n → Option (Fin n))).ncard
          + ({none} ∩ Set.range some : Set (Option (Fin n))).ncard
          ≤ 2 * ({none} : Set (Option (Fin n))).ncard := by
  refine ⟨k + 3, by omega, ⟨fun _ => ?_, fun _ =>
    maxRemoveChoice_sizeMonotone _⟩, ?_, dropSubMarket_stable _,
    dropSubMarket_indRational _, ?_⟩
  · intro Y Z hZ hYZ
    exact Set.ncard_le_ncard hYZ hZ
  · intro h
    exact maxRemoveChoice_not_substitutable (n := k + 3) (by omega) (h.2 ())
  · have h1 : (Set.range (some : Fin (k + 3) → Option (Fin (k + 3)))).ncard
        = k + 3 := by
      simp [Set.ncard_range_of_injective (Option.some_injective (Fin (k + 3)))]
    simp [h1]

end MathEconLibTest.Matching.StableSizeBound
