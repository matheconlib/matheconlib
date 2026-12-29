/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Contracts.Completion
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.WithBot

/-!
# Contract assignments on a fixed set of doctors

For a set of doctors `W`, an assignment gives each member of `W` one of their
own contracts. Its image is the corresponding set of contracts. Two assignments
on `W` may specify different wages, shifts or duties for the same doctors.

Once doctors rank their own contracts, the pointwise order compares assignments
doctor by doctor. The meet gives each doctor the worse of their two contracts.
This construction requires no stability assumptions.

The single-hospital market below places every own contract above unemployment.
Term-independent hiring is a separate restriction on the hospital. It means
that changing the offers while keeping the same doctors represented cannot
change whom the hospital hires. Which contracts it selects may still depend
on the entire menu.
-/

@[expose] public section

namespace MathEconLib.Matching

open MathEconLib.Choice

/-- An assignment of one contract to every doctor on the given set of doctors. -/
abbrev ContractAssignment {S X : Type*} (seller : X → S) (W : Set S) :=
  ∀ i : W, {x : X // seller x = i.1}

namespace ContractAssignment

variable {S X : Type*} {seller : X → S} {W : Set S}

/-- The contracts assigned to the doctors on the set of employed doctors. -/
def terms (A : ContractAssignment seller W) : Set X :=
  Set.range fun i ↦ (A i).1

theorem term_mem_terms (A : ContractAssignment seller W) (i : W) : (A i).1 ∈ A.terms :=
  ⟨i, rfl⟩

theorem mem_terms_iff {A : ContractAssignment seller W} {x : X} (i : W)
    (h : seller x = i.1) : x ∈ A.terms ↔ (A i).1 = x := by
  constructor
  · rintro ⟨j, hj⟩
    have hji : j = i := Subtype.ext ((A j).2.symm.trans ((congrArg seller hj).trans h))
    subst j
    exact hj
  · exact fun hA ↦ ⟨i, hA⟩

@[simp] theorem image_terms (A : ContractAssignment seller W) : seller '' A.terms = W := by
  ext i
  constructor
  · rintro ⟨x, ⟨j, hj⟩, hi⟩
    have hj' : j.1 = i := (A j).2.symm.trans ((congrArg seller hj).trans hi)
    exact hj' ▸ j.2
  · intro hi
    let j : W := ⟨i, hi⟩
    exact ⟨(A j).1, A.term_mem_terms j, (A j).2⟩

theorem injOn_terms (A : ContractAssignment seller W) : Set.InjOn seller A.terms := by
  intro x hx y hy hxy
  obtain ⟨i, rfl⟩ := hx
  exact (mem_terms_iff i (hxy.symm.trans (A i).2)).mp hy

theorem terms_injective :
    Function.Injective (terms (seller := seller) (W := W)) := by
  intro A B h
  funext i
  apply Subtype.ext
  exact (mem_terms_iff i (B i).2).mp (h.symm ▸ B.term_mem_terms i)

theorem exists_terms_eq {Y : Set X} (hY : Set.InjOn seller Y) (hR : seller '' Y = W) :
    ∃ A : ContractAssignment seller W, A.terms = Y := by
  have hex (i : W) : ∃ x ∈ Y, seller x = i.1 := by
    have hi : i.1 ∈ seller '' Y := hR.symm ▸ i.2
    exact hi
  choose x hx hs using hex
  let A : ContractAssignment seller W := fun i ↦ ⟨x i, hs i⟩
  refine ⟨A, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hx i
  · intro y hy
    have hi : seller y ∈ W := hR ▸ Set.mem_image_of_mem seller hy
    let i : W := ⟨seller y, hi⟩
    exact ⟨i, hY (hx i) hy (hs i)⟩

variable [∀ i, LinearOrder {x : X // seller x = i}]

/-- The menu obtained by adding to `A` every offer its doctor would accept
as a single deviation. This includes all better terms for incumbents and all
terms for unemployed doctors. A doctor may accept several offers separately
even though at most one can be signed. -/
def improvementMenu (A : ContractAssignment seller W) : Set X :=
  {x | ∀ i : W, ∀ h : seller x = i.1,
    A i ≤ (⟨x, h⟩ : {y : X // seller y = i.1})}

theorem terms_subset_improvementMenu_iff {A B : ContractAssignment seller W} :
    B.terms ⊆ A.improvementMenu ↔ A ≤ B := by
  constructor
  · intro h i
    exact h (B.term_mem_terms i) i (B i).2
  · intro h x hx i hxi
    have heq : B i = (⟨x, hxi⟩ : {y : X // seller y = i.1}) :=
      Subtype.ext ((mem_terms_iff i hxi).mp hx)
    exact heq ▸ h i

theorem terms_subset_improvementMenu (A : ContractAssignment seller W) :
    A.terms ⊆ A.improvementMenu :=
  terms_subset_improvementMenu_iff.mpr le_rfl

/-- The improvement menu represents every doctor who has a contract. Incumbents
have their assigned terms, and every outside doctor's terms are available. -/
theorem image_improvementMenu (A : ContractAssignment seller W) :
    seller '' A.improvementMenu = Set.range seller := by
  refine Set.Subset.antisymm (Set.image_subset_range seller _) ?_
  rintro _ ⟨x, rfl⟩
  by_cases hs : seller x ∈ W
  · exact Set.image_mono A.terms_subset_improvementMenu (A.image_terms.symm ▸ hs)
  · exact ⟨x, fun i hi ↦ (hs (hi ▸ i.property)).elim, rfl⟩

/-- For an incumbent, a new term in the improvement menu is a strict improvement. -/
theorem mem_improvementMenu_sdiff_terms_iff {A : ContractAssignment seller W} {x : X}
    (i : W) (h : seller x = i.1) :
    x ∈ A.improvementMenu \ A.terms ↔ A i < (⟨x, h⟩ : {y : X // seller y = i.1}) := by
  constructor
  · rintro ⟨hx, hn⟩
    exact lt_of_le_of_ne (hx i h) (fun he ↦ hn ((mem_terms_iff i h).mpr (congrArg Subtype.val he)))
  · intro hx
    refine ⟨?_, fun hm ↦ hx.ne (Subtype.ext ((mem_terms_iff i h).mp hm))⟩
    intro j hj
    have he : j = i := Subtype.ext (hj.symm.trans h)
    subst j
    exact hx.le

/-- An offer improves on the worse of two assignments for its doctor exactly
when it improves on at least one. Outside doctors accept every offer in all three cases. -/
theorem improvementMenu_inf_sdiff_terms (A B : ContractAssignment seller W) :
    (A ⊓ B).improvementMenu \ (A ⊓ B).terms =
      (A.improvementMenu \ A.terms) ∪ (B.improvementMenu \ B.terms) := by
  ext x
  by_cases hs : seller x ∈ W
  · let i : W := ⟨seller x, hs⟩
    simp only [Set.mem_union, mem_improvementMenu_sdiff_terms_iff (x := x) i rfl]
    change min (A i) (B i) < (⟨x, rfl⟩ : {y : X // seller y = i.1}) ↔ _
    exact min_lt_iff
  · have outside (P : ContractAssignment seller W) : x ∈ P.improvementMenu \ P.terms :=
      ⟨fun i hi ↦ (hs (hi ▸ i.property)).elim,
        fun hx ↦ hs (P.image_terms ▸ Set.mem_image_of_mem seller hx)⟩
    exact ⟨fun _ ↦ Or.inl (outside A), fun _ ↦ outside _⟩

/-- The hospital keeps exactly the assignment as any subset of the doctors'
improving offers is added. The interval includes both the assignment itself and
the entire improvement menu. This property imposes no condition on other menus. -/
def FixedOnImprovementInterval (A : ContractAssignment seller W) (C : ChoiceFunction X) : Prop :=
  ∀ Y, A.terms ⊆ Y → Y ⊆ A.improvementMenu → C Y = A.terms

/-- Under IRC the test throughout the interval reduces to its largest menu. -/
theorem fixedOnImprovementInterval_iff {A : ContractAssignment seller W} {C : ChoiceFunction X}
    (hC : C.Consistent) :
    A.FixedOnImprovementInterval C ↔ C A.improvementMenu = A.terms := by
  exact ⟨fun h ↦ h _ A.terms_subset_improvementMenu Set.Subset.rfl, fun h Y hAY hY ↦
    (hC (h.le.trans hAY) hY).trans h⟩

theorem improvementMenu_antitone :
    Antitone (improvementMenu (seller := seller) (W := W)) := by
  intro A B hAB x hx i hi
  exact (hAB i).trans (hx i hi)

/-- The meet assigns each doctor a term already present in one input assignment. -/
theorem terms_inf_subset (A B : ContractAssignment seller W) :
    (A ⊓ B).terms ⊆ A.terms ∪ B.terms := by
  rintro _ ⟨i, rfl⟩
  change ((A i ⊓ B i).1 : X) ∈ A.terms ∪ B.terms
  rcases le_total (A i) (B i) with h | h
  · rw [inf_eq_left.mpr h]
    exact Or.inl (A.term_mem_terms i)
  · rw [inf_eq_right.mpr h]
    exact Or.inr (B.term_mem_terms i)

theorem exists_favourite_term [Finite X] (hW : W ⊆ Set.range seller) (i : W) :
    ∃ x : {x : X // seller x = i.1}, ∀ y : {x : X // seller x = i.1}, y ≤ x := by
  obtain ⟨x, hx⟩ := hW i.2
  let : Nonempty {x : X // seller x = i.1} := ⟨⟨x, hx⟩⟩
  exact Finite.exists_max id

/-- Give each hired doctor their favourite contract. -/
noncomputable def favourite [Finite X] (hW : W ⊆ Set.range seller) :
    ContractAssignment seller W :=
  fun i ↦ Classical.choose (exists_favourite_term hW i)

theorem le_favourite_apply [Finite X] (hW : W ⊆ Set.range seller) (i : W)
    (x : {x : X // seller x = i.1}) : x ≤ favourite hW i :=
  Classical.choose_spec (exists_favourite_term hW i) x

theorem le_favourite [Finite X] (hW : W ⊆ Set.range seller)
    (A : ContractAssignment seller W) : A ≤ favourite hW :=
  fun i ↦ le_favourite_apply hW i (A i)

end ContractAssignment

section Hiring

variable {S X : Type*} {seller : X → S} {C : ChoiceFunction X}

/-- The menu offers at least one contract to every member of `W`.
Doctors outside `W` may also have offers. -/
def Covers (seller : X → S) (W : Set S) (Y : Set X) : Prop :=
  W ⊆ seller '' Y

/-- Adding offers preserves coverage. -/
theorem Covers.mono {W : Set S} {U V : Set X} (h : Covers seller W U)
    (hUV : U ⊆ V) : Covers seller W V :=
  h.trans (Set.image_mono hUV)

/-- Who is hired depends only on which doctors have offers. -/
def TermIndependentHiring (seller : X → S) (C : ChoiceFunction X) : Prop :=
  ∀ ⦃U V : Set X⦄, seller '' U = seller '' V → seller '' C U = seller '' C V

/-- A hospital with term-independent hiring can choose doctors first. To recover
the rule on a set of doctors, offer every contract of those doctors. -/
theorem termIndependentHiring_iff_exists_choice :
    TermIndependentHiring seller C ↔
      ∃ R : ChoiceFunction S, ∀ Y, seller '' C Y = R (seller '' Y) := by
  constructor
  · intro h
    let R : ChoiceFunction S := {
      toFun := fun I ↦ seller '' C (seller ⁻¹' I)
      choose_subset := by
        rintro I _ ⟨x, hx, rfl⟩
        exact C.choose_subset _ hx }
    refine ⟨R, fun Y ↦ h (U := Y) (V := seller ⁻¹' (seller '' Y)) ?_⟩
    exact (Set.image_preimage_eq_of_subset (Set.image_subset_range seller Y)).symm
  · rintro ⟨R, hR⟩ U V he
    rw [hR, hR, he]

/-- Two representations agree on every set of doctors who have contracts.
No menu can identify their choices on sets containing other doctors. -/
theorem hiring_choice_unique_on_range {R T : ChoiceFunction S}
    (hR : ∀ Y, seller '' C Y = R (seller '' Y))
    (hT : ∀ Y, seller '' C Y = T (seller '' Y))
    {I : Set S} (hI : I ⊆ Set.range seller) : R I = T I := by
  have he := (hR (seller ⁻¹' I)).symm.trans (hT (seller ⁻¹' I))
  rwa [Set.image_preimage_eq_of_subset hI] at he

end Hiring

section SingleHospital

variable {S X : Type*} (seller : X → S) (C : ChoiceFunction X)
  [∀ i, LinearOrder {x : X // seller x = i}]

/-- The single-hospital market in which each doctor accepts every one of their terms. -/
def singleHospitalMarket : Market Unit S X :=
  Market.ofSellerPreferences (fun _ ↦ ()) seller (fun _ ↦ C)
    (by intro b _ _ _; cases b; rfl)
    (fun i ↦ inferInstanceAs (LinearOrder (WithBot {x : X // seller x = i})))

theorem singleHospitalMarket_sellersUnitDemand : (singleHospitalMarket seller C).SellersUnitDemand :=
  Market.sellersUnitDemand_ofSellerPreferences _ _ _ _ _

theorem singleHospitalMarket_consistent_choiceS [Finite X] (i : S) :
    ((singleHospitalMarket seller C).choiceS i).Consistent :=
  Market.consistent_choiceS_ofSellerPreferences _ _ _ _ _ i

theorem mem_singleHospitalMarket_choiceS_iff {i : S} {Y : Set X} {x : X} :
    x ∈ (singleHospitalMarket seller C).choiceS i Y ↔
      x ∈ Y ∧ ∃ h : seller x = i, ∀ y ∈ Y, ∀ hy : seller y = i,
        (⟨y, hy⟩ : {z : X // seller z = i}) ≤ ⟨x, h⟩ := by
  let pref : LinearOrder (Option {z : X // seller z = i}) :=
    inferInstanceAs (LinearOrder (WithBot {z : X // seller z = i}))
  let e := Function.Embedding.subtype (fun z : X ↦ seller z = i)
  change x ∈ (ChoiceFunction.ofOptionLinearOrder pref).map e Y ↔ _
  rw [ChoiceFunction.mem_map_iff]
  constructor
  · rintro ⟨⟨z, hz⟩, hzY, rfl⟩
    have hh := (ChoiceFunction.mem_ofOptionLinearOrder pref).mp hzY
    refine ⟨hh.1, hz, fun y hy hyi ↦ ?_⟩
    exact WithBot.coe_le_coe.mp (hh.2.2 ⟨y, hyi⟩ hy)
  · rintro ⟨hx, hxi, hmax⟩
    refine ⟨⟨x, hxi⟩, (ChoiceFunction.mem_ofOptionLinearOrder pref).mpr ?_, rfl⟩
    refine ⟨hx, ?_, fun y hy ↦ WithBot.coe_le_coe.mpr (hmax y.1 hy y.2)⟩
    exact bot_le (α := WithBot {z : X // seller z = i}) (a := Option.some ⟨x, hxi⟩)

private theorem contract_le_congr {i j : S} (h : i = j) {x y : X}
    {hxi : seller x = i} {hyi : seller y = i} {hxj : seller x = j} {hyj : seller y = j} :
    ((⟨x, hxi⟩ : {z : X // seller z = i}) ≤ ⟨y, hyi⟩) ↔
      ((⟨x, hxj⟩ : {z : X // seller z = j}) ≤ ⟨y, hyj⟩) := by
  subst j
  rfl

/-- In the single-hospital market, the contracts doctors would accept one at
a time alongside an assignment are exactly its improvement menu. -/
theorem singleHospitalMarket_toBuyers_terms {W : Set S} (A : ContractAssignment seller W) :
    (singleHospitalMarket seller C).toBuyers A.terms = A.improvementMenu := by
  ext x
  rw [Market.mem_toBuyers, mem_singleHospitalMarket_choiceS_iff]
  constructor
  · rintro ⟨_, _, hmax⟩
    intro i hi
    exact (contract_le_congr seller hi).mp
      (hmax (A i).1 (Set.mem_insert_of_mem _ (A.term_mem_terms i)) ((A i).2.trans hi.symm))
  · intro hx
    refine ⟨Set.mem_insert _ _, rfl, ?_⟩
    intro y hy hyx
    rcases Set.mem_insert_iff.mp hy with rfl | ⟨i, rfl⟩
    · exact le_rfl
    · exact (contract_le_congr seller (hyx.symm.trans (A i).2)).mpr
        (hx i (hyx.symm.trans (A i).2))

end SingleHospital

end MathEconLib.Matching
