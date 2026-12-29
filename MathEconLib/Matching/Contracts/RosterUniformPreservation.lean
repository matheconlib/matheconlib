/-
Copyright (c) 2026 Scott Duke Kominers, MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers, MathEconLib contributors
-/
module

public import MathEconLib.Choice.Matching.SubstituteEnvelope
public import MathEconLib.Matching.Contracts.RosterStability

import Mathlib.Data.Set.Function
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Uniform preservation under term-independent staffing

A hospital may choose different terms for one doctor depending on the offers of
other doctors. A substitutable completion can help find a stable assignment, yet
also eliminate an assignment that was stable under the original rule. Accepting
an additional offer can create a new block. The question here is when a single
completion preserves **all** stable assignments at **every** ranking profile.

## The market

Doctors strictly rank their own contracts and prefer each to unemployment.
Menus may be infinite. Doctors choose their greatest available term if it exists
and nothing otherwise. The hospital `C` applies a staffing rule `R` that observes
only who has an offer.
The staffing identity `seller '' C Y = R (seller '' Y)` leaves the terms of the
selected doctors free to depend on the whole menu `Y`.

The final roster `R (Set.range seller)` consists of the doctors hired when every
contract is available. A **full** menu offers at least one term to each of these
doctors. It can include other doctors and several offers for the same doctor.
A **feasible** set contains at most one term per doctor. A completion `D` must
agree with `C` whenever the *choice* `D Y` is feasible, even if the menu `Y` is not.
With substitutability, a chosen contract remains chosen on every smaller menu containing it.

## Why full menus determine stability

Suppose `C` chooses feasibly on full menus and satisfies `FullMenuIRC`. This form of
irrelevance of rejected contracts (IRC) says that deleting any set of rejected
offers leaves the choice unchanged whenever the remaining menu is full.

Every full menu then hires exactly the final roster. If some of these doctors were
missing from a feasible assignment, they could block together with one offer apiece. Thus
every stable assignment is full. Testing a block adds offers to that assignment,
so the hospital is again choosing on a full menu. Agreement on full menus therefore
protects the entire stable set.

The canonical rule `uniformRosterCompletion` keeps `C` on full menus. Everywhere
else it takes every offered term of each doctor selected by `R`. This can retain
a term that `C` would drop when another doctor's offers disappear. The example in
`MathEconLibExamples.Matching.RosterUniformPreservation` needs just one such change.

## One rule for every ranking

Under the preceding hypotheses the following conditions are equivalent.

* At each profile some substitutable completion preserves all original stable
  assignments. This completion may depend on the profile.
* One substitutable completion gives exactly the original stable set at every profile.
* A substitutable completion exists and `C` satisfies `FullRosterContraction`. Each
  term chosen on a full menu stays chosen on every smaller full menu containing it.
* The canonical rule is substitutable. It is then the greatest uniformly preserving
  substitutable completion by inclusion of chosen contracts on each menu.

For necessity, one profile makes the choices on two nested full menus stable
simultaneously. The same completion must preserve both. Its choice on the union
of the two assignments forces contraction. Conversely, contraction handles reductions
to full menus. On a smaller partial menu, substitutability of staffing on represented
doctors keeps the doctor hired, and the canonical rule keeps all their offers.

A preserving completion can also satisfy IRC exactly when staffing satisfies
`StaffingIRCOnRange`, provided preservation is possible. Global hospital IRC
implies both IRC conditions. The canonical rule satisfies IRC if and only if
both hold, independently of substitutability.

## Testing a fixed rule

Suppose full menus hire exactly the final roster. Assume `FeasibleOnPairMenus`,
which tests feasibility of the hospital's choices only on menus with two offers
for one roster doctor, one for each other member and nothing else. For a fixed
substitutable completion, uniform preservation is equivalent to full-menu agreement
even if hiring on partial menus depends on terms. Agreement then forces feasibility
and IRC on all full menus.

In fact, contraction and pair-menu feasibility together are equivalent to full-menu
IRC and `OwnTermsDetermineChoice`. A hired doctor's chosen term then depends only
on that doctor's offers on full menus.

Under the staffing identity, preservation is also equivalent to lying below the
canonical rule on every menu. The two cycles in
`MathEconLibExamples.Matching.RosterPreservationCycle` explain why the converse
for completions chosen separately at each profile needs stronger assumptions.

Without a preservation requirement, the greatest substitutable completion, when
one exists, takes every term of every selected doctor on all menus. It is the
substitute envelope. Existence amounts to contraction of staffing on subsets of
`Set.range seller`. Without substitutability, `ChoiceFunction.unrestrictedCompletion`
is greatest and can take even the offers of doctors outside the selected set.

The fixed-profile stable-set result is in `RosterStableSets`. These results are part of
ongoing work on substitute completions and stable outcomes. The characterization with
explicit agreement on full menus was suggested by Svyable in the review of PR #358.
-/

@[expose] public section

namespace MathEconLib.Matching

open MathEconLib.Choice

variable {X S : Type*} {seller : X → S} {R : ChoiceFunction S} {C : ChoiceFunction X}

/-- On shrinking a menu to a full submenu, every chosen contract still offered
must remain chosen. Fullness of the smaller menu implies fullness of the larger one. -/
def FullRosterContraction (seller : X → S) (R : ChoiceFunction S)
    (C : ChoiceFunction X) : Prop :=
  ∀ ⦃U V : Set X⦄, U ⊆ V → RepresentsFinalRoster seller R U → C V ∩ U ⊆ C U

/-- Adding offers to a full menu leaves it full. -/
theorem RepresentsFinalRoster.mono {U V : Set X} (h : RepresentsFinalRoster seller R U)
    (hUV : U ⊆ V) : RepresentsFinalRoster seller R V :=
  h.trans (Set.image_mono hUV)

/-- Under staffing IRC, every full menu yields exactly the final roster. -/
theorem RepresentsFinalRoster.roster_eq {Y : Set X}
    (hY : RepresentsFinalRoster seller R Y) (hRIRC : R.Consistent) :
    R (seller '' Y) = R (Set.range seller) :=
  hRIRC hY (Set.image_subset_range seller Y)

/-- Staffing IRC on sets of doctors who have contracts. Choices involving
doctors outside the range of `seller` cannot affect the hospital. -/
def StaffingIRCOnRange (seller : X → S) (R : ChoiceFunction S) : Prop :=
  ∀ ⦃I J : Set S⦄, R J ⊆ I → I ⊆ J → J ⊆ Set.range seller → R I = R J

/-- Staffing IRC restricted to doctors with contracts already pins down the
hired set on every full menu. -/
theorem StaffingIRCOnRange.image_of_full (h : StaffingIRCOnRange seller R)
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    {Y : Set X} (hY : RepresentsFinalRoster seller R Y) :
    seller '' C Y = R (Set.range seller) :=
  (hRoster Y).trans (h hY (Set.image_subset_range seller Y) Set.Subset.rfl)

/-- A full menu hires exactly the final roster under full-menu IRC. Restore
every term of each represented doctor. This keeps staffing unchanged and
includes every term chosen from the universe, so full-menu IRC applies. -/
theorem FullMenuIRC.image_of_full (h : FullMenuIRC seller R C)
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    {Y : Set X} (hY : RepresentsFinalRoster seller R Y) :
    seller '' C Y = R (Set.range seller) := by
  have hAll := hRoster Set.univ
  rw [Set.image_univ] at hAll
  have hFull := hY.mono (Set.subset_preimage_image seller Y)
  have hKeep : C Set.univ ⊆ seller ⁻¹' (seller '' Y) := by
    intro x hx
    exact hY (hAll ▸ Set.mem_image_of_mem seller hx)
  have he := congrArg (Set.image seller) (h hFull hKeep (Set.subset_univ _))
  rw [hRoster, Set.image_preimage_eq_of_subset (Set.image_subset_range seller Y), hAll] at he
  exact (hRoster Y).trans he

-- Restrict a representative menu for J to I. Every completion agrees on
-- these two feasible menus, so either choice axiom passes to staffing.
private theorem exists_representatives {I J : Set S} (hIJ : I ⊆ J)
    (hJ : J ⊆ Set.range seller) :
    ∃ V : Set X, Set.InjOn seller V ∧ seller '' V = J ∧ seller '' (V ∩ seller ⁻¹' I) = I := by
  have hSurj : Set.SurjOn seller Set.univ J := by
    change J ⊆ seller '' Set.univ
    rw [Set.image_univ]
    exact hJ
  obtain ⟨V, -, hV, he⟩ := hSurj.exists_subset_injOn_image_eq
  refine ⟨V, hV, he, ?_⟩
  rw [Set.image_inter_preimage, he, Set.inter_eq_right.mpr hIJ]

/-- Any IRC completion forces staffing IRC on the represented doctors.
No consistency or feasibility assumption on the original hospital is needed. -/
theorem staffingIRCOnRange_of_completion {D : ChoiceFunction X}
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hComp : C.IsCompletionOf seller D) (hD : D.Consistent) :
    StaffingIRCOnRange seller R := by
  intro I J hRI hIJ hJ
  obtain ⟨V, hV, he, hu⟩ := exists_representatives hIJ hJ
  have hv : seller '' D V = R J := by
    rw [hComp.eq_of_injOn_menu hV, hRoster, he]
  have hkeep : D V ⊆ V ∩ seller ⁻¹' I := by
    intro x hx
    exact ⟨D.choose_subset V hx, hRI (hv ▸ Set.mem_image_of_mem seller hx)⟩
  rw [← hu, ← hRoster, ← hComp.eq_of_injOn_menu (hV.mono Set.inter_subset_left),
    hD hkeep Set.inter_subset_left, hv]

/-- Under the staffing identity, hospital IRC implies staffing IRC on subsets of
`Set.range seller`. Doctors without contracts never enter this comparison. -/
theorem roster_consistent_on_range
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hCIRC : C.Consistent) :
    StaffingIRCOnRange seller R :=
  staffingIRCOnRange_of_completion hRoster (ChoiceFunction.isCompletionOf_refl seller C) hCIRC

/-- Contraction of staffing on sets of represented doctors makes the rule
taking every term of every selected doctor substitutable. -/
theorem allRosterTerms_substitutable_of_contraction
    (hR : ∀ ⦃I J : Set S⦄, I ⊆ J → J ⊆ Set.range seller → R J ∩ I ⊆ R I) :
    (allRosterTerms seller R).Substitutable := by
  apply ChoiceFunction.substitutable_iff_chernoff.mpr
  intro U V hUV x hx
  exact ⟨hx.2, hR (Set.image_mono hUV) (Set.image_subset_range seller V)
    ⟨hx.1.2, Set.mem_image_of_mem seller hx.2⟩⟩

/-- A substitutable completion exists exactly when staffing is substitutable on subsets
of `Set.range seller`. For necessity, use menus with one offer per doctor. For sufficiency,
take every offered term of each selected doctor. This needs no IRC. -/
theorem substitutablyCompletable_iff_roster_contraction
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) :
    C.SubstitutablyCompletable seller ↔
      ∀ ⦃I J : Set S⦄, I ⊆ J → J ⊆ Set.range seller → R J ∩ I ⊆ R I := by
  constructor
  · rintro ⟨D, hComp, hD⟩ I J hIJ hJ i ⟨hi, hiI⟩
    obtain ⟨V, hV, he, hu⟩ := exists_representatives hIJ hJ
    let U := V ∩ seller ⁻¹' I
    have hv : seller '' D V = R J := by
      rw [hComp.eq_of_injOn_menu hV, hRoster, he]
    obtain ⟨x, hx, rfl⟩ : i ∈ seller '' D V := hv.symm ▸ hi
    have hUV : U ⊆ V := Set.inter_subset_left
    have hxU := hD.mem_of_subset hUV hx ⟨D.choose_subset V hx, hiI⟩
    rw [← hu, ← hRoster, ← hComp.eq_of_injOn_menu (hV.mono hUV)]
    exact Set.mem_image_of_mem seller hxU
  · intro hR
    exact ⟨allRosterTerms seller R, allRosterTerms_isCompletionOf seller hRoster,
      allRosterTerms_substitutable_of_contraction hR⟩

-- Keep the tested term and one offer per other represented doctor.
-- On this feasible submenu the hospital chooses the tested term.
private theorem mem_of_mem_substituteEnvelope {Y : Set X} {x : X} {W : Set S}
    (hx : x ∈ ChoiceFunction.substituteEnvelope seller C Y)
    (hW : ∀ T, seller '' T = seller '' Y → seller '' C T = W) : seller x ∈ W := by
  obtain ⟨T, hxT, hTY, hE, hInj⟩ :=
    (Set.injOn_singleton seller x).exists_subset_injOn_subset_range_eq
      (Set.singleton_subset_iff.mpr hx.1)
  rw [← hW T hE]
  exact Set.mem_image_of_mem seller (hx.2 T hTY hInj (hxT (Set.mem_singleton x)))

/-- The substitute envelope can contain only terms of doctors hired by staffing. -/
theorem substituteEnvelope_le_allRosterTerms
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) :
    ChoiceFunction.substituteEnvelope seller C ≤ allRosterTerms seller R := by
  intro Y x hx
  exact ⟨hx.1, mem_of_mem_substituteEnvelope hx (fun T hT ↦ by rw [hRoster, hT])⟩

/-- Whenever a substitutable completion exists, the rule taking all offered
terms of selected doctors is exactly the library's substitute envelope. This
identity needs no hospital IRC. -/
theorem substituteEnvelope_eq_allRosterTerms
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hComp : C.SubstitutablyCompletable seller) :
    ChoiceFunction.substituteEnvelope seller C = allRosterTerms seller R :=
  le_antisymm (substituteEnvelope_le_allRosterTerms hRoster)
    ((allRosterTerms_isCompletionOf seller hRoster).le_substituteEnvelope
      (allRosterTerms_substitutable_of_contraction
        ((substitutablyCompletable_iff_roster_contraction hRoster).mp hComp)))

/-- Among all substitutable completions, the greatest takes every term of
each hired doctor. This comparison imposes no preservation requirement. -/
theorem isGreatest_allRosterTerms
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hComp : C.SubstitutablyCompletable seller) :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable} (allRosterTerms seller R) := by
  refine ⟨⟨allRosterTerms_isCompletionOf seller hRoster, ?_⟩, ?_⟩
  · rw [← substituteEnvelope_eq_allRosterTerms hRoster hComp]
    exact ChoiceFunction.substituteEnvelope_substitutable _ _
  · rintro D ⟨hD, hSub⟩
    exact (hD.le_substituteEnvelope hSub).trans (substituteEnvelope_le_allRosterTerms hRoster)

/-- Feasibility on the smallest full menus with a repeated doctor. Each
such menu offers two distinct terms to one final-roster doctor, a single
term to every other final-roster doctor, and nothing to anyone else. -/
def FeasibleOnPairMenus (seller : X → S) (R : ChoiceFunction S) (C : ChoiceFunction X) : Prop :=
  ∀ ⦃x y : X⦄ ⦃B : Set X⦄, x ≠ y → seller x = seller y → seller x ∈ R (Set.range seller) →
    Set.InjOn seller B → seller '' B = R (Set.range seller) \ {seller x} →
      Set.InjOn seller (C (insert x (insert y B)))

private theorem representsFinalRoster_pair {x : X} (y : X) {B : Set X}
    (he : seller '' B = R (Set.range seller) \ {seller x}) :
    RepresentsFinalRoster seller R (insert x (insert y B)) := by
  intro i hi
  by_cases hiX : i = seller x
  · exact ⟨x, Set.mem_insert _ _, hiX.symm⟩
  have hiB : i ∈ seller '' B := by rw [he]; exact ⟨hi, hiX⟩
  exact Set.image_mono ((Set.subset_insert y B).trans (Set.subset_insert x _)) hiB

/-- Feasibility of choices on all full menus implies the pair-menu test. -/
theorem feasibleOnPairMenus_of_full
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y)) :
    FeasibleOnPairMenus seller R C :=
  fun ⦃_ y⦄ ⦃_⦄ _ _ _ _ he ↦ hFeas _ (representsFinalRoster_pair y he)

/-- Under full-roster contraction, feasibility on pair menus rules out a
double hire on any full menu. Keep the two terms and one offer per other
roster doctor. The hospital may leave roster positions vacant, provided
it hires no outsiders on full menus. -/
theorem FullRosterContraction.feasible (h : FullRosterContraction seller R C)
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y ⊆ R (Set.range seller))
    (hPair : FeasibleOnPairMenus seller R C)
    (Y : Set X) (hY : RepresentsFinalRoster seller R Y) : Set.InjOn seller (C Y) := by
  intro x hx y hy hxy
  by_contra hne
  have hxW := hW Y hY (Set.mem_image_of_mem seller hx)
  have hs : Set.SurjOn seller Y (R (Set.range seller) \ {seller x}) :=
    Set.sdiff_subset.trans hY
  obtain ⟨B, hBY, hB, he⟩ := hs.exists_subset_injOn_image_eq
  have hTY : insert x (insert y B) ⊆ Y := Set.insert_subset (C.choose_subset Y hx)
    (Set.insert_subset (C.choose_subset Y hy) hBY)
  have hSub := h hTY (representsFinalRoster_pair y he)
  exact hne (hPair hne hxy hxW hB he (hSub ⟨hx, Set.mem_insert _ _⟩)
    (hSub ⟨hy, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩) hxy)

/-- With exact hiring on full menus, contraction and the pair-menu test imply
full-menu IRC. Retaining the larger menu's choices leaves no room for a new
term of any hired doctor. -/
theorem fullMenuIRC_of_fullRosterContraction
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    (hPair : FeasibleOnPairMenus seller R C)
    (hFull : FullRosterContraction seller R C) : FullMenuIRC seller R C := by
  intro U V hU hKeep hUV
  have hSub : C V ⊆ C U := fun _ hx ↦ hFull hUV hU ⟨hx, hKeep hx⟩
  have hf := hFull.feasible (fun Y hY ↦ (hW Y hY).le) hPair U hU
  exact (hf.image_eq_image_iff Set.Subset.rfl hSub).mp
    ((hW U hU).trans (hW V (hU.mono hUV)).symm)

/-- If a doctor is hired on two full menus offering that doctor the same terms, any
terms chosen for that doctor must coincide. Taking the two menus equal also rules out
choosing multiple terms of one doctor on a full menu. -/
def OwnTermsDetermineChoice (seller : X → S) (R : ChoiceFunction S)
    (C : ChoiceFunction X) : Prop :=
  ∀ ⦃U V : Set X⦄, RepresentsFinalRoster seller R U → RepresentsFinalRoster seller R V →
    ∀ ⦃x y : X⦄, x ∈ C U → y ∈ C V → seller x = seller y →
      {z ∈ U | seller z = seller x} = {z ∈ V | seller z = seller x} → x = y

/-- Taking the same menu twice rules out two chosen terms for the same doctor. -/
theorem OwnTermsDetermineChoice.feasible (h : OwnTermsDetermineChoice seller R C)
    (Y : Set X) (hY : RepresentsFinalRoster seller R Y) : Set.InjOn seller (C Y) := by
  intro x hx y hy he
  exact h hY hY hx hy he rfl

/-- Suppose every full menu hires exactly the final roster. Contraction and
feasibility on pair menus together are equivalent to full-menu IRC and
independence of other doctors' offers. For the forward direction, compare two
menus with their union. In reverse, restore the larger menu's chosen terms and
apply IRC. No condition on partial menus is required. -/
theorem contraction_and_pairMenus_iff_fullMenuIRC_and_ownTerms
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller)) :
    FullRosterContraction seller R C ∧ FeasibleOnPairMenus seller R C ↔
      FullMenuIRC seller R C ∧ OwnTermsDetermineChoice seller R C := by
  constructor
  · rintro ⟨h, hPair⟩
    refine ⟨fullMenuIRC_of_fullRosterContraction hW hPair h, ?_⟩
    have hFeas := h.feasible (fun Y hY ↦ (hW Y hY).le) hPair
    intro U V hU hV x y hx hy hxy hOwn
    have hUnion := hU.mono (Set.subset_union_left (s := U) (t := V))
    have hxW : seller x ∈ R (Set.range seller) :=
      hW _ hU ▸ Set.mem_image_of_mem seller hx
    have hxUnion : seller x ∈ seller '' C (U ∪ V) := (hW _ hUnion).symm ▸ hxW
    obtain ⟨z, hz, hzx⟩ := hxUnion
    have hzMem : z ∈ U ∨ z ∈ V := C.choose_subset _ hz
    have hzBoth : z ∈ U ↔ z ∈ V := by
      have he := Set.ext_iff.mp hOwn z
      exact ⟨fun hu ↦ (he.mp ⟨hu, hzx⟩).1, fun hv ↦ (he.mpr ⟨hv, hzx⟩).1⟩
    have hzU := h Set.subset_union_left hU ⟨hz, hzMem.elim id hzBoth.mpr⟩
    have hzV := h Set.subset_union_right hV ⟨hz, hzMem.elim hzBoth.mp id⟩
    exact (hFeas U hU hzU hx hzx).symm.trans (hFeas V hV hzV hy (hzx.trans hxy))
  · rintro ⟨hCIRC, h⟩
    refine ⟨?_, feasibleOnPairMenus_of_full h.feasible⟩
    intro U V hUV hU x hx
    have hV := hU.mono hUV
    have hi : seller x ∈ seller '' C U := by
      rw [hW _ hU, ← hW _ hV]
      exact Set.mem_image_of_mem seller hx.1
    obtain ⟨y, hy, hyx⟩ := hi
    -- Adding the choice from V keeps the same offers for the doctor of x.
    have hT := hU.mono (Set.subset_union_left (t := C V))
    have he : C (U ∪ C V) = C V :=
      hCIRC hT Set.subset_union_right (Set.union_subset hUV (C.choose_subset V))
    have hxT : x ∈ C (U ∪ C V) := he.symm ▸ hx.1
    have hOwn : {z ∈ U ∪ C V | seller z = seller x} = {z ∈ U | seller z = seller x} := by
      ext z
      exact ⟨fun hz ↦ ⟨hz.1.elim id (fun hzV ↦ (h.feasible V hV hzV hx.1 hz.2).symm ▸ hx.2),
        hz.2⟩, fun hz ↦ ⟨Or.inl hz.1, hz.2⟩⟩
    exact (h hT hU hxT hy hyx.symm hOwn).symm ▸ hy

/-- Under the staffing identity and full-menu IRC, pair-menu feasibility
suffices to identify contraction with independence of other doctors' offers.
The staffing rule need not be substitutable. -/
theorem fullRosterContraction_iff_ownTermsDetermineChoice_of_fullMenuIRC
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hPair : FeasibleOnPairMenus seller R C)
    (hCIRC : FullMenuIRC seller R C) :
    FullRosterContraction seller R C ↔ OwnTermsDetermineChoice seller R C := by
  have h := contraction_and_pairMenus_iff_fullMenuIRC_and_ownTerms
    (fun _ hY ↦ hCIRC.image_of_full hRoster hY)
  exact ⟨fun hc ↦ (h.mp ⟨hc, hPair⟩).2, fun ho ↦ (h.mpr ⟨hCIRC, ho⟩).1⟩

/-- Global hospital IRC implies the full-menu IRC used in the own-terms test. -/
theorem fullRosterContraction_iff_ownTermsDetermineChoice
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hPair : FeasibleOnPairMenus seller R C)
    (hCIRC : C.Consistent) :
    FullRosterContraction seller R C ↔ OwnTermsDetermineChoice seller R C :=
  fullRosterContraction_iff_ownTermsDetermineChoice_of_fullMenuIRC hRoster hPair
    (fullMenuIRC_of_consistent hCIRC)

/-- The canonical rule keeps the original choice on full menus and takes every offered
term of each doctor selected by staffing on all other menus. The staffing identity
makes this rule a completion. See `uniformRosterCompletion_substitutable_iff` for
the additional conditions for substitutability. -/
noncomputable def uniformRosterCompletion (seller : X → S) (R : ChoiceFunction S)
    (C : ChoiceFunction X) : ChoiceFunction X := by
  classical
  refine ⟨fun Y ↦ if RepresentsFinalRoster seller R Y then C Y
    else allRosterTerms seller R Y, ?_⟩
  intro Y
  split
  · exact C.choose_subset _
  · exact fun _ hx ↦ hx.1

/-- On a full menu the canonical rule agrees with the hospital, term for term. -/
theorem uniformRosterCompletion_eq_of_full {Y : Set X}
    (hY : RepresentsFinalRoster seller R Y) : uniformRosterCompletion seller R C Y = C Y := by
  classical
  exact ite_eq_left hY

/-- On a menu missing a final-roster doctor, keep every offer of each selected doctor. -/
theorem uniformRosterCompletion_eq_of_partial {Y : Set X}
    (hY : ¬RepresentsFinalRoster seller R Y) :
    uniformRosterCompletion seller R C Y = {x ∈ Y | seller x ∈ R (seller '' Y)} := by
  classical
  exact ite_eq_right hY

/-- On every menu the canonical completion hires exactly the doctors selected by `R`.
It may take several terms of a selected doctor on a partial menu. -/
theorem image_uniformRosterCompletion
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (Y : Set X) :
    seller '' uniformRosterCompletion seller R C Y = R (seller '' Y) := by
  classical
  by_cases hY : RepresentsFinalRoster seller R Y
  · rw [uniformRosterCompletion_eq_of_full hY, hRoster]
  · rw [uniformRosterCompletion_eq_of_partial hY]
    ext i
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hi
      obtain ⟨x, hx, rfl⟩ := R.choose_subset _ hi
      exact ⟨x, ⟨hx, hi⟩, rfl⟩

/-- Under the staffing identity the canonical rule is a completion. It keeps all
originally chosen terms and adds terms only for doctors already hired. -/
theorem uniformRosterCompletion_isCompletionOf
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) :
    C.IsCompletionOf seller (uniformRosterCompletion seller R C) := by
  apply ChoiceFunction.isCompletionOf_of_le_of_image_subset
  · intro Y
    classical
    by_cases hY : RepresentsFinalRoster seller R Y
    · rw [uniformRosterCompletion_eq_of_full hY]
    · rw [uniformRosterCompletion_eq_of_partial hY]
      intro x hx
      refine ⟨C.choose_subset _ hx, ?_⟩
      rw [← hRoster]
      exact ⟨x, hx, rfl⟩
  · intro Y
    rw [image_uniformRosterCompletion hRoster, hRoster]

/-- If a substitutable rule agrees with `C` on full menus, `C` satisfies full-roster
contraction. The agreeing rule need not be a completion. -/
theorem fullRosterContraction_of_agreeing_substitutable {D : ChoiceFunction X}
    (hD : D.Substitutable)
    (hAgree : ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y) :
    FullRosterContraction seller R C := by
  intro U V hUV hU
  rw [← hAgree U hU, ← hAgree V (hU.mono hUV)]
  exact (ChoiceFunction.substitutable_iff_chernoff.mp hD) hUV

/-- The canonical completion is substitutable exactly when some substitutable
completion exists and the original hospital choice satisfies full-roster contraction. -/
theorem uniformRosterCompletion_substitutable_iff
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) :
    (uniformRosterCompletion seller R C).Substitutable ↔
      C.SubstitutablyCompletable seller ∧ FullRosterContraction seller R C := by
  refine ⟨fun h ↦ ⟨⟨_, uniformRosterCompletion_isCompletionOf hRoster, h⟩,
    fullRosterContraction_of_agreeing_substitutable h
      (fun _ hY ↦ uniformRosterCompletion_eq_of_full hY)⟩, ?_⟩
  rintro ⟨hComp, hFull⟩
  have hR := (substitutablyCompletable_iff_roster_contraction hRoster).mp hComp
  apply ChoiceFunction.substitutable_iff_chernoff.mpr
  intro U V hUV x hx
  classical
  by_cases hU : RepresentsFinalRoster seller R U
  · have hV := hU.mono hUV
    rw [uniformRosterCompletion_eq_of_full hU]
    apply hFull hUV hU
    rwa [uniformRosterCompletion_eq_of_full hV] at hx
  · rw [uniformRosterCompletion_eq_of_partial hU]
    refine ⟨hx.2, hR (Set.image_mono hUV) (Set.image_subset_range seller V)
      ⟨?_, Set.mem_image_of_mem seller hx.2⟩⟩
    rw [← image_uniformRosterCompletion hRoster V]
    exact Set.mem_image_of_mem seller hx.1

/-- Substitutable staffing and full-roster contraction make the canonical rule
substitutable. Staffing controls contractions to partial menus, and the original
hospital choice controls contractions to full menus. -/
theorem uniformRosterCompletion_substitutable
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hRSub : R.Substitutable)
    (hFull : FullRosterContraction seller R C) :
    (uniformRosterCompletion seller R C).Substitutable :=
  (uniformRosterCompletion_substitutable_iff hRoster).mpr
    ⟨(substitutablyCompletable_iff_roster_contraction hRoster).mpr
      (fun ⦃_ _⦄ hIJ _ ↦ (ChoiceFunction.substitutable_iff_chernoff.mp hRSub) hIJ), hFull⟩

/-- With substitutable staffing, full-roster contraction is equivalent to the
existence of a substitutable completion agreeing on every full menu. This equivalence
requires no rankings, finiteness, feasibility or IRC. -/
theorem fullRosterContraction_iff_exists_agreeing_completion
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hRSub : R.Substitutable) :
    FullRosterContraction seller R C ↔
      ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧
        ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y := by
  constructor
  · intro h
    exact ⟨_, uniformRosterCompletion_isCompletionOf hRoster,
      uniformRosterCompletion_substitutable hRoster hRSub h,
      fun _ hY ↦ uniformRosterCompletion_eq_of_full hY⟩
  · rintro ⟨D, -, hD, hAgree⟩
    exact fullRosterContraction_of_agreeing_substitutable hD hAgree

/-- Exact IRC criterion for the canonical completion. Full menus test the
hospital directly. To test staffing on all represented doctor sets, use one
representative term per doctor. Conversely, deleting rejected terms preserves
the hired doctors and hence the branch used by the construction. -/
theorem uniformRosterCompletion_consistent_iff
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) :
    (uniformRosterCompletion seller R C).Consistent ↔
      StaffingIRCOnRange seller R ∧ FullMenuIRC seller R C := by
  refine ⟨fun h ↦ ⟨staffingIRCOnRange_of_completion hRoster
    (uniformRosterCompletion_isCompletionOf hRoster) h, ?_⟩, ?_⟩
  · intro U V hU hKeep hUV
    have hV := hU.mono hUV
    rw [← uniformRosterCompletion_eq_of_full hU, ← uniformRosterCompletion_eq_of_full hV]
    refine h ?_ hUV
    rwa [uniformRosterCompletion_eq_of_full hV]
  rintro ⟨hR, hC⟩
  intro V U hDU hUV
  classical
  have hImg := Set.image_mono (f := seller) hDU
  rw [image_uniformRosterCompletion hRoster] at hImg
  by_cases hV : RepresentsFinalRoster seller R V
  · have he := hR hV (Set.image_subset_range seller V) Set.Subset.rfl
    have hU : RepresentsFinalRoster seller R U := by
      rw [he] at hImg
      exact hImg
    rw [uniformRosterCompletion_eq_of_full hU, uniformRosterCompletion_eq_of_full hV]
    rw [uniformRosterCompletion_eq_of_full hV] at hDU
    exact hC hU hDU hUV
  · have hU : ¬RepresentsFinalRoster seller R U := fun h ↦ hV (h.mono hUV)
    have he := hR hImg (Set.image_mono hUV) (Set.image_subset_range seller V)
    rw [uniformRosterCompletion_eq_of_partial hU, uniformRosterCompletion_eq_of_partial hV]
    rw [uniformRosterCompletion_eq_of_partial hV] at hDU
    apply Set.Subset.antisymm
    · intro x hx
      exact ⟨hUV hx.1, he ▸ hx.2⟩
    · intro x hx
      exact ⟨hDU hx, he.symm ▸ hx.2⟩

/-- Under the staffing identity, hospital IRC implies IRC of the canonical completion.
On partial menus, use staffing IRC restricted to doctors with contracts. -/
theorem uniformRosterCompletion_consistent
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hCIRC : C.Consistent) :
    (uniformRosterCompletion seller R C).Consistent :=
  (uniformRosterCompletion_consistent_iff hRoster).mpr
    ⟨roster_consistent_on_range hRoster hCIRC, fullMenuIRC_of_consistent hCIRC⟩

/-- Under staffing IRC on sets of represented doctors, contraction and the
pair-menu test give IRC of the canonical completion. -/
theorem uniformRosterCompletion_consistent_of_fullRosterContraction
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hPair : FeasibleOnPairMenus seller R C)
    (hRIRC : StaffingIRCOnRange seller R) (hFull : FullRosterContraction seller R C) :
    (uniformRosterCompletion seller R C).Consistent :=
  (uniformRosterCompletion_consistent_iff hRoster).mpr
    ⟨hRIRC, fullMenuIRC_of_fullRosterContraction
      (fun _ hY ↦ hRIRC.image_of_full hRoster hY) hPair hFull⟩

/-! ## Agreement and stability -/

variable {D : ChoiceFunction X}

/-- At every profile of doctor rankings, every assignment stable under `C` is stable
under the same rule `D`. This definition alone imposes neither completion nor
substitutability on `D`. -/
def PreservesRosterStability (seller : X → S) (C D : ChoiceFunction X) : Prop :=
  ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
    ∀ A : Set X, (rosterMarket seller C).Stable A → (rosterMarket seller D).Stable A

/-- If a fixed substitutable completion preserves stability, the two rules have the
same stable assignments at every profile. Neither hospital rule needs IRC. -/
theorem PreservesRosterStability.stable_iff
    (h : PreservesRosterStability seller C D)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    [p : ∀ i, LinearOrder {x : X // seller x = i}] {A : Set X} :
    (rosterMarket seller C).Stable A ↔ (rosterMarket seller D).Stable A :=
  ⟨h p A, rosterMarket_stable_of_substitutable_completion hComp hD⟩

/-- It suffices that on feasible full menus the hospital hires every member of the
final roster. Missing doctors could block together with one term apiece, so every
stable assignment represents the final roster. -/
theorem representsFinalRoster_of_stable [∀ i, LinearOrder {x : X // seller x = i}]
    (hCover : ∀ Y, Set.InjOn seller Y → RepresentsFinalRoster seller R Y →
      R (Set.range seller) ⊆ seller '' C Y)
    {A : Set X} (hA : (rosterMarket seller C).Stable A) :
    RepresentsFinalRoster seller R A :=
  rosterMarket_subset_image_of_stable seller (R.choose_subset _) hCover hA

private theorem stable_of_agree_on_full [∀ i, LinearOrder {x : X // seller x = i}]
    (hCover : ∀ Y, Set.InjOn seller Y → RepresentsFinalRoster seller R Y →
      R (Set.range seller) ⊆ seller '' C Y)
    (hAgree : ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y)
    {A : Set X} (hA : (rosterMarket seller C).Stable A) :
    (rosterMarket seller D).Stable A := by
  have hFull := representsFinalRoster_of_stable hCover hA
  refine ⟨⟨?_, hA.1.2⟩, ?_⟩
  · intro b
    change D A = _
    rw [hAgree A hFull]
    exact hA.1.1 b
  · rintro Z ⟨hne, hdisj, hB, hS⟩
    apply hA.2 Z
    refine ⟨hne, hdisj, ?_, hS⟩
    intro b
    change _ ⊆ C (A ∪ Z)
    rw [← hAgree _ (hFull.mono Set.subset_union_left)]
    exact hB b

/-- Suppose every feasible full menu hires at least the final roster under `C`.
If `D` agrees with `C` on all full menus, the two rules have the same stable set.
No completion relation, substitutability, IRC or feasibility of choices is required. -/
theorem rosterMarket_stable_iff_of_agree_on_full
    [∀ i, LinearOrder {x : X // seller x = i}]
    (hCover : ∀ Y, Set.InjOn seller Y → RepresentsFinalRoster seller R Y →
      R (Set.range seller) ⊆ seller '' C Y)
    (hAgree : ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y) {A : Set X} :
    (rosterMarket seller C).Stable A ↔ (rosterMarket seller D).Stable A := by
  have hCover' (Y : Set X) (hf : Set.InjOn seller Y) (hY : RepresentsFinalRoster seller R Y) :
      R (Set.range seller) ⊆ seller '' D Y := by
    rw [hAgree Y hY]
    exact hCover Y hf hY
  exact ⟨stable_of_agree_on_full hCover hAgree,
    stable_of_agree_on_full hCover' (fun Y hY ↦ (hAgree Y hY).symm)⟩

/-- Under the staffing identity and staffing IRC, agreement on full menus preserves
every original stable assignment at every doctor profile. -/
theorem preservesRosterStability_of_agree_on_full
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent)
    (hAgree : ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y) :
    PreservesRosterStability seller C D := by
  intro p
  let _ := p
  exact fun _ ↦ stable_of_agree_on_full (R := R)
    (fun Y _ hY ↦ ((hRoster Y).trans (hY.roster_eq hRIRC)).ge) hAgree

/-- Under the staffing identity and staffing IRC, the canonical rule gives exactly
the original stable set at every profile, even when it fails substitutability. -/
theorem rosterMarket_stable_uniformRosterCompletion_iff
    [∀ i, LinearOrder {x : X // seller x = i}]
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent) {Y : Set X} :
    (rosterMarket seller (uniformRosterCompletion seller R C)).Stable Y ↔
      (rosterMarket seller C).Stable Y :=
  (rosterMarket_stable_iff_of_agree_on_full (R := R)
    (fun Z _ hZ ↦ ((hRoster Z).trans (hZ.roster_eq hRIRC)).ge)
    (fun _ hZ ↦ uniformRosterCompletion_eq_of_full hZ)).symm

/-- Suppose a substitutable completion exists and staffing satisfies IRC on
sets of represented doctors. Under full-roster contraction, feasibility on pair
menus suffices for one substitutable IRC completion to reproduce the original
stable set at every profile. The hospital need not satisfy IRC. -/
theorem exists_uniform_completion_of_fullRosterContraction
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hPair : FeasibleOnPairMenus seller R C)
    (hComp : C.SubstitutablyCompletable seller) (hRIRC : StaffingIRCOnRange seller R)
    (hFull : FullRosterContraction seller R C) :
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
        ∀ Y : Set X, (rosterMarket seller C).Stable Y ↔ (rosterMarket seller D).Stable Y := by
  refine ⟨_, uniformRosterCompletion_isCompletionOf hRoster,
    (uniformRosterCompletion_substitutable_iff hRoster).mpr ⟨hComp, hFull⟩,
    uniformRosterCompletion_consistent_of_fullRosterContraction hRoster hPair hRIRC hFull, ?_⟩
  intro p
  let _ := p
  exact fun _ ↦ rosterMarket_stable_iff_of_agree_on_full (R := R)
    (fun _ _ hY ↦ (hRIRC.image_of_full hRoster hY).ge)
    (fun _ hY ↦ uniformRosterCompletion_eq_of_full hY)

/-! ## Necessity from stable outcomes alone

Fix full menus `U ⊆ V` and a term `x ∈ C V ∩ U`. Rank `x` first, then the rest of `U`, then
the rest of `V`, then everything else. Restrict this order to each doctor's terms. Both
`C U` and `C V` are stable. A substitutable completion preserving them must choose a feasible
set on their union, since a better term chosen there would block the assignment giving its
doctor the worse term. It must therefore agree with the original choice on that union.
-/

/-- Break ties within each of the four groups by an arbitrary linear order. -/
private theorem exists_nested_menu_order {U V : Set X} (hUV : U ⊆ V)
    {x : X} (hx : x ∈ U) :
    ∃ o : LinearOrder X, letI := o
      (∀ a ∈ U, ∀ b, a ≤ b → b ∈ U) ∧ (∀ a ∈ V, ∀ b, a ≤ b → b ∈ V) ∧
      ∀ y, y ≤ x := by
  classical
  obtain ⟨base, -⟩ := exists_wellFoundedLT X
  let _ := base
  let tier (a : X) : ℕ := if a = x then 3 else if a ∈ U then 2 else if a ∈ V then 1 else 0
  have groups (a : X) :
      (2 ≤ tier a ↔ a ∈ U) ∧ (1 ≤ tier a ↔ a ∈ V) ∧ (3 ≤ tier a ↔ a = x) := by
    by_cases ha : a = x
    · subst a
      simp [tier, hx, hUV hx]
    by_cases hu : a ∈ U
    · simp [tier, ha, hu, hUV hu]
    by_cases hv : a ∈ V <;> simp [tier, ha, hu, hv]
  let key (a : X) : ℕ ×ₗ X := toLex (tier a, a)
  have inj : Function.Injective key :=
    fun _ _ h ↦ congrArg (fun p : ℕ ×ₗ X ↦ (ofLex p).2) h
  have hkey : ∀ a b, key a ≤ key b → tier a ≤ tier b :=
    fun a b ↦ Prod.Lex.monotone_fst (key a) (key b)
  let o : LinearOrder X := LinearOrder.lift' key inj
  have mono : Monotone tier := fun a b ↦ hkey a b
  refine ⟨o, ?_, ?_, ?_⟩
  · intro a ha b h
    exact (groups b).1.mp (((groups a).1.mpr ha).trans (mono h))
  · intro a ha b h
    exact (groups b).2.1.mp (((groups a).2.1.mpr ha).trans (mono h))
  · intro y
    rcases le_total y x with hy | hy
    · exact hy
    exact ((groups y).2.2.mp (((groups x).2.2.mpr rfl).trans (mono hy))).le

/-- If the hospital satisfies IRC and chooses at most one term per doctor from the
grand menu, that choice is stable at every profile. Doctors need not have favorite terms
and no staffing identity is required. -/
theorem rosterMarket_stable_choice_univ [∀ i, LinearOrder {x : X // seller x = i}]
    (hFeas : Set.InjOn seller (C Set.univ)) (hCIRC : C.Consistent) :
    (rosterMarket seller C).Stable (C Set.univ) :=
  rosterMarket_stable_of_fixed_interval seller hFeas (C.choose_subset Set.univ)
    (fun _ hkeep hsub ↦ hCIRC hkeep hsub)
    (fun _ _ ↦ Set.subset_univ _)

-- Each doctor involved in a block is already employed. Their proposed term is
-- at least as good as their incumbent and so belongs to the upper menu.
private theorem stable_choice_of_upper_menu [LinearOrder X]
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    {Y : Set X} (hY : RepresentsFinalRoster seller R Y) (hFeas : Set.InjOn seller (C Y))
    (hFix : ∀ Z, C Y ⊆ Z → Z ⊆ Y → C Z = C Y)
    (hUpper : ∀ a ∈ Y, ∀ b, a ≤ b → b ∈ Y) :
    (rosterMarket seller C).Stable (C Y) := by
  apply rosterMarket_stable_of_fixed_interval seller hFeas (C.choose_subset Y) hFix
  intro Z hZ z hz
  have hFull : RepresentsFinalRoster seller R (C Y) := (hW Y hY).ge
  have hzC : z ∈ C (C Y ∪ Z) := hZ.2.2.1 () ⟨hz, rfl⟩
  have hi : seller z ∈ seller '' C Y := by
    rw [hW Y hY, ← hW (C Y ∪ Z) (hFull.mono Set.subset_union_left)]
    exact Set.mem_image_of_mem seller hzC
  obtain ⟨y, hy, hyz⟩ := hi
  have hzS := hZ.2.2.2 (seller z) (show z ∈ (rosterMarket seller C).sellerSide
    (seller z) Z from ⟨hz, rfl⟩)
  obtain ⟨_, _, hmax⟩ := (mem_rosterMarket_choiceS_iff seller C).mp hzS
  exact hUpper y (C.choose_subset Y hy) z (hmax y (Or.inl hy) hyz)

-- Combine the singleton test with the rankings induced by a common order of terms.
private theorem chosen_mem_of_ge [LinearOrder X]
    (hD : D.Substitutable) {P Y : Set X} (hP : (rosterMarket seller D).Stable P)
    (hPY : P ⊆ Y) {z : X} (hz : z ∈ D Y)
    (hBest : ∀ t ∈ P, seller t = seller z → t ≤ z) : z ∈ P := by
  apply (rosterMarket seller D).mem_of_stable_of_mem_choiceB hP () hD hPY hz
  refine (mem_rosterMarket_choiceS_iff seller D).mpr ⟨Set.mem_insert _ _, rfl, ?_⟩
  intro t ht htz
  change t ≤ z
  rcases Set.mem_insert_iff.mp ht with rfl | ht
  · exact le_rfl
  · exact hBest t ht htz

/-- A term chosen alongside a stable assignment cannot improve on the doctor's incumbent
term. Otherwise it survives contraction to a singleton deviation and blocks. -/
private theorem chosen_le_incumbent [LinearOrder X] {D : ChoiceFunction X}
    (hD : D.Substitutable) {P Y : Set X} (hP : (rosterMarket seller D).Stable P)
    (hPY : P ⊆ Y) {z w : X} (hz : z ∈ D Y) (hw : w ∈ P) (hs : seller z = seller w) :
    z ≤ w := by
  by_contra h
  have hInj : Set.InjOn seller P :=
    hP.manyToOneFeasible _ (rosterMarket_sellersUnitDemand seller D)
  have hzP := chosen_mem_of_ge hD hP hPY hz (by
    intro t ht htz
    rw [hInj ht hw (htz.trans hs)]
    exact le_of_not_ge h)
  exact h (hInj hzP hw hs).le

/-- For each doctor profile there is a substitutable completion preserving all
original stable assignments at that profile. It may vary with the profile but must
work for all its stable assignments at once. IRC is not required of the completion.
The reverse inclusion follows from `rosterMarket_stable_of_substitutable_completion`. -/
def HasProfilewiseRosterPreservation (seller : X → S) (C : ChoiceFunction X) : Prop :=
  ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      ∀ Y : Set X, (rosterMarket seller C).Stable Y → (rosterMarket seller D).Stable Y

/-- With exact hiring and feasible choices on full menus, full-menu IRC makes
profilewise preservation imply full-roster contraction. One profile makes the
choices from two nested full menus stable at the same time. Staffing on partial
menus may depend on the contract terms. -/
theorem fullRosterContraction_of_profilewise_preservation
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hCIRC : FullMenuIRC seller R C)
    (hPres : HasProfilewiseRosterPreservation seller C) :
    FullRosterContraction seller R C := by
  intro U V hUV hU x hx
  obtain ⟨o, hUp, hVp, hTop⟩ := exists_nested_menu_order hUV hx.2
  let _ := o
  obtain ⟨D, hComp, hD, hKeep⟩ := hPres (fun i ↦
    inferInstanceAs (LinearOrder {z : X // seller z = i}))
  have hV := hU.mono hUV
  have hFix {T : Set X} (hT : RepresentsFinalRoster seller R T) (Z : Set X)
      (hkeep : C T ⊆ Z) (hsub : Z ⊆ T) : C Z = C T :=
    hCIRC ((show RepresentsFinalRoster seller R (C T) from (hW _ hT).ge).mono hkeep) hkeep hsub
  have hA := hKeep _ (stable_choice_of_upper_menu hW hV (hFeas _ hV) (hFix hV) hVp)
  have hB := hKeep _ (stable_choice_of_upper_menu hW hU (hFeas _ hU) (hFix hU) hUp)
  -- Each term chosen from the union is weakly below both incumbents of its doctor.
  -- Hence two chosen terms for the same doctor would be weakly below one another.
  let Y := C V ∪ C U
  have bound {z w : X} (hz : z ∈ D Y) (hw : w ∈ Y) (hs : seller z = seller w) : z ≤ w := by
    rcases hw with hw | hw
    · exact chosen_le_incumbent hD hA Set.subset_union_left hz hw hs
    · exact chosen_le_incumbent hD hB Set.subset_union_right hz hw hs
  have hInj : Set.InjOn seller (D Y) := by
    intro z hz w hw hs
    exact le_antisymm (bound hz (D.choose_subset _ hw) hs)
      (bound hw (D.choose_subset _ hz) hs.symm)
  -- Feasibility forces agreement on the union. IRC then recovers the choice from V.
  have hEq : D Y = C V :=
    (hComp.eq_of_injOn hInj).trans (hFix hV Y Set.subset_union_left
      (Set.union_subset (C.choose_subset V) ((C.choose_subset U).trans hUV)))
  -- The doctor accepts the top-ranked term x, so it cannot be a new offer against C U.
  have hxD : x ∈ D Y := hEq.symm ▸ hx.1
  exact chosen_mem_of_ge hD hB Set.subset_union_right hxD (fun t _ _ ↦ hTop t)

/-- Under full-menu IRC and feasibility on full menus, profilewise preservation is
equivalent to existence of a substitutable completion together with full-roster
contraction. The staffing identity suffices without separate IRC or substitutability of `R`. -/
theorem profilewise_preservation_iff_completable_and_contraction
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hCIRC : FullMenuIRC seller R C) :
    HasProfilewiseRosterPreservation seller C ↔
      C.SubstitutablyCompletable seller ∧ FullRosterContraction seller R C := by
  constructor
  · intro h
    obtain ⟨o, -⟩ := exists_wellFoundedLT X
    let _ := o
    obtain ⟨D, hComp, hD, -⟩ := h (fun i ↦
      inferInstanceAs (LinearOrder {z : X // seller z = i}))
    exact ⟨⟨D, hComp, hD⟩, fullRosterContraction_of_profilewise_preservation
      (fun _ hY ↦ hCIRC.image_of_full hRoster hY) hFeas hCIRC h⟩
  · intro h p
    let _ := p
    refine ⟨_, uniformRosterCompletion_isCompletionOf hRoster,
      (uniformRosterCompletion_substitutable_iff hRoster).mpr h, ?_⟩
    exact fun _ ↦ stable_of_agree_on_full (R := R)
      (fun _ _ hY ↦ (hCIRC.image_of_full hRoster hY).ge)
      (fun _ hY ↦ uniformRosterCompletion_eq_of_full hY)

/-- Under full-menu IRC and feasibility on full menus, profilewise preservation
is equivalent to substitutability of the canonical rule. The latter condition
involves no doctor rankings. -/
theorem profilewise_preservation_iff_uniformRosterCompletion_substitutable
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hCIRC : FullMenuIRC seller R C) :
    HasProfilewiseRosterPreservation seller C ↔
      (uniformRosterCompletion seller R C).Substitutable :=
  (profilewise_preservation_iff_completable_and_contraction hRoster hFeas hCIRC).trans
    (uniformRosterCompletion_substitutable_iff hRoster).symm

/-- With substitutable staffing, full-menu IRC and feasibility on full menus,
full-roster contraction characterizes profilewise preservation. Substitutable staffing
already guarantees the existence of a substitutable completion. -/
theorem fullRosterContraction_iff_profilewise_preservation
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hCIRC : FullMenuIRC seller R C) :
    FullRosterContraction seller R C ↔ HasProfilewiseRosterPreservation seller C := by
  rw [profilewise_preservation_iff_completable_and_contraction
    hRoster hFeas hCIRC]
  exact ⟨fun h ↦ ⟨⟨_, uniformRosterCompletion_isCompletionOf hRoster,
    uniformRosterCompletion_substitutable hRoster hRSub h⟩, h⟩, And.right⟩

/-- Under full-menu IRC and feasibility on full menus, profilewise preservation
can be implemented by a single substitutable IRC completion exactly when staffing
also satisfies IRC on sets of represented doctors. The conclusion is equality of
the stable sets at every profile. -/
theorem uniform_preservation_with_irc_iff
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hCIRC : FullMenuIRC seller R C) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
        ∀ Y : Set X, (rosterMarket seller C).Stable Y ↔ (rosterMarket seller D).Stable Y) ↔
      HasProfilewiseRosterPreservation seller C ∧ StaffingIRCOnRange seller R := by
  constructor
  · rintro ⟨D, hComp, hSub, hIRC, hAll⟩
    refine ⟨?_, staffingIRCOnRange_of_completion hRoster hComp hIRC⟩
    exact fun p ↦ ⟨D, hComp, hSub, fun Y ↦ (hAll p Y).mp⟩
  · rintro ⟨hPres, hR⟩
    obtain ⟨hComp, hFull⟩ :=
      (profilewise_preservation_iff_completable_and_contraction hRoster hFeas hCIRC).mp hPres
    exact exists_uniform_completion_of_fullRosterContraction hRoster
      (feasibleOnPairMenus_of_full hFeas) hComp hR hFull

/-- Under the staffing identity, hospital IRC and feasibility on full menus,
profilewise preservation is equivalent to the existence of one substitutable IRC
completion giving exactly the original stable set at every profile. -/
theorem profilewise_preservation_iff_uniform_preservation
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hCIRC : C.Consistent) :
    HasProfilewiseRosterPreservation seller C ↔
      ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
        ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
          ∀ Y : Set X, (rosterMarket seller C).Stable Y ↔ (rosterMarket seller D).Stable Y := by
  rw [uniform_preservation_with_irc_iff hRoster hFeas (fullMenuIRC_of_consistent hCIRC)]
  exact ⟨fun h ↦ ⟨h, roster_consistent_on_range hRoster hCIRC⟩, And.left⟩

/-! ## The greatest uniformly preserving completion

Hold `D` fixed while varying the rankings. On a full menu a substitutable
completion can choose only roster doctors. To see this, keep the chosen term
and one offer per other represented doctor. On this feasible menu the completion
must agree with the hospital.

If `D` chooses two terms of one doctor on a full menu, keep both terms and one
offer per other roster doctor. Both terms stay chosen by substitutability.
On this pair menu the original hospital rejects
exactly one offer. Rank it first and put all offers on this menu above the rest.
The hospital's choice is stable because it still rejects that offer if proposed
alone against the assignment. Under `D` it would block. This argument uses no
hospital IRC and is available for every pair menu because `D` is fixed.
-/

/-- Every term chosen by a substitutable completion belongs to a doctor selected
by `R` on that menu. This gives inclusion of the hired sets. The proof retains the
tested term and restricts the menu to one offer per represented doctor. -/
theorem mem_roster_of_mem_substitutable_completion
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    {Y : Set X} {x : X} (hx : x ∈ D Y) : seller x ∈ R (seller '' Y) := by
  exact (substituteEnvelope_le_allRosterTerms hRoster Y
    (hComp.le_substituteEnvelope hD Y hx)).2

-- A fixed rule cannot retain a rejected term if the original choice is unchanged
-- throughout the interval between that choice and the menu.
private theorem subset_of_preserves_of_fixed
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    (hD : D.Substitutable) (h : PreservesRosterStability seller C D)
    {Y : Set X} (hY : RepresentsFinalRoster seller R Y) (hFeas : Set.InjOn seller (C Y))
    (hFix : ∀ Z, C Y ⊆ Z → Z ⊆ Y → C Z = C Y) : D Y ⊆ C Y := by
  intro x hx
  have hxY := D.choose_subset Y hx
  obtain ⟨o, hUp, -, hTop⟩ := exists_nested_menu_order (Set.Subset.refl Y) hxY
  let _ := o
  have hStable := h (fun i ↦ inferInstanceAs (LinearOrder {z : X // seller z = i})) _
    (stable_choice_of_upper_menu hW hY hFeas hFix hUp)
  exact chosen_mem_of_ge hD hStable (C.choose_subset Y) hx (fun y _ _ ↦ hTop y)

-- If at most one offer is rejected, the interval has at most two endpoints.
-- At the smaller endpoint feasibility and the hired set force the choice.
private theorem fixed_of_one_rejection
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    {T : Set X} (hT : RepresentsFinalRoster seller R T) (hf : Set.InjOn seller (C T))
    (hOne : ∃ z, T ⊆ insert z (C T)) (Z : Set X) (hCZ : C T ⊆ Z) (hZT : Z ⊆ T) :
    C Z = C T := by
  obtain ⟨z, hz⟩ := hOne
  by_cases hzZ : z ∈ Z
  · rw [Set.Subset.antisymm hZT (hz.trans (Set.insert_subset hzZ hCZ))]
  have hZ : Z ⊆ C T := by
    intro a ha
    rcases Set.mem_insert_iff.mp (hz (hZT ha)) with rfl | h
    · exact (hzZ ha).elim
    · exact h
  have hFull : RepresentsFinalRoster seller R Z :=
    (show RepresentsFinalRoster seller R (C T) from (hW T hT).ge).mono hCZ
  exact (hf.image_eq_image_iff ((C.choose_subset Z).trans hZ) Set.Subset.rfl).mp
    ((hW Z hFull).trans (hW T hT).symm)

-- Both preservation and the canonical upper bound force inclusion on
-- these small menus. Substitutability then rules out a double hire anywhere full.
private theorem feasible_of_pair_subset
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    (hFeas : FeasibleOnPairMenus seller R C)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    (h : ∀ T, RepresentsFinalRoster seller R T → Set.InjOn seller (C T) →
      (∀ Z, C T ⊆ Z → Z ⊆ T → C Z = C T) → D T ⊆ C T)
    (Y : Set X) (hY : RepresentsFinalRoster seller R Y) : Set.InjOn seller (D Y) := by
  have hFull : FullRosterContraction seller R D :=
    fun ⦃_ _⦄ hUV _ ↦ (ChoiceFunction.substitutable_iff_chernoff.mp hD) hUV
  refine hFull.feasible ?_ ?_ Y hY
  · rintro U hU _ ⟨x, hx, rfl⟩
    exact mem_of_mem_substituteEnvelope (hComp.le_substituteEnvelope hD U hx)
      (fun T hT ↦ hW T (hU.trans hT.ge))
  intro x y B hne hxy hxW hB he
  have other {b : X} (hb : b ∈ B) : seller b ≠ seller x := by
    have hmem := Set.mem_image_of_mem seller hb
    rw [he] at hmem
    exact hmem.2
  let T := insert x (insert y B)
  have hT : RepresentsFinalRoster seller R T := representsFinalRoster_pair y he
  have hBC : B ⊆ C T := by
    intro b hb
    have hiB := Set.mem_image_of_mem seller hb
    rw [he] at hiB
    have hbC : seller b ∈ seller '' C T := (hW _ hT).symm ▸ hiB.1
    obtain ⟨t, ht, htb⟩ := hbC
    have htB : t ∈ B := by
      rcases C.choose_subset T ht with rfl | rfl | htB
      · exact (other hb htb.symm).elim
      · exact (other hb (htb.symm.trans hxy.symm)).elim
      · exact htB
    exact hB htB hb htb ▸ ht
  have hf : Set.InjOn seller (C T) := hFeas hne hxy hxW hB he
  have hOne : ∃ z, T ⊆ insert z (C T) := by
    obtain ⟨t, ht, htx⟩ : seller x ∈ seller '' C T := (hW T hT).symm ▸ hxW
    rcases C.choose_subset T ht with rfl | rfl | htB
    · refine ⟨y, Set.insert_subset (Set.mem_insert_of_mem _ ht) ?_⟩
      exact Set.insert_subset (Set.mem_insert _ _) (hBC.trans (Set.subset_insert _ _))
    · refine ⟨x, Set.insert_subset (Set.mem_insert _ _) ?_⟩
      exact (Set.insert_subset ht hBC).trans (Set.subset_insert _ _)
    · exact (other htB htx).elim
  exact hf.mono (h T hT hf (fixed_of_one_rejection hW hT hf hOne))

/-- For a fixed substitutable completion, preservation at every profile is
equivalent to full-menu agreement. Full menus must hire exactly the final roster,
but feasibility of the original choices is tested only on pair menus.
The hospital's hiring decisions on partial menus are unrestricted. -/
theorem preservesRosterStability_iff_agree_of_pairMenus
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    (hFeas : FeasibleOnPairMenus seller R C)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesRosterStability seller C D ↔
      ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y := by
  constructor
  · intro h Y hY
    exact hComp.eq_of_injOn (feasible_of_pair_subset hW hFeas hComp hD
      (fun _ hT hf hFix ↦ subset_of_preserves_of_fixed hW hD h hT hf hFix) Y hY)
  · intro h p
    let _ := p
    exact fun _ ↦ stable_of_agree_on_full (R := R) (fun Y _ hY ↦ (hW Y hY).ge) h

/-- With exact hiring on full menus and feasibility on pair menus, a fixed
preserving substitutable completion forces both full-menu assumptions of
the profilewise theorem. Substitutability rules out a double hire, and
agreement passes this conclusion and contraction to the original hospital.
No staffing identity on partial menus is required. -/
theorem feasible_and_fullMenuIRC_of_uniform_preservation
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    (hFeas : FeasibleOnPairMenus seller R C)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    (hPres : PreservesRosterStability seller C D) :
    (∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y)) ∧
      FullMenuIRC seller R C := by
  have hAgree := (preservesRosterStability_iff_agree_of_pairMenus hW hFeas hComp hD).mp
    hPres
  have hFull := fullRosterContraction_of_agreeing_substitutable hD hAgree
  exact ⟨hFull.feasible (fun Y hY ↦ (hW Y hY).le) hFeas,
    fullMenuIRC_of_fullRosterContraction hW hFeas hFull⟩

/-- Under pair-menu feasibility alone, a uniformly preserving substitutable
completion can be required to satisfy IRC exactly when staffing satisfies IRC
on the range. Staffing IRC fixes the hired set on full menus. The given
uniform witness then forces agreement and hence contraction there. -/
theorem uniform_preservation_with_irc_iff_of_pairMenus
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : FeasibleOnPairMenus seller R C) :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      PreservesRosterStability seller C D) ↔
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ PreservesRosterStability seller C D) ∧
      StaffingIRCOnRange seller R := by
  constructor
  · rintro ⟨D, hComp, hD, hIRC, hPres⟩
    exact ⟨⟨D, hComp, hD, hPres⟩, staffingIRCOnRange_of_completion hRoster hComp hIRC⟩
  · rintro ⟨⟨D, hComp, hD, hPres⟩, hR⟩
    have hAgree := (preservesRosterStability_iff_agree_of_pairMenus
      (fun _ hY ↦ hR.image_of_full hRoster hY) hFeas hComp hD).mp hPres
    obtain ⟨E, he, hs, hi, hAll⟩ := exists_uniform_completion_of_fullRosterContraction
      hRoster hFeas ⟨D, hComp, hD⟩ hR (fullRosterContraction_of_agreeing_substitutable hD hAgree)
    exact ⟨E, he, hs, hi, fun p Y ↦ (hAll p Y).mp⟩

/-- Assume staffing IRC and feasibility of hospital choices on full menus. A fixed
substitutable completion preserves all original stable assignments at every profile
exactly when it agrees with `C` on every full menu. Neither hospital rule needs IRC. -/
theorem preservesRosterStability_iff_agree_on_full
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hRIRC : R.Consistent)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesRosterStability seller C D ↔
      ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y :=
  preservesRosterStability_iff_agree_of_pairMenus
    (fun Y hY ↦ (hRoster Y).trans (hY.roster_eq hRIRC))
    (feasibleOnPairMenus_of_full hFeas) hComp hD

private theorem le_uniformRosterCompletion_of_agree
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    (h : ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y) :
    D ≤ uniformRosterCompletion seller R C := by
  classical
  intro Y x hx
  by_cases hY : RepresentsFinalRoster seller R Y
  · rw [uniformRosterCompletion_eq_of_full hY, ← h Y hY]
    exact hx
  rw [uniformRosterCompletion_eq_of_partial hY]
  exact ⟨D.choose_subset Y hx, mem_roster_of_mem_substitutable_completion hRoster hComp hD hx⟩

/-- A substitutable completion lies below the canonical rule on every menu exactly
when it agrees with `C` on full menus. Full-menu feasibility forces agreement there,
and the bound on partial menus follows from staffing. No IRC is needed. -/
theorem le_uniformRosterCompletion_iff_agree_on_full
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    D ≤ uniformRosterCompletion seller R C ↔
      ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y := by
  constructor
  · intro h Y hY
    have hSub := h Y
    rw [uniformRosterCompletion_eq_of_full hY] at hSub
    exact hComp.eq_of_injOn ((hFeas Y hY).mono hSub)
  · exact le_uniformRosterCompletion_of_agree hRoster hComp hD

/-- Under exact staffing on full menus, the pointwise bound also characterizes
agreement when feasibility is known only on pair menus. -/
theorem le_uniformRosterCompletion_iff_agree_of_pairMenus
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    (hFeas : FeasibleOnPairMenus seller R C)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    D ≤ uniformRosterCompletion seller R C ↔
      ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y := by
  refine ⟨fun h Y hY ↦ hComp.eq_of_injOn
    (feasible_of_pair_subset hW hFeas hComp hD ?_ Y hY),
    le_uniformRosterCompletion_of_agree hRoster hComp hD⟩
  intro T hT _ _
  have hSub := h T
  rwa [uniformRosterCompletion_eq_of_full hT] at hSub

/-- With exact staffing on full menus, pair-menu feasibility suffices to
test a fixed substitutable completion by pointwise comparison to the canonical rule. -/
theorem preservesRosterStability_iff_le_of_pairMenus
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    (hFeas : FeasibleOnPairMenus seller R C)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesRosterStability seller C D ↔ D ≤ uniformRosterCompletion seller R C :=
  (preservesRosterStability_iff_agree_of_pairMenus hW hFeas hComp hD).trans
    (le_uniformRosterCompletion_iff_agree_of_pairMenus hRoster hW hFeas hComp hD).symm

/-- Under staffing IRC and feasibility on full menus, a fixed substitutable completion
preserves stability at every profile exactly when each of its choices is contained in
the corresponding choice of `uniformRosterCompletion`. -/
theorem preservesRosterStability_iff_le_uniformRosterCompletion
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hRIRC : R.Consistent)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesRosterStability seller C D ↔ D ≤ uniformRosterCompletion seller R C :=
  (preservesRosterStability_iff_agree_on_full hRoster hFeas hRIRC hComp hD).trans
    (le_uniformRosterCompletion_iff_agree_on_full hRoster hFeas hComp hD).symm

/-- If full menus hire exactly the final roster and the pair-menu test holds,
substitutability makes the canonical completion the greatest uniformly
preserving substitutable completion. No IRC assumption is needed. -/
theorem isGreatest_uniformRosterCompletion_of_substitutable
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    (hFeas : FeasibleOnPairMenus seller R C)
    (hSub : (uniformRosterCompletion seller R C).Substitutable) :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesRosterStability seller C D} (uniformRosterCompletion seller R C) := by
  refine ⟨⟨uniformRosterCompletion_isCompletionOf hRoster, hSub, ?_⟩, ?_⟩
  · intro p
    let _ := p
    exact fun _ ↦ stable_of_agree_on_full (R := R) (fun Y _ hY ↦ (hW Y hY).ge)
      (fun _ hY ↦ uniformRosterCompletion_eq_of_full hY)
  · rintro D ⟨hComp, hD, hPres⟩
    exact (preservesRosterStability_iff_le_of_pairMenus hRoster hW hFeas hComp hD).mp hPres

/-- A single substitutable completion works for all profiles exactly when
the canonical rule is substitutable. This fixed-rule characterization uses
exact staffing on full menus and feasibility only on pair menus. -/
theorem uniform_preservation_iff_uniformRosterCompletion_substitutable
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    (hFeas : FeasibleOnPairMenus seller R C) :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ PreservesRosterStability seller C D) ↔
      (uniformRosterCompletion seller R C).Substitutable := by
  constructor
  · rintro ⟨D, hComp, hD, hPres⟩
    have hAgree := (preservesRosterStability_iff_agree_of_pairMenus hW hFeas hComp hD).mp
      hPres
    exact (uniformRosterCompletion_substitutable_iff hRoster).mpr
      ⟨⟨D, hComp, hD⟩, fullRosterContraction_of_agreeing_substitutable hD hAgree⟩
  · intro h
    exact ⟨_, (isGreatest_uniformRosterCompletion_of_substitutable hRoster hW hFeas h).1⟩

/-- Under full-menu IRC and feasibility on full menus, a substitutable
completion can be chosen separately at each profile if and only if a single
one works for all profiles. There is no staffing IRC assumption. -/
theorem profilewise_preservation_iff_uniform_of_fullMenuIRC
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hCIRC : FullMenuIRC seller R C) :
    HasProfilewiseRosterPreservation seller C ↔
      ∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ PreservesRosterStability seller C D :=
  (profilewise_preservation_iff_uniformRosterCompletion_substitutable hRoster hFeas hCIRC).trans
    (uniform_preservation_iff_uniformRosterCompletion_substitutable hRoster
      (fun _ hY ↦ hCIRC.image_of_full hRoster hY) (feasibleOnPairMenus_of_full hFeas)).symm

/-- With substitutable IRC staffing, pair-menu feasibility and full-roster contraction,
the canonical rule is greatest by pointwise inclusion among substitutable completions
preserving stability at every profile. Competitors need not satisfy IRC. For IRC of
the canonical rule see `uniformRosterCompletion_consistent_of_fullRosterContraction`. -/
theorem isGreatest_uniformRosterCompletion
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hPair : FeasibleOnPairMenus seller R C)
    (hRSub : R.Substitutable) (hRIRC : R.Consistent)
    (hFull : FullRosterContraction seller R C) :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesRosterStability seller C D} (uniformRosterCompletion seller R C) :=
  isGreatest_uniformRosterCompletion_of_substitutable hRoster
    (fun Y hY ↦ (hRoster Y).trans (hY.roster_eq hRIRC)) hPair
    (uniformRosterCompletion_substitutable hRoster hRSub hFull)

/-- Under full-menu IRC and feasibility on full menus, profilewise preservation holds
exactly when the canonical rule is greatest among uniformly preserving substitutable
completions. Greatestness includes membership and compares choices by inclusion on
every menu. No separate staffing axioms are needed. -/
theorem isGreatest_uniformRosterCompletion_iff_profilewise_preservation
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hCIRC : FullMenuIRC seller R C) :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesRosterStability seller C D} (uniformRosterCompletion seller R C) ↔
        HasProfilewiseRosterPreservation seller C := by
  constructor
  · rintro ⟨⟨hComp, hSub, hPres⟩, -⟩ p
    exact ⟨_, hComp, hSub, hPres p⟩
  · intro h
    exact isGreatest_uniformRosterCompletion_of_substitutable hRoster
      (fun _ hY ↦ hCIRC.image_of_full hRoster hY) (feasibleOnPairMenus_of_full hFeas)
      ((profilewise_preservation_iff_uniformRosterCompletion_substitutable
        hRoster hFeas hCIRC).mp h)

end MathEconLib.Matching
