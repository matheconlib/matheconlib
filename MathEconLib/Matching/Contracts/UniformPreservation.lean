/-
Copyright (c) 2026 Scott Duke Kominers, MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers, MathEconLib contributors
-/
module

public import MathEconLib.Choice.Matching.SubstituteEnvelope
public import MathEconLib.Matching.Contracts.SingleHospitalStability

import Mathlib.Data.Set.Function
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Uniform preservation under term-independent hiring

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

Write `W = R (Set.range seller)` for the doctors chosen when all contracts are
available. A menu **covers** `W` if each doctor in `W` has an offer. It can
include other doctors and several offers for the same doctor. In this module,
a covering menu always means one covering `W`. A partial menu omits at least
one member of `W`.
A **feasible** set contains at most one term per doctor. A completion `D` must
agree with `C` whenever the *choice* `D Y` is feasible, even if the menu `Y` is not.
With substitutability, a chosen contract remains chosen on every smaller menu containing it.

## Why covering menus determine stability

Suppose `C` chooses feasibly and satisfies irrelevance of rejected contracts (IRC)
on menus covering W. Deleting rejected offers leaves the choice unchanged
whenever the remaining menu still covers W.

Every covering menu then hires exactly W. If some of these doctors were
missing from a feasible assignment, they could block together with one offer apiece. Thus
every stable assignment covers W. Testing a block adds offers to that assignment,
so the hospital is again choosing on a covering menu. Agreement on covering menus therefore
protects the entire stable set.

The canonical rule `uniformCompletion` keeps `C` on covering menus. Everywhere
else it takes every offered term of each doctor selected by `R`. This can retain
a term that `C` would drop when another doctor's offers disappear. The example in
`MathEconLibExamples.Matching.UniformPreservation` needs just one such change.

## One rule for every ranking

Under the preceding hypotheses the following conditions are equivalent.

* At each profile some substitutable completion preserves all original stable
  assignments. This completion may depend on the profile.
* One substitutable completion gives exactly the original stable set at every profile.
* A substitutable completion exists and `C` satisfies substitutability on that domain. Each
  term chosen on a covering menu stays chosen on every smaller covering menu containing it.
* The canonical rule is substitutable. It is then the greatest uniformly preserving
  substitutable completion by inclusion of chosen contracts on each menu.

For necessity, one profile makes the choices on two nested covering menus stable
simultaneously. The same completion must preserve both. Its choice on the union
of the two assignments forces contraction. Conversely, contraction handles reductions
to covering menus. On a smaller partial menu, substitutability of staffing on represented
doctors keeps the doctor hired, and the canonical rule keeps all their offers.

A preserving completion can also satisfy IRC exactly when the hiring rule satisfies
IRC on subsets of `Set.range seller`, provided preservation is possible. Global hospital IRC
implies both IRC conditions. The canonical rule satisfies IRC if and only if
both hold, independently of substitutability.

## Testing a fixed rule

Suppose covering menus hire exactly W. Assume `FeasibleOnPairMenus`,
which tests feasibility of the hospital's choices only on menus with two offers
for one doctor in W, one for each other member and nothing else. For a fixed
substitutable completion, uniform preservation is equivalent to agreement on covering menus
even if hiring on partial menus depends on terms. Agreement then forces feasibility
and IRC on all covering menus.

In fact, contraction and pair-menu feasibility together are equivalent to covering-menu
IRC and `OwnOffersDetermineTerm`. A hired doctor's chosen term then depends only
on that doctor's offers on covering menus.

Under the staffing identity, preservation is also equivalent to lying below the
canonical rule on every menu. The two cycles in
`MathEconLibExamples.Matching.PreservationCycle` explain why the converse
for completions chosen separately at each profile needs stronger assumptions.

Without a preservation requirement, the greatest substitutable completion, when
one exists, takes every term of every selected doctor on all menus. It is the
substitute envelope. Existence amounts to contraction of staffing on subsets of
`Set.range seller`. Without substitutability, `ChoiceFunction.unrestrictedCompletion`
is greatest and can take even the offers of doctors outside the selected set.

The fixed-profile stable-set result is in `SingleHospitalStableSets`. These results are part of
ongoing work on substitute completions and stable outcomes. The characterization with
explicit agreement on covering menus was suggested by Svyable in the review of PR #358.
-/

@[expose] public section

namespace MathEconLib.Matching

open MathEconLib.Choice

variable {X S : Type*} {seller : X → S} {R : ChoiceFunction S} {C : ChoiceFunction X}

/-- Under staffing IRC, every covering menu yields exactly W. -/
theorem Covers.hiring_eq {Y : Set X}
    (hY : Covers seller (R (Set.range seller)) Y) (hRIRC : R.Consistent) :
    R (seller '' Y) = R (Set.range seller) :=
  hRIRC hY (Set.image_subset_range seller Y)

/-- Staffing IRC restricted to doctors with contracts already pins down the
hired set on every covering menu. -/
theorem hiring_eq_of_consistentOn_range (h : R.ConsistentOn (fun I ↦ I ⊆ Set.range seller))
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    {Y : Set X} (hY : Covers seller (R (Set.range seller)) Y) :
    seller '' C Y = R (Set.range seller) :=
  (hHiring Y).trans (h (Set.image_subset_range seller Y) Set.Subset.rfl hY
    (Set.image_subset_range seller Y))

/-- A covering menu hires exactly W under IRC on covering menus. Restore
every term of each represented doctor. This keeps staffing unchanged and
includes every term chosen from the universe, so IRC on covering menus applies. -/
theorem hiring_eq_of_consistentOn_covers (h : C.ConsistentOn (Covers seller (R (Set.range seller))))
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    {Y : Set X} (hY : Covers seller (R (Set.range seller)) Y) :
    seller '' C Y = R (Set.range seller) := by
  have hAll := hHiring Set.univ
  rw [Set.image_univ] at hAll
  have hFull := hY.mono (Set.subset_preimage_image seller Y)
  have hKeep : C Set.univ ⊆ seller ⁻¹' (seller '' Y) := by
    intro x hx
    exact hY (hAll ▸ Set.mem_image_of_mem seller hx)
  have he := congrArg (Set.image seller)
    (h hFull (hFull.mono (Set.subset_univ _)) hKeep (Set.subset_univ _))
  rw [hHiring, Set.image_preimage_eq_of_subset (Set.image_subset_range seller Y), hAll] at he
  exact (hHiring Y).trans he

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
theorem consistentOn_range_of_completion {D : ChoiceFunction X}
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hComp : C.IsCompletionOf seller D) (hD : D.Consistent) :
    R.ConsistentOn (fun I ↦ I ⊆ Set.range seller) := by
  intro I J _ hJ hRI hIJ
  obtain ⟨V, hV, he, hu⟩ := exists_representatives hIJ hJ
  have hv : seller '' D V = R J := by
    rw [hComp.eq_of_injOn_menu hV, hHiring, he]
  have hkeep : D V ⊆ V ∩ seller ⁻¹' I := by
    intro x hx
    exact ⟨D.choose_subset V hx, hRI (hv ▸ Set.mem_image_of_mem seller hx)⟩
  rw [← hu, ← hHiring, ← hComp.eq_of_injOn_menu (hV.mono Set.inter_subset_left),
    hD hkeep Set.inter_subset_left, hv]

/-- Under the staffing identity, hospital IRC implies staffing IRC on subsets of
`Set.range seller`. Doctors without contracts never enter this comparison. -/
theorem hiring_consistentOn_range
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) (hCIRC : C.Consistent) :
    R.ConsistentOn (fun I ↦ I ⊆ Set.range seller) :=
  consistentOn_range_of_completion hHiring (ChoiceFunction.isCompletionOf_refl seller C) hCIRC

/-- Contraction of staffing on sets of represented doctors makes the rule
taking every term of every selected doctor substitutable. -/
theorem allTermsOfChosenDoctors_substitutable_of_contraction
    (hR : R.SubstitutableOn (fun I ↦ I ⊆ Set.range seller)) :
    (allTermsOfChosenDoctors seller R).Substitutable := by
  apply ChoiceFunction.substitutable_iff_chernoff.mpr
  intro U V hUV x hx
  exact ⟨hx.2, hR (Set.image_mono hUV) (Set.image_subset_range seller U)
      (Set.image_subset_range seller V)
    ⟨hx.1.2, Set.mem_image_of_mem seller hx.2⟩⟩

/-- A substitutable completion exists exactly when staffing is substitutable on subsets
of `Set.range seller`. For necessity, use menus with one offer per doctor. For sufficiency,
take every offered term of each selected doctor. This needs no IRC. -/
theorem substitutablyCompletable_iff_hiring_substitutableOn_range
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) :
    C.SubstitutablyCompletable seller ↔
      R.SubstitutableOn (fun I ↦ I ⊆ Set.range seller) := by
  constructor
  · rintro ⟨D, hComp, hD⟩ I J hIJ _ hJ i ⟨hi, hiI⟩
    obtain ⟨V, hV, he, hu⟩ := exists_representatives hIJ hJ
    let U := V ∩ seller ⁻¹' I
    have hv : seller '' D V = R J := by
      rw [hComp.eq_of_injOn_menu hV, hHiring, he]
    obtain ⟨x, hx, rfl⟩ : i ∈ seller '' D V := hv.symm ▸ hi
    have hUV : U ⊆ V := Set.inter_subset_left
    have hxU := hD.mem_of_subset hUV hx ⟨D.choose_subset V hx, hiI⟩
    rw [← hu, ← hHiring, ← hComp.eq_of_injOn_menu (hV.mono hUV)]
    exact Set.mem_image_of_mem seller hxU
  · intro hR
    exact ⟨allTermsOfChosenDoctors seller R, allTermsOfChosenDoctors_isCompletionOf seller hHiring,
      allTermsOfChosenDoctors_substitutable_of_contraction hR⟩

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
theorem substituteEnvelope_le_allTermsOfChosenDoctors
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) :
    ChoiceFunction.substituteEnvelope seller C ≤ allTermsOfChosenDoctors seller R := by
  intro Y x hx
  exact ⟨hx.1, mem_of_mem_substituteEnvelope hx (fun T hT ↦ by rw [hHiring, hT])⟩

/-- Whenever a substitutable completion exists, the rule taking all offered
terms of selected doctors is exactly the library's substitute envelope. This
identity needs no hospital IRC. -/
theorem substituteEnvelope_eq_allTermsOfChosenDoctors
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hComp : C.SubstitutablyCompletable seller) :
    ChoiceFunction.substituteEnvelope seller C = allTermsOfChosenDoctors seller R :=
  le_antisymm (substituteEnvelope_le_allTermsOfChosenDoctors hHiring)
    ((allTermsOfChosenDoctors_isCompletionOf seller hHiring).le_substituteEnvelope
      (allTermsOfChosenDoctors_substitutable_of_contraction
        ((substitutablyCompletable_iff_hiring_substitutableOn_range hHiring).mp hComp)))

/-- Among all substitutable completions, the greatest takes every term of
each hired doctor. This comparison imposes no preservation requirement. -/
theorem isGreatest_allTermsOfChosenDoctors
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hComp : C.SubstitutablyCompletable seller) :
    IsGreatest {D | C.IsCompletionOf seller D ∧
      D.Substitutable} (allTermsOfChosenDoctors seller R) := by
  refine ⟨⟨allTermsOfChosenDoctors_isCompletionOf seller hHiring, ?_⟩, ?_⟩
  · rw [← substituteEnvelope_eq_allTermsOfChosenDoctors hHiring hComp]
    exact ChoiceFunction.substituteEnvelope_substitutable _ _
  · rintro D ⟨hD, hSub⟩
    exact (hD.le_substituteEnvelope hSub).trans
      (substituteEnvelope_le_allTermsOfChosenDoctors hHiring)

/-- Feasibility on the smallest covering menus with a repeated doctor. Each
such menu offers two distinct terms to one doctor in W, a single
term to every other doctor in W, and nothing to anyone else. -/
def FeasibleOnPairMenus (seller : X → S) (R : ChoiceFunction S) (C : ChoiceFunction X) : Prop :=
  ∀ ⦃x y : X⦄ ⦃B : Set X⦄, x ≠ y → seller x = seller y → seller x ∈ R (Set.range seller) →
    Set.InjOn seller B → seller '' B = R (Set.range seller) \ {seller x} →
      Set.InjOn seller (C (insert x (insert y B)))

private theorem covers_pair {x : X} (y : X) {B : Set X}
    (he : seller '' B = R (Set.range seller) \ {seller x}) :
    Covers seller (R (Set.range seller)) (insert x (insert y B)) := by
  intro i hi
  by_cases hiX : i = seller x
  · exact ⟨x, Set.mem_insert _ _, hiX.symm⟩
  have hiB : i ∈ seller '' B := by rw [he]; exact ⟨hi, hiX⟩
  exact Set.image_mono ((Set.subset_insert y B).trans (Set.subset_insert x _)) hiB

/-- Feasibility of choices on all covering menus implies the pair-menu test. -/
theorem feasibleOnPairMenus_of_covers
    (hFeas : ∀ Y, Covers seller (R (Set.range seller)) Y → Set.InjOn seller (C Y)) :
    FeasibleOnPairMenus seller R C :=
  fun ⦃_ y⦄ ⦃_⦄ _ _ _ _ he ↦ hFeas _ (covers_pair y he)

/-- Under substitutability on covering menus, feasibility on pair menus rules out a
double hire on any covering menu. Keep the two terms and one offer per other
doctor in W. The hospital may leave hiring positions vacant, provided
it hires no outsiders on covering menus. -/
theorem feasible_of_substitutableOn_covers (h :
    C.SubstitutableOn (Covers seller (R (Set.range seller))))
    (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y ⊆ R (Set.range seller))
    (hPair : FeasibleOnPairMenus seller R C)
    (Y : Set X) (hY : Covers seller (R (Set.range seller)) Y) : Set.InjOn seller (C Y) := by
  intro x hx y hy hxy
  by_contra hne
  have hxW := hW Y hY (Set.mem_image_of_mem seller hx)
  have hs : Set.SurjOn seller Y (R (Set.range seller) \ {seller x}) :=
    Set.sdiff_subset.trans hY
  obtain ⟨B, hBY, hB, he⟩ := hs.exists_subset_injOn_image_eq
  have hTY : insert x (insert y B) ⊆ Y := Set.insert_subset (C.choose_subset Y hx)
    (Set.insert_subset (C.choose_subset Y hy) hBY)
  have hSub := h hTY (covers_pair y he) hY
  exact hne (hPair hne hxy hxW hB he (hSub ⟨hx, Set.mem_insert _ _⟩)
    (hSub ⟨hy, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩) hxy)

/-- With exact hiring on covering menus, contraction and the pair-menu test imply
IRC on covering menus. Retaining the larger menu's choices leaves no room for a new
term of any hired doctor. -/
theorem consistentOn_covers_of_substitutableOn_covers
    (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller))
    (hPair : FeasibleOnPairMenus seller R C)
    (hFull : C.SubstitutableOn (Covers seller (R (Set.range seller)))) :
      C.ConsistentOn (Covers seller (R (Set.range seller))) := by
  intro U V hU _ hKeep hUV
  have hSub : C V ⊆ C U := fun _ hx ↦ hFull hUV hU (hU.mono hUV) ⟨hx, hKeep hx⟩
  have hf := feasible_of_substitutableOn_covers hFull (fun Y hY ↦ (hW Y hY).le) hPair U hU
  exact (hf.image_eq_image_iff Set.Subset.rfl hSub).mp
    ((hW U hU).trans (hW V (hU.mono hUV)).symm)

/-- If a doctor is hired on two covering menus offering that doctor the same terms, any
terms chosen for that doctor must coincide. Taking the two menus equal also rules out
choosing multiple terms of one doctor on a covering menu. -/
def OwnOffersDetermineTerm (seller : X → S) (R : ChoiceFunction S)
    (C : ChoiceFunction X) : Prop :=
  ∀ ⦃U V : Set X⦄, Covers seller (R (Set.range seller)) U → Covers seller (R (Set.range seller)) V →
    ∀ ⦃x y : X⦄, x ∈ C U → y ∈ C V → seller x = seller y →
      {z ∈ U | seller z = seller x} = {z ∈ V | seller z = seller x} → x = y

/-- Taking the same menu twice rules out two chosen terms for the same doctor. -/
theorem OwnOffersDetermineTerm.feasible (h : OwnOffersDetermineTerm seller R C)
    (Y : Set X) (hY : Covers seller (R (Set.range seller)) Y) : Set.InjOn seller (C Y) := by
  intro x hx y hy he
  exact h hY hY hx hy he rfl

/-- Suppose every covering menu hires exactly W. Contraction and
feasibility on pair menus together are equivalent to IRC on covering menus and
independence of other doctors' offers. For the forward direction, compare two
menus with their union. In reverse, restore the larger menu's chosen terms and
apply IRC. No condition on partial menus is required. -/
theorem contraction_and_pairMenus_iff_consistentOn_covers_and_ownTerms
    (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller)) :
    C.SubstitutableOn (Covers seller (R (Set.range seller))) ∧ FeasibleOnPairMenus seller R C ↔
      C.ConsistentOn (Covers seller (R (Set.range seller))) ∧
        OwnOffersDetermineTerm seller R C := by
  constructor
  · rintro ⟨h, hPair⟩
    refine ⟨consistentOn_covers_of_substitutableOn_covers hW hPair h, ?_⟩
    have hFeas := feasible_of_substitutableOn_covers h (fun Y hY ↦ (hW Y hY).le) hPair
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
    have hzU := h Set.subset_union_left hU hUnion ⟨hz, hzMem.elim id hzBoth.mpr⟩
    have hzV := h Set.subset_union_right hV hUnion ⟨hz, hzMem.elim hzBoth.mp id⟩
    exact (hFeas U hU hzU hx hzx).symm.trans (hFeas V hV hzV hy (hzx.trans hxy))
  · rintro ⟨hCIRC, h⟩
    refine ⟨?_, feasibleOnPairMenus_of_covers h.feasible⟩
    intro U V hUV hU _ x hx
    have hV := hU.mono hUV
    have hi : seller x ∈ seller '' C U := by
      rw [hW _ hU, ← hW _ hV]
      exact Set.mem_image_of_mem seller hx.1
    obtain ⟨y, hy, hyx⟩ := hi
    -- Adding the choice from V keeps the same offers for the doctor of x.
    have hT := hU.mono (Set.subset_union_left (t := C V))
    have he : C (U ∪ C V) = C V :=
      hCIRC hT hV Set.subset_union_right (Set.union_subset hUV (C.choose_subset V))
    have hxT : x ∈ C (U ∪ C V) := he.symm ▸ hx.1
    have hOwn : {z ∈ U ∪ C V | seller z = seller x} = {z ∈ U | seller z = seller x} := by
      ext z
      exact ⟨fun hz ↦ ⟨hz.1.elim id (fun hzV ↦ (h.feasible V hV hzV hx.1 hz.2).symm ▸ hx.2),
        hz.2⟩, fun hz ↦ ⟨Or.inl hz.1, hz.2⟩⟩
    exact (h hT hU hxT hy hyx.symm hOwn).symm ▸ hy

/-- Under the staffing identity and IRC on covering menus, pair-menu feasibility
suffices to identify contraction with independence of other doctors' offers.
The staffing rule need not be substitutable. -/
theorem substitutableOn_covers_iff_ownOffersDetermineTerm_of_consistentOn_covers
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hPair : FeasibleOnPairMenus seller R C)
    (hCIRC : C.ConsistentOn (Covers seller (R (Set.range seller)))) :
    C.SubstitutableOn (Covers seller (R (Set.range seller))) ↔
      OwnOffersDetermineTerm seller R C := by
  have h := contraction_and_pairMenus_iff_consistentOn_covers_and_ownTerms
    (fun _ hY ↦ hiring_eq_of_consistentOn_covers hCIRC hHiring hY)
  exact ⟨fun hc ↦ (h.mp ⟨hc, hPair⟩).2, fun ho ↦ (h.mpr ⟨hCIRC, ho⟩).1⟩

/-- Global hospital IRC implies the IRC on covering menus used in the own-terms test. -/
theorem substitutableOn_covers_iff_ownOffersDetermineTerm
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hPair : FeasibleOnPairMenus seller R C)
    (hCIRC : C.Consistent) :
    C.SubstitutableOn (Covers seller (R (Set.range seller))) ↔ OwnOffersDetermineTerm seller R C :=
  substitutableOn_covers_iff_ownOffersDetermineTerm_of_consistentOn_covers hHiring hPair
    (hCIRC.onDomain (Covers seller (R (Set.range seller))))

/-- The canonical rule keeps the original choice on covering menus and takes every offered
term of each doctor selected by staffing on all other menus. The staffing identity
makes this rule a completion. See `uniformCompletion_substitutable_iff` for
the additional conditions for substitutability. -/
noncomputable def uniformCompletion (seller : X → S) (R : ChoiceFunction S)
    (C : ChoiceFunction X) : ChoiceFunction X := by
  classical
  refine ⟨fun Y ↦ if Covers seller (R (Set.range seller)) Y then C Y
    else allTermsOfChosenDoctors seller R Y, ?_⟩
  intro Y
  split
  · exact C.choose_subset _
  · exact fun _ hx ↦ hx.1

/-- On a covering menu the canonical rule agrees with the hospital, term for term. -/
theorem uniformCompletion_eq_of_covers {Y : Set X}
    (hY : Covers seller (R (Set.range seller)) Y) : uniformCompletion seller R C Y = C Y := by
  classical
  exact ite_eq_left hY

/-- On a menu missing a doctor in W, keep every offer of each selected doctor. -/
theorem uniformCompletion_eq_of_not_covers {Y : Set X}
    (hY : ¬Covers seller (R (Set.range seller)) Y) :
    uniformCompletion seller R C Y = {x ∈ Y | seller x ∈ R (seller '' Y)} := by
  classical
  exact ite_eq_right hY

/-- On every menu the canonical completion hires exactly the doctors selected by `R`.
It may take several terms of a selected doctor on a partial menu. -/
theorem image_uniformCompletion
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) (Y : Set X) :
    seller '' uniformCompletion seller R C Y = R (seller '' Y) := by
  classical
  by_cases hY : Covers seller (R (Set.range seller)) Y
  · rw [uniformCompletion_eq_of_covers hY, hHiring]
  · rw [uniformCompletion_eq_of_not_covers hY]
    ext i
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hi
      obtain ⟨x, hx, rfl⟩ := R.choose_subset _ hi
      exact ⟨x, ⟨hx, hi⟩, rfl⟩

/-- Under the staffing identity the canonical rule is a completion. It keeps all
originally chosen terms and adds terms only for doctors already hired. -/
theorem uniformCompletion_isCompletionOf
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) :
    C.IsCompletionOf seller (uniformCompletion seller R C) := by
  apply ChoiceFunction.isCompletionOf_of_le_of_image_subset
  · intro Y
    classical
    by_cases hY : Covers seller (R (Set.range seller)) Y
    · rw [uniformCompletion_eq_of_covers hY]
    · rw [uniformCompletion_eq_of_not_covers hY]
      intro x hx
      refine ⟨C.choose_subset _ hx, ?_⟩
      rw [← hHiring]
      exact ⟨x, hx, rfl⟩
  · intro Y
    rw [image_uniformCompletion hHiring, hHiring]

/-- If a substitutable rule agrees with `C` on covering menus, `C` satisfies substitutability
on covering menus. The agreeing rule need not be a completion. -/
theorem substitutableOn_covers_of_agreeing_substitutable {D : ChoiceFunction X}
    (hD : D.Substitutable)
    (hAgree : ∀ Y, Covers seller (R (Set.range seller)) Y → D Y = C Y) :
    C.SubstitutableOn (Covers seller (R (Set.range seller))) := by
  intro U V hUV hU _
  rw [← hAgree U hU, ← hAgree V (hU.mono hUV)]
  exact (ChoiceFunction.substitutable_iff_chernoff.mp hD) hUV

/-- The canonical completion is substitutable exactly when some substitutable
completion exists and the original hospital choice satisfies substitutability on covering menus. -/
theorem uniformCompletion_substitutable_iff
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) :
    (uniformCompletion seller R C).Substitutable ↔
      C.SubstitutablyCompletable seller ∧
        C.SubstitutableOn (Covers seller (R (Set.range seller))) := by
  refine ⟨fun h ↦ ⟨⟨_, uniformCompletion_isCompletionOf hHiring, h⟩,
    substitutableOn_covers_of_agreeing_substitutable h
      (fun _ hY ↦ uniformCompletion_eq_of_covers hY)⟩, ?_⟩
  rintro ⟨hComp, hFull⟩
  have hR := (substitutablyCompletable_iff_hiring_substitutableOn_range hHiring).mp hComp
  apply ChoiceFunction.substitutable_iff_chernoff.mpr
  intro U V hUV x hx
  classical
  by_cases hU : Covers seller (R (Set.range seller)) U
  · have hV := hU.mono hUV
    rw [uniformCompletion_eq_of_covers hU]
    apply hFull hUV hU hV
    rwa [uniformCompletion_eq_of_covers hV] at hx
  · rw [uniformCompletion_eq_of_not_covers hU]
    refine ⟨hx.2, hR (Set.image_mono hUV) (Set.image_subset_range seller U)
      (Set.image_subset_range seller V)
      ⟨?_, Set.mem_image_of_mem seller hx.2⟩⟩
    rw [← image_uniformCompletion hHiring V]
    exact Set.mem_image_of_mem seller hx.1

/-- Substitutable staffing and substitutability on covering menus make the canonical rule
substitutable. Staffing controls contractions to partial menus, and the original
hospital choice controls contractions to covering menus. -/
theorem uniformCompletion_substitutable
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) (hRSub : R.Substitutable)
    (hFull : C.SubstitutableOn (Covers seller (R (Set.range seller)))) :
    (uniformCompletion seller R C).Substitutable :=
  (uniformCompletion_substitutable_iff hHiring).mpr
    ⟨(substitutablyCompletable_iff_hiring_substitutableOn_range hHiring).mpr
      (hRSub.onDomain _), hFull⟩

/-- With substitutable staffing, substitutability on covering menus is equivalent to the
existence of a substitutable completion agreeing on every covering menu. This equivalence
requires no rankings, finiteness, feasibility or IRC. -/
theorem substitutableOn_covers_iff_exists_agreeing_completion
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) (hRSub : R.Substitutable) :
    C.SubstitutableOn (Covers seller (R (Set.range seller))) ↔
      ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧
        ∀ Y, Covers seller (R (Set.range seller)) Y → D Y = C Y := by
  constructor
  · intro h
    exact ⟨_, uniformCompletion_isCompletionOf hHiring,
      uniformCompletion_substitutable hHiring hRSub h,
      fun _ hY ↦ uniformCompletion_eq_of_covers hY⟩
  · rintro ⟨D, -, hD, hAgree⟩
    exact substitutableOn_covers_of_agreeing_substitutable hD hAgree

/-- Exact IRC criterion for the canonical completion. Covering menus test the
hospital directly. To test staffing on all represented doctor sets, use one
representative term per doctor. Conversely, deleting rejected terms preserves
the hired doctors and hence the branch used by the construction. -/
theorem uniformCompletion_consistent_iff
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) :
    (uniformCompletion seller R C).Consistent ↔
      R.ConsistentOn (fun I ↦ I ⊆ Set.range seller) ∧
        C.ConsistentOn (Covers seller (R (Set.range seller))) := by
  refine ⟨fun h ↦ ⟨consistentOn_range_of_completion hHiring
    (uniformCompletion_isCompletionOf hHiring) h, ?_⟩, ?_⟩
  · intro U V hU _ hKeep hUV
    have hV := hU.mono hUV
    rw [← uniformCompletion_eq_of_covers hU, ← uniformCompletion_eq_of_covers hV]
    refine h ?_ hUV
    rwa [uniformCompletion_eq_of_covers hV]
  rintro ⟨hR, hC⟩
  intro V U hDU hUV
  classical
  have hImg := Set.image_mono (f := seller) hDU
  rw [image_uniformCompletion hHiring] at hImg
  by_cases hV : Covers seller (R (Set.range seller)) V
  · have he := hR (Set.image_subset_range seller V) Set.Subset.rfl hV
    (Set.image_subset_range seller V)
    have hU : Covers seller (R (Set.range seller)) U := by
      rw [he] at hImg
      exact hImg
    rw [uniformCompletion_eq_of_covers hU, uniformCompletion_eq_of_covers hV]
    rw [uniformCompletion_eq_of_covers hV] at hDU
    exact hC hU hV hDU hUV
  · have hU : ¬Covers seller (R (Set.range seller)) U := fun h ↦ hV (h.mono hUV)
    have he := hR (Set.image_subset_range seller U) (Set.image_subset_range seller V) hImg
      (Set.image_mono hUV)
    rw [uniformCompletion_eq_of_not_covers hU, uniformCompletion_eq_of_not_covers hV]
    rw [uniformCompletion_eq_of_not_covers hV] at hDU
    apply Set.Subset.antisymm
    · intro x hx
      exact ⟨hUV hx.1, he ▸ hx.2⟩
    · intro x hx
      exact ⟨hDU hx, he.symm ▸ hx.2⟩

/-- Under the staffing identity, hospital IRC implies IRC of the canonical completion.
On partial menus, use staffing IRC restricted to doctors with contracts. -/
theorem uniformCompletion_consistent
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) (hCIRC : C.Consistent) :
    (uniformCompletion seller R C).Consistent :=
  (uniformCompletion_consistent_iff hHiring).mpr
    ⟨hiring_consistentOn_range hHiring hCIRC, hCIRC.onDomain (Covers seller (R (Set.range seller)))⟩

/-- Under staffing IRC on sets of represented doctors, contraction and the
pair-menu test give IRC of the canonical completion. -/
theorem uniformCompletion_consistent_of_substitutableOn_covers
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hPair : FeasibleOnPairMenus seller R C)
    (hRIRC : R.ConsistentOn (fun I ↦ I ⊆ Set.range seller)) (hFull :
      C.SubstitutableOn (Covers seller (R (Set.range seller)))) :
    (uniformCompletion seller R C).Consistent :=
  (uniformCompletion_consistent_iff hHiring).mpr
    ⟨hRIRC, consistentOn_covers_of_substitutableOn_covers
      (fun _ hY ↦ hiring_eq_of_consistentOn_range hRIRC hHiring hY) hPair hFull⟩

/-! ## Agreement and stability -/

variable {D : ChoiceFunction X}

/-- At every profile of doctor rankings, every assignment stable under `C` is stable
under the same rule `D`. This definition alone imposes neither completion nor
substitutability on `D`. -/
def PreservesStabilityForAllProfiles (seller : X → S) (C D : ChoiceFunction X) : Prop :=
  ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
    ∀ A : Set X, (singleHospitalMarket seller C).Stable A → (singleHospitalMarket seller D).Stable A

/-- If a fixed substitutable completion preserves stability, the two rules have the
same stable assignments at every profile. Neither hospital rule needs IRC. -/
theorem PreservesStabilityForAllProfiles.stable_iff
    (h : PreservesStabilityForAllProfiles seller C D)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    [p : ∀ i, LinearOrder {x : X // seller x = i}] {A : Set X} :
    (singleHospitalMarket seller C).Stable A ↔ (singleHospitalMarket seller D).Stable A :=
  ⟨h p A, singleHospitalMarket_stable_of_substitutable_completion hComp hD⟩

/-- It suffices that on feasible covering menus the hospital hires every member of W.
Missing doctors could block together with one term apiece, so every stable assignment covers W. -/
theorem covers_of_stable [∀ i, LinearOrder {x : X // seller x = i}]
    (hCover : ∀ Y, Set.InjOn seller Y → Covers seller (R (Set.range seller)) Y →
      R (Set.range seller) ⊆ seller '' C Y)
    {A : Set X} (hA : (singleHospitalMarket seller C).Stable A) :
    Covers seller (R (Set.range seller)) A :=
  singleHospitalMarket_subset_image_of_stable seller (R.choose_subset _) hCover hA

private theorem stable_of_agree_on_covers [∀ i, LinearOrder {x : X // seller x = i}]
    (hCover : ∀ Y, Set.InjOn seller Y → Covers seller (R (Set.range seller)) Y →
      R (Set.range seller) ⊆ seller '' C Y)
    (hAgree : ∀ Y, Covers seller (R (Set.range seller)) Y → D Y = C Y)
    {A : Set X} (hA : (singleHospitalMarket seller C).Stable A) :
    (singleHospitalMarket seller D).Stable A := by
  have hFull := covers_of_stable hCover hA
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

/-- Suppose every feasible covering menu hires at least W under `C`.
If `D` agrees with `C` on all covering menus, the two rules have the same stable set.
No completion relation, substitutability, IRC or feasibility of choices is required. -/
theorem singleHospitalMarket_stable_iff_of_agree_on_covers
    [∀ i, LinearOrder {x : X // seller x = i}]
    (hCover : ∀ Y, Set.InjOn seller Y → Covers seller (R (Set.range seller)) Y →
      R (Set.range seller) ⊆ seller '' C Y)
    (hAgree : ∀ Y, Covers seller (R (Set.range seller)) Y → D Y = C Y) {A : Set X} :
    (singleHospitalMarket seller C).Stable A ↔ (singleHospitalMarket seller D).Stable A := by
  have hCover' (Y : Set X) (hf : Set.InjOn seller Y) (hY : Covers seller (R (Set.range seller)) Y) :
      R (Set.range seller) ⊆ seller '' D Y := by
    rw [hAgree Y hY]
    exact hCover Y hf hY
  exact ⟨stable_of_agree_on_covers hCover hAgree,
    stable_of_agree_on_covers hCover' (fun Y hY ↦ (hAgree Y hY).symm)⟩

/-- Under the staffing identity and staffing IRC, agreement on covering menus preserves
every original stable assignment at every doctor profile. -/
theorem preservesStabilityForAllProfiles_of_agree_on_covers
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent)
    (hAgree : ∀ Y, Covers seller (R (Set.range seller)) Y → D Y = C Y) :
    PreservesStabilityForAllProfiles seller C D := by
  intro p
  let _ := p
  exact fun _ ↦ stable_of_agree_on_covers (R := R)
    (fun Y _ hY ↦ ((hHiring Y).trans (hY.hiring_eq hRIRC)).ge) hAgree

/-- Under the staffing identity and staffing IRC, the canonical rule gives exactly
the original stable set at every profile, even when it fails substitutability. -/
theorem singleHospitalMarket_stable_uniformCompletion_iff
    [∀ i, LinearOrder {x : X // seller x = i}]
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y)) (hRIRC : R.Consistent) {Y : Set X} :
    (singleHospitalMarket seller (uniformCompletion seller R C)).Stable Y ↔
      (singleHospitalMarket seller C).Stable Y :=
  (singleHospitalMarket_stable_iff_of_agree_on_covers (R := R)
    (fun Z _ hZ ↦ ((hHiring Z).trans (hZ.hiring_eq hRIRC)).ge)
    (fun _ hZ ↦ uniformCompletion_eq_of_covers hZ)).symm

/-- Suppose a substitutable completion exists and staffing satisfies IRC on
sets of represented doctors. Under substitutability on covering menus, feasibility on pair
menus suffices for one substitutable IRC completion to reproduce the original
stable set at every profile. The hospital need not satisfy IRC. -/
theorem exists_uniform_completion_of_substitutableOn_covers
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hPair : FeasibleOnPairMenus seller R C)
    (hComp : C.SubstitutablyCompletable seller)
      (hRIRC : R.ConsistentOn (fun I ↦ I ⊆ Set.range seller))
    (hFull : C.SubstitutableOn (Covers seller (R (Set.range seller)))) :
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
        ∀ Y : Set X, (singleHospitalMarket seller C).Stable Y ↔
          (singleHospitalMarket seller D).Stable Y := by
  refine ⟨_, uniformCompletion_isCompletionOf hHiring,
    (uniformCompletion_substitutable_iff hHiring).mpr ⟨hComp, hFull⟩,
    uniformCompletion_consistent_of_substitutableOn_covers hHiring hPair hRIRC hFull, ?_⟩
  intro p
  let _ := p
  exact fun _ ↦ singleHospitalMarket_stable_iff_of_agree_on_covers (R := R)
    (fun _ _ hY ↦ (hiring_eq_of_consistentOn_range hRIRC hHiring hY).ge)
    (fun _ hY ↦ uniformCompletion_eq_of_covers hY)

/-! ## Necessity from stable outcomes alone

Fix covering menus `U ⊆ V` and a term `x ∈ C V ∩ U`. Rank `x` first, then the rest of `U`, then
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
theorem singleHospitalMarket_stable_choice_univ [∀ i, LinearOrder {x : X // seller x = i}]
    (hFeas : Set.InjOn seller (C Set.univ)) (hCIRC : C.Consistent) :
    (singleHospitalMarket seller C).Stable (C Set.univ) :=
  singleHospitalMarket_stable_of_fixed_interval seller hFeas (C.choose_subset Set.univ)
    (fun _ hkeep hsub ↦ hCIRC hkeep hsub)
    (fun _ _ ↦ Set.subset_univ _)

-- Each doctor involved in a block is already employed. Their proposed term is
-- at least as good as their incumbent and so belongs to the upper menu.
private theorem stable_choice_of_upper_menu [LinearOrder X]
    (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller))
    {Y : Set X} (hY : Covers seller (R (Set.range seller)) Y) (hFeas : Set.InjOn seller (C Y))
    (hFix : ∀ Z, C Y ⊆ Z → Z ⊆ Y → C Z = C Y)
    (hUpper : ∀ a ∈ Y, ∀ b, a ≤ b → b ∈ Y) :
    (singleHospitalMarket seller C).Stable (C Y) := by
  apply singleHospitalMarket_stable_of_fixed_interval seller hFeas (C.choose_subset Y) hFix
  intro Z hZ z hz
  have hFull : Covers seller (R (Set.range seller)) (C Y) := (hW Y hY).ge
  have hzC : z ∈ C (C Y ∪ Z) := hZ.2.2.1 () ⟨hz, rfl⟩
  have hi : seller z ∈ seller '' C Y := by
    rw [hW Y hY, ← hW (C Y ∪ Z) (hFull.mono Set.subset_union_left)]
    exact Set.mem_image_of_mem seller hzC
  obtain ⟨y, hy, hyz⟩ := hi
  have hzS := hZ.2.2.2 (seller z) (show z ∈ (singleHospitalMarket seller C).sellerSide
    (seller z) Z from ⟨hz, rfl⟩)
  obtain ⟨_, _, hmax⟩ := (mem_singleHospitalMarket_choiceS_iff seller C).mp hzS
  exact hUpper y (C.choose_subset Y hy) z (hmax y (Or.inl hy) hyz)

-- Combine the singleton test with the rankings induced by a common order of terms.
private theorem chosen_mem_of_ge [LinearOrder X]
    (hD : D.Substitutable) {P Y : Set X} (hP : (singleHospitalMarket seller D).Stable P)
    (hPY : P ⊆ Y) {z : X} (hz : z ∈ D Y)
    (hBest : ∀ t ∈ P, seller t = seller z → t ≤ z) : z ∈ P := by
  apply (singleHospitalMarket seller D).mem_of_stable_of_mem_choiceB hP () hD hPY hz
  refine (mem_singleHospitalMarket_choiceS_iff seller D).mpr ⟨Set.mem_insert _ _, rfl, ?_⟩
  intro t ht htz
  change t ≤ z
  rcases Set.mem_insert_iff.mp ht with rfl | ht
  · exact le_rfl
  · exact hBest t ht htz

/-- A term chosen alongside a stable assignment cannot improve on the doctor's incumbent
term. Otherwise it survives contraction to a singleton deviation and blocks. -/
private theorem chosen_le_incumbent [LinearOrder X] {D : ChoiceFunction X}
    (hD : D.Substitutable) {P Y : Set X} (hP : (singleHospitalMarket seller D).Stable P)
    (hPY : P ⊆ Y) {z w : X} (hz : z ∈ D Y) (hw : w ∈ P) (hs : seller z = seller w) :
    z ≤ w := by
  by_contra h
  have hInj : Set.InjOn seller P :=
    hP.manyToOneFeasible _ (singleHospitalMarket_sellersUnitDemand seller D)
  have hzP := chosen_mem_of_ge hD hP hPY hz (by
    intro t ht htz
    rw [hInj ht hw (htz.trans hs)]
    exact le_of_not_ge h)
  exact h (hInj hzP hw hs).le

/-- For each doctor profile there is a substitutable completion preserving all
original stable assignments at that profile. It may vary with the profile but must
work for all its stable assignments at once. IRC is not required of the completion.
The reverse inclusion follows from `singleHospitalMarket_stable_of_substitutable_completion`. -/
def HasProfilewisePreservingCompletion (seller : X → S) (C : ChoiceFunction X) : Prop :=
  ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      ∀ Y : Set X, (singleHospitalMarket seller C).Stable Y →
        (singleHospitalMarket seller D).Stable Y

/-- With exact hiring and feasible choices on covering menus, IRC on covering menus makes
profilewise preservation imply substitutability on covering menus. One profile makes the
choices from two nested covering menus stable at the same time. Staffing on partial
menus may depend on the contract terms. -/
theorem substitutableOn_covers_of_profilewise_preservation
    (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller))
    (hFeas : ∀ Y, Covers seller (R (Set.range seller)) Y → Set.InjOn seller (C Y))
    (hCIRC : C.ConsistentOn (Covers seller (R (Set.range seller))))
    (hPres : HasProfilewisePreservingCompletion seller C) :
    C.SubstitutableOn (Covers seller (R (Set.range seller))) := by
  intro U V hUV hU _ x hx
  obtain ⟨o, hUp, hVp, hTop⟩ := exists_nested_menu_order hUV hx.2
  let _ := o
  obtain ⟨D, hComp, hD, hKeep⟩ := hPres (fun i ↦
    inferInstanceAs (LinearOrder {z : X // seller z = i}))
  have hV := hU.mono hUV
  have hFix {T : Set X} (hT : Covers seller (R (Set.range seller)) T) (Z : Set X)
      (hkeep : C T ⊆ Z) (hsub : Z ⊆ T) : C Z = C T :=
    hCIRC ((show Covers seller (R (Set.range seller)) (C T) from (hW _ hT).ge).mono hkeep)
      hT hkeep hsub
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

/-- Under IRC on covering menus and feasibility on covering menus, profilewise preservation is
equivalent to existence of a substitutable completion together with substitutability
on covering menus. The hiring identity suffices without IRC or substitutability of `R`. -/
theorem profilewise_preservation_iff_completable_and_contraction
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Covers seller (R (Set.range seller)) Y → Set.InjOn seller (C Y))
    (hCIRC : C.ConsistentOn (Covers seller (R (Set.range seller)))) :
    HasProfilewisePreservingCompletion seller C ↔
      C.SubstitutablyCompletable seller ∧
        C.SubstitutableOn (Covers seller (R (Set.range seller))) := by
  constructor
  · intro h
    obtain ⟨o, -⟩ := exists_wellFoundedLT X
    let _ := o
    obtain ⟨D, hComp, hD, -⟩ := h (fun i ↦
      inferInstanceAs (LinearOrder {z : X // seller z = i}))
    exact ⟨⟨D, hComp, hD⟩, substitutableOn_covers_of_profilewise_preservation
      (fun _ hY ↦ hiring_eq_of_consistentOn_covers hCIRC hHiring hY) hFeas hCIRC h⟩
  · intro h p
    let _ := p
    refine ⟨_, uniformCompletion_isCompletionOf hHiring,
      (uniformCompletion_substitutable_iff hHiring).mpr h, ?_⟩
    exact fun _ ↦ stable_of_agree_on_covers (R := R)
      (fun _ _ hY ↦ (hiring_eq_of_consistentOn_covers hCIRC hHiring hY).ge)
      (fun _ hY ↦ uniformCompletion_eq_of_covers hY)

/-- Under IRC on covering menus and feasibility on covering menus, profilewise preservation
is equivalent to substitutability of the canonical rule. The latter condition
involves no doctor rankings. -/
theorem profilewise_preservation_iff_uniformCompletion_substitutable
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Covers seller (R (Set.range seller)) Y → Set.InjOn seller (C Y))
    (hCIRC : C.ConsistentOn (Covers seller (R (Set.range seller)))) :
    HasProfilewisePreservingCompletion seller C ↔
      (uniformCompletion seller R C).Substitutable :=
  (profilewise_preservation_iff_completable_and_contraction hHiring hFeas hCIRC).trans
    (uniformCompletion_substitutable_iff hHiring).symm

/-- With substitutable staffing, IRC on covering menus and feasibility on covering menus,
substitutability on covering menus characterizes profilewise preservation. Substitutable staffing
already guarantees the existence of a substitutable completion. -/
theorem substitutableOn_covers_iff_profilewise_preservation
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Covers seller (R (Set.range seller)) Y → Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hCIRC : C.ConsistentOn (Covers seller (R (Set.range seller)))) :
    C.SubstitutableOn (Covers seller (R (Set.range seller))) ↔
      HasProfilewisePreservingCompletion seller C := by
  rw [profilewise_preservation_iff_completable_and_contraction
    hHiring hFeas hCIRC]
  exact ⟨fun h ↦ ⟨⟨_, uniformCompletion_isCompletionOf hHiring,
    uniformCompletion_substitutable hHiring hRSub h⟩, h⟩, And.right⟩

/-- Under IRC on covering menus and feasibility on covering menus, profilewise preservation
can be implemented by a single substitutable IRC completion exactly when staffing
also satisfies IRC on sets of represented doctors. The conclusion is equality of
the stable sets at every profile. -/
theorem uniform_preservation_with_irc_iff
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Covers seller (R (Set.range seller)) Y → Set.InjOn seller (C Y))
    (hCIRC : C.ConsistentOn (Covers seller (R (Set.range seller)))) :
    (∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
        ∀ Y : Set X, (singleHospitalMarket seller C).Stable Y ↔
          (singleHospitalMarket seller D).Stable Y) ↔
      HasProfilewisePreservingCompletion seller C ∧
        R.ConsistentOn (fun I ↦ I ⊆ Set.range seller) := by
  constructor
  · rintro ⟨D, hComp, hSub, hIRC, hAll⟩
    refine ⟨?_, consistentOn_range_of_completion hHiring hComp hIRC⟩
    exact fun p ↦ ⟨D, hComp, hSub, fun Y ↦ (hAll p Y).mp⟩
  · rintro ⟨hPres, hR⟩
    obtain ⟨hComp, hFull⟩ :=
      (profilewise_preservation_iff_completable_and_contraction hHiring hFeas hCIRC).mp hPres
    exact exists_uniform_completion_of_substitutableOn_covers hHiring
      (feasibleOnPairMenus_of_covers hFeas) hComp hR hFull

/-- Under the staffing identity, hospital IRC and feasibility on covering menus,
profilewise preservation is equivalent to the existence of one substitutable IRC
completion giving exactly the original stable set at every profile. -/
theorem profilewise_preservation_iff_uniform_preservation
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Covers seller (R (Set.range seller)) Y → Set.InjOn seller (C Y))
    (hCIRC : C.Consistent) :
    HasProfilewisePreservingCompletion seller C ↔
      ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
        ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
          ∀ Y : Set X, (singleHospitalMarket seller C).Stable Y ↔
            (singleHospitalMarket seller D).Stable Y := by
  rw [uniform_preservation_with_irc_iff hHiring hFeas
    (hCIRC.onDomain (Covers seller (R (Set.range seller))))]
  exact ⟨fun h ↦ ⟨h, hiring_consistentOn_range hHiring hCIRC⟩, And.left⟩

/-! ## The greatest uniformly preserving completion

Hold `D` fixed while varying the rankings. On a covering menu a substitutable
completion can choose only doctors in W. To see this, keep the chosen term
and one offer per other represented doctor. On this feasible menu the completion
must agree with the hospital.

If `D` chooses two terms of one doctor on a covering menu, keep both terms and one
offer per other doctor in W. Both terms stay chosen by substitutability.
On this pair menu the original hospital rejects
exactly one offer. Rank it first and put all offers on this menu above the rest.
The hospital's choice is stable because it still rejects that offer if proposed
alone against the assignment. Under `D` it would block. This argument uses no
hospital IRC and is available for every pair menu because `D` is fixed.
-/

/-- Every term chosen by a substitutable completion belongs to a doctor selected
by `R` on that menu. This gives inclusion of the hired sets. The proof retains the
tested term and restricts the menu to one offer per represented doctor. -/
theorem mem_chosenDoctors_of_mem_substitutable_completion
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    {Y : Set X} {x : X} (hx : x ∈ D Y) : seller x ∈ R (seller '' Y) := by
  exact (substituteEnvelope_le_allTermsOfChosenDoctors hHiring Y
    (hComp.le_substituteEnvelope hD Y hx)).2

-- A fixed rule cannot retain a rejected term if the original choice is unchanged
-- throughout the interval between that choice and the menu.
private theorem subset_of_preserves_of_fixed
    (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller))
    (hD : D.Substitutable) (h : PreservesStabilityForAllProfiles seller C D)
    {Y : Set X} (hY : Covers seller (R (Set.range seller)) Y) (hFeas : Set.InjOn seller (C Y))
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
    (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller))
    {T : Set X} (hT : Covers seller (R (Set.range seller)) T) (hf : Set.InjOn seller (C T))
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
  have hFull : Covers seller (R (Set.range seller)) Z :=
    (show Covers seller (R (Set.range seller)) (C T) from (hW T hT).ge).mono hCZ
  exact (hf.image_eq_image_iff ((C.choose_subset Z).trans hZ) Set.Subset.rfl).mp
    ((hW Z hFull).trans (hW T hT).symm)

-- Both preservation and the canonical upper bound force inclusion on
-- these small menus. Substitutability then rules out a double hire on any covering menu.
private theorem feasible_of_pair_subset
    (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller))
    (hFeas : FeasibleOnPairMenus seller R C)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    (h : ∀ T, Covers seller (R (Set.range seller)) T → Set.InjOn seller (C T) →
      (∀ Z, C T ⊆ Z → Z ⊆ T → C Z = C T) → D T ⊆ C T)
    (Y : Set X) (hY : Covers seller (R (Set.range seller)) Y) : Set.InjOn seller (D Y) := by
  have hFull : D.SubstitutableOn (Covers seller (R (Set.range seller))) :=
    hD.onDomain _
  refine feasible_of_substitutableOn_covers hFull ?_ ?_ Y hY
  · rintro U hU _ ⟨x, hx, rfl⟩
    exact mem_of_mem_substituteEnvelope (hComp.le_substituteEnvelope hD U hx)
      (fun T hT ↦ hW T (hU.trans hT.ge))
  intro x y B hne hxy hxW hB he
  have other {b : X} (hb : b ∈ B) : seller b ≠ seller x := by
    have hmem := Set.mem_image_of_mem seller hb
    rw [he] at hmem
    exact hmem.2
  let T := insert x (insert y B)
  have hT : Covers seller (R (Set.range seller)) T := covers_pair y he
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
equivalent to agreement on covering menus. Covering menus must hire exactly W,
but feasibility of the original choices is tested only on pair menus.
The hospital's hiring decisions on partial menus are unrestricted. -/
theorem preservesStabilityForAllProfiles_iff_agree_of_pairMenus
    (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller))
    (hFeas : FeasibleOnPairMenus seller R C)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesStabilityForAllProfiles seller C D ↔
      ∀ Y, Covers seller (R (Set.range seller)) Y → D Y = C Y := by
  constructor
  · intro h Y hY
    exact hComp.eq_of_injOn (feasible_of_pair_subset hW hFeas hComp hD
      (fun _ hT hf hFix ↦ subset_of_preserves_of_fixed hW hD h hT hf hFix) Y hY)
  · intro h p
    let _ := p
    exact fun _ ↦ stable_of_agree_on_covers (R := R) (fun Y _ hY ↦ (hW Y hY).ge) h

/-- With exact hiring on covering menus and feasibility on pair menus, a fixed
preserving substitutable completion forces both covering-menu assumptions of
the profilewise theorem. Substitutability rules out a double hire, and
agreement passes this conclusion and contraction to the original hospital.
No staffing identity on partial menus is required. -/
theorem feasible_and_consistentOn_covers_of_uniform_preservation
    (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller))
    (hFeas : FeasibleOnPairMenus seller R C)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    (hPres : PreservesStabilityForAllProfiles seller C D) :
    (∀ Y, Covers seller (R (Set.range seller)) Y → Set.InjOn seller (C Y)) ∧
      C.ConsistentOn (Covers seller (R (Set.range seller))) := by
  have hAgree := (preservesStabilityForAllProfiles_iff_agree_of_pairMenus hW hFeas hComp hD).mp
    hPres
  have hFull := substitutableOn_covers_of_agreeing_substitutable hD hAgree
  exact ⟨feasible_of_substitutableOn_covers hFull (fun Y hY ↦ (hW Y hY).le) hFeas,
    consistentOn_covers_of_substitutableOn_covers hW hFeas hFull⟩

/-- Under pair-menu feasibility alone, a uniformly preserving substitutable
completion can be required to satisfy IRC exactly when staffing satisfies IRC
on the range. Staffing IRC fixes the hired set on covering menus. The given
uniform witness then forces agreement and hence contraction there. -/
theorem uniform_preservation_with_irc_iff_of_pairMenus
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : FeasibleOnPairMenus seller R C) :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      PreservesStabilityForAllProfiles seller C D) ↔
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesStabilityForAllProfiles seller C D) ∧
      R.ConsistentOn (fun I ↦ I ⊆ Set.range seller) := by
  constructor
  · rintro ⟨D, hComp, hD, hIRC, hPres⟩
    exact ⟨⟨D, hComp, hD, hPres⟩, consistentOn_range_of_completion hHiring hComp hIRC⟩
  · rintro ⟨⟨D, hComp, hD, hPres⟩, hR⟩
    have hAgree := (preservesStabilityForAllProfiles_iff_agree_of_pairMenus
      (fun _ hY ↦ hiring_eq_of_consistentOn_range hR hHiring hY) hFeas hComp hD).mp hPres
    obtain ⟨E, he, hs, hi, hAll⟩ := exists_uniform_completion_of_substitutableOn_covers
      hHiring hFeas ⟨D, hComp, hD⟩ hR (substitutableOn_covers_of_agreeing_substitutable hD hAgree)
    exact ⟨E, he, hs, hi, fun p Y ↦ (hAll p Y).mp⟩

/-- Assume staffing IRC and feasibility of hospital choices on covering menus. A fixed
substitutable completion preserves all original stable assignments at every profile
exactly when it agrees with `C` on every covering menu. Neither hospital rule needs IRC. -/
theorem preservesStabilityForAllProfiles_iff_agree_on_covers
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Covers seller (R (Set.range seller)) Y → Set.InjOn seller (C Y))
    (hRIRC : R.Consistent)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesStabilityForAllProfiles seller C D ↔
      ∀ Y, Covers seller (R (Set.range seller)) Y → D Y = C Y :=
  preservesStabilityForAllProfiles_iff_agree_of_pairMenus
    (fun Y hY ↦ (hHiring Y).trans (hY.hiring_eq hRIRC))
    (feasibleOnPairMenus_of_covers hFeas) hComp hD

private theorem le_uniformCompletion_of_agree
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    (h : ∀ Y, Covers seller (R (Set.range seller)) Y → D Y = C Y) :
    D ≤ uniformCompletion seller R C := by
  classical
  intro Y x hx
  by_cases hY : Covers seller (R (Set.range seller)) Y
  · rw [uniformCompletion_eq_of_covers hY, ← h Y hY]
    exact hx
  rw [uniformCompletion_eq_of_not_covers hY]
  exact ⟨D.choose_subset Y hx,
    mem_chosenDoctors_of_mem_substitutable_completion hHiring hComp hD hx⟩

/-- A substitutable completion lies below the canonical rule on every menu exactly
when it agrees with `C` on covering menus. Covering-menu feasibility forces agreement there,
and the bound on partial menus follows from staffing. No IRC is needed. -/
theorem le_uniformCompletion_iff_agree_on_covers
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Covers seller (R (Set.range seller)) Y → Set.InjOn seller (C Y))
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    D ≤ uniformCompletion seller R C ↔
      ∀ Y, Covers seller (R (Set.range seller)) Y → D Y = C Y := by
  constructor
  · intro h Y hY
    have hSub := h Y
    rw [uniformCompletion_eq_of_covers hY] at hSub
    exact hComp.eq_of_injOn ((hFeas Y hY).mono hSub)
  · exact le_uniformCompletion_of_agree hHiring hComp hD

/-- Under exact staffing on covering menus, the pointwise bound also characterizes
agreement when feasibility is known only on pair menus. -/
theorem le_uniformCompletion_iff_agree_of_pairMenus
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller))
    (hFeas : FeasibleOnPairMenus seller R C)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    D ≤ uniformCompletion seller R C ↔
      ∀ Y, Covers seller (R (Set.range seller)) Y → D Y = C Y := by
  refine ⟨fun h Y hY ↦ hComp.eq_of_injOn
    (feasible_of_pair_subset hW hFeas hComp hD ?_ Y hY),
    le_uniformCompletion_of_agree hHiring hComp hD⟩
  intro T hT _ _
  have hSub := h T
  rwa [uniformCompletion_eq_of_covers hT] at hSub

/-- With exact staffing on covering menus, pair-menu feasibility suffices to
test a fixed substitutable completion by pointwise comparison to the canonical rule. -/
theorem preservesStabilityForAllProfiles_iff_le_of_pairMenus
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller))
    (hFeas : FeasibleOnPairMenus seller R C)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesStabilityForAllProfiles seller C D ↔ D ≤ uniformCompletion seller R C :=
  (preservesStabilityForAllProfiles_iff_agree_of_pairMenus hW hFeas hComp hD).trans
    (le_uniformCompletion_iff_agree_of_pairMenus hHiring hW hFeas hComp hD).symm

/-- Under staffing IRC and feasibility on covering menus, a fixed substitutable completion
preserves stability at every profile exactly when each of its choices is contained in
the corresponding choice of `uniformCompletion`. -/
theorem preservesStabilityForAllProfiles_iff_le_uniformCompletion
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Covers seller (R (Set.range seller)) Y → Set.InjOn seller (C Y))
    (hRIRC : R.Consistent)
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    PreservesStabilityForAllProfiles seller C D ↔ D ≤ uniformCompletion seller R C :=
  (preservesStabilityForAllProfiles_iff_agree_on_covers hHiring hFeas hRIRC hComp hD).trans
    (le_uniformCompletion_iff_agree_on_covers hHiring hFeas hComp hD).symm

/-- If covering menus hire exactly W and the pair-menu test holds,
substitutability makes the canonical completion the greatest uniformly
preserving substitutable completion. No IRC assumption is needed. -/
theorem isGreatest_uniformCompletion_of_substitutable
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller))
    (hFeas : FeasibleOnPairMenus seller R C)
    (hSub : (uniformCompletion seller R C).Substitutable) :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesStabilityForAllProfiles seller C D} (uniformCompletion seller R C) := by
  refine ⟨⟨uniformCompletion_isCompletionOf hHiring, hSub, ?_⟩, ?_⟩
  · intro p
    let _ := p
    exact fun _ ↦ stable_of_agree_on_covers (R := R) (fun Y _ hY ↦ (hW Y hY).ge)
      (fun _ hY ↦ uniformCompletion_eq_of_covers hY)
  · rintro D ⟨hComp, hD, hPres⟩
    exact (preservesStabilityForAllProfiles_iff_le_of_pairMenus hHiring hW hFeas hComp hD).mp hPres

/-- A single substitutable completion works for all profiles exactly when
the canonical rule is substitutable. This fixed-rule characterization uses
exact staffing on covering menus and feasibility only on pair menus. -/
theorem uniform_preservation_iff_uniformCompletion_substitutable
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hW : ∀ Y, Covers seller (R (Set.range seller)) Y → seller '' C Y = R (Set.range seller))
    (hFeas : FeasibleOnPairMenus seller R C) :
    (∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesStabilityForAllProfiles seller C D) ↔
      (uniformCompletion seller R C).Substitutable := by
  constructor
  · rintro ⟨D, hComp, hD, hPres⟩
    have hAgree := (preservesStabilityForAllProfiles_iff_agree_of_pairMenus hW hFeas hComp hD).mp
      hPres
    exact (uniformCompletion_substitutable_iff hHiring).mpr
      ⟨⟨D, hComp, hD⟩, substitutableOn_covers_of_agreeing_substitutable hD hAgree⟩
  · intro h
    exact ⟨_, (isGreatest_uniformCompletion_of_substitutable hHiring hW hFeas h).1⟩

/-- Under IRC on covering menus and feasibility on covering menus, a substitutable
completion can be chosen separately at each profile if and only if a single
one works for all profiles. There is no staffing IRC assumption. -/
theorem profilewise_preservation_iff_uniform_of_consistentOn_covers
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Covers seller (R (Set.range seller)) Y → Set.InjOn seller (C Y))
    (hCIRC : C.ConsistentOn (Covers seller (R (Set.range seller)))) :
    HasProfilewisePreservingCompletion seller C ↔
      ∃ D, C.IsCompletionOf seller D ∧ D.Substitutable ∧
        PreservesStabilityForAllProfiles seller C D :=
  (profilewise_preservation_iff_uniformCompletion_substitutable hHiring hFeas hCIRC).trans
    (uniform_preservation_iff_uniformCompletion_substitutable hHiring
      (fun _ hY ↦ hiring_eq_of_consistentOn_covers hCIRC hHiring hY)
        (feasibleOnPairMenus_of_covers hFeas)).symm

/-- With substitutable IRC staffing, pair-menu feasibility and substitutability on covering menus,
the canonical rule is greatest by pointwise inclusion among substitutable completions
preserving stability at every profile. Competitors need not satisfy IRC. For IRC of
the canonical rule see `uniformCompletion_consistent_of_substitutableOn_covers`. -/
theorem isGreatest_uniformCompletion
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hPair : FeasibleOnPairMenus seller R C)
    (hRSub : R.Substitutable) (hRIRC : R.Consistent)
    (hFull : C.SubstitutableOn (Covers seller (R (Set.range seller)))) :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesStabilityForAllProfiles seller C D} (uniformCompletion seller R C) :=
  isGreatest_uniformCompletion_of_substitutable hHiring
    (fun Y hY ↦ (hHiring Y).trans (hY.hiring_eq hRIRC)) hPair
    (uniformCompletion_substitutable hHiring hRSub hFull)

/-- Under IRC on covering menus and feasibility on covering menus, profilewise preservation holds
exactly when the canonical rule is greatest among uniformly preserving substitutable
completions. Greatestness includes membership and compares choices by inclusion on
every menu. No separate staffing axioms are needed. -/
theorem isGreatest_uniformCompletion_iff_profilewise_preservation
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, Covers seller (R (Set.range seller)) Y → Set.InjOn seller (C Y))
    (hCIRC : C.ConsistentOn (Covers seller (R (Set.range seller)))) :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesStabilityForAllProfiles seller C D} (uniformCompletion seller R C) ↔
        HasProfilewisePreservingCompletion seller C := by
  constructor
  · rintro ⟨⟨hComp, hSub, hPres⟩, -⟩ p
    exact ⟨_, hComp, hSub, hPres p⟩
  · intro h
    exact isGreatest_uniformCompletion_of_substitutable hHiring
      (fun _ hY ↦ hiring_eq_of_consistentOn_covers hCIRC hHiring hY)
        (feasibleOnPairMenus_of_covers hFeas)
      ((profilewise_preservation_iff_uniformCompletion_substitutable
        hHiring hFeas hCIRC).mp h)

end MathEconLib.Matching
