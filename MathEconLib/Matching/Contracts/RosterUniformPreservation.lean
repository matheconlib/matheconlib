/-
Copyright (c) 2026 Scott Duke Kominers, MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers, MathEconLib contributors
-/
module

public import MathEconLib.Matching.Contracts.RosterStability

import Mathlib.Data.Set.Function
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Uniform preservation under term-independent staffing

The hospital sees a menu of contracts. The staffing rule `R` selects doctors using only
the set of doctors represented on that menu. The hospital rule `C` chooses their terms.
Writing `seller` for the map from contracts to doctors, the staffing identity is
`seller '' C Y = R (seller '' Y)` on each menu `Y`.
The final roster is `R (Set.range seller)`, the doctors hired when all contracts are
available. A menu is **full** if it offers at least one term to each of these doctors.
It may also contain other doctors' offers.

Each doctor ranks their own terms strictly and prefers every term to unemployment.
Contract sets may be infinite. A doctor chooses the greatest available own term if one
exists and chooses nothing otherwise. We never assume that every menu has a greatest term.

A choice is feasible if it contains at most one term per doctor. A completion `D` must
agree with `C` whenever `D` makes a feasible choice. Substitutability means that a chosen
term survives any reduction of the menu that retains it. Irrelevance of rejected
contracts (IRC) means that removing rejected terms leaves the choice unchanged.

Assume `C` satisfies IRC and makes feasible choices on full menus. The following
conditions are equivalent.

* At each profile of doctor rankings, some substitutable completion preserves all
  original stable assignments. It may depend on the profile and need not satisfy IRC.
* One substitutable IRC completion gives exactly the original stable set at every profile.
* A substitutable completion exists and `C` satisfies `FullRosterContraction`. Each term
  chosen on a full menu stays chosen on every smaller full menu that contains it.
* `uniformRosterCompletion` is greatest by pointwise inclusion among substitutable
  completions preserving all original stable assignments at every profile.

A substitutable completion cannot add stable assignments. Thus preservation in the first
condition already gives equality. To deduce contraction from profilewise preservation,
we make the choices on two nested menus stable under a single profile and test the
completed choice on their union.

Existence of a substitutable completion alone is equivalent to substitutability of `R`
on subsets of `Set.range seller`. Under the assumptions above, full-roster contraction
is equivalent to `OwnTermsDetermineChoice`, the requirement that on full menus the term
chosen for a doctor depend only on that doctor's offers. Neither equivalence requires
separate staffing axioms.

The canonical rule `uniformRosterCompletion` keeps `C` on full menus and takes every
offer of each selected doctor elsewhere. Hospital IRC implies staffing IRC on subsets
of `Set.range seller`. Under staffing IRC, any missing final-roster doctors can
block together. Every stable assignment is therefore full, as is every menu used to
test a block against it. This explains why the canonical rule preserves stable sets
even when it fails substitutability.

For a fixed substitutable completion, staffing IRC and feasibility of `C` on full menus
suffice to characterize preservation at every profile. It is equivalent both to agreement
with `C` on full menus and to lying below the canonical rule on every menu. This test
requires no hospital IRC. The example in `MathEconLibExamples.Matching.RosterPreservationCycle`
shows what can fail without hospital IRC when the completion may depend on the profile.

The fixed-profile stable-set result is in `RosterStableSets`. These results are part of
ongoing work on substitute completions and stable outcomes. The characterization with
explicit agreement on full menus was suggested by Svyable in the review of PR #358.
-/

@[expose] public section

namespace MathEconLib.Matching

open MathEconLib.Choice

variable {X S : Type*} {seller : X → S} {R : ChoiceFunction S} {C : ChoiceFunction X}

/-- A full menu offers at least one term for every doctor selected from `Set.range seller`.
It may contain other doctors' terms. If the final roster is empty, every menu is full. -/
def RepresentsFinalRoster (seller : X → S) (R : ChoiceFunction S) (Y : Set X) : Prop :=
  R (Set.range seller) ⊆ seller '' Y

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

/-- Under the staffing identity, hospital IRC implies staffing IRC on subsets of
`Set.range seller`. Doctors without contracts never enter this comparison. -/
theorem roster_consistent_on_range
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) (hCIRC : C.Consistent)
    {I J : Set S} (hRI : R J ⊆ I) (hIJ : I ⊆ J) (hJ : J ⊆ Set.range seller) :
    R I = R J := by
  have project {K : Set S} (hK : K ⊆ Set.range seller) :
      seller '' C (seller ⁻¹' K) = R K := by
    rw [hRoster, Set.image_preimage_eq_of_subset hK]
  have hKeep : C (seller ⁻¹' J) ⊆ seller ⁻¹' I := by
    intro x hx
    exact hRI (project hJ ▸ Set.mem_image_of_mem seller hx)
  rw [← project (hIJ.trans hJ), ← project hJ, hCIRC hKeep (Set.preimage_mono hIJ)]

private theorem image_of_full (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hCIRC : C.Consistent) {Y : Set X} (hY : RepresentsFinalRoster seller R Y) :
    seller '' C Y = R (Set.range seller) :=
  (hRoster Y).trans (roster_consistent_on_range hRoster hCIRC hY
    (Set.image_subset_range seller Y) Set.Subset.rfl)

/-- A substitutable completion exists exactly when staffing is substitutable on subsets
of `Set.range seller`. For necessity, use menus with one offer per doctor. For sufficiency,
take every offered term of each selected doctor. This needs no IRC. -/
theorem substitutablyCompletable_iff_roster_contraction
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y)) :
    C.SubstitutablyCompletable seller ↔
      ∀ ⦃I J : Set S⦄, I ⊆ J → J ⊆ Set.range seller → R J ∩ I ⊆ R I := by
  constructor
  · rintro ⟨D, hComp, hD⟩ I J hIJ hJ i ⟨hi, hiI⟩
    have hSurj : Set.SurjOn seller Set.univ J := by
      change J ⊆ seller '' Set.univ
      rw [Set.image_univ]
      exact hJ
    obtain ⟨V, -, hV, he⟩ := hSurj.exists_subset_injOn_image_eq
    let U := V ∩ seller ⁻¹' I
    have hu : seller '' U = I := by
      unfold U
      rw [Set.image_inter_preimage, he, Set.inter_eq_right.mpr hIJ]
    have hv : seller '' D V = R J := by
      rw [hComp.eq_of_injOn_menu hV, hRoster, he]
    obtain ⟨x, hx, rfl⟩ : i ∈ seller '' D V := hv.symm ▸ hi
    have hUV : U ⊆ V := Set.inter_subset_left
    have hxU := hD.mem_of_subset hUV hx ⟨D.choose_subset V hx, hiI⟩
    rw [← hu, ← hRoster, ← hComp.eq_of_injOn_menu (hV.mono hUV)]
    exact Set.mem_image_of_mem seller hxU
  · intro hR
    refine ⟨allRosterTerms seller R, allRosterTerms_isCompletionOf seller hRoster,
      ChoiceFunction.substitutable_iff_chernoff.mpr ?_⟩
    intro U V hUV x hx
    exact ⟨hx.2, hR (Set.image_mono hUV) (Set.image_subset_range seller V)
      ⟨hx.1.2, Set.mem_image_of_mem seller hx.2⟩⟩

/-- If a doctor is hired on two full menus offering that doctor the same terms, any
terms chosen for that doctor must coincide. Taking the two menus equal also rules out
choosing multiple terms of one doctor on a full menu. -/
def OwnTermsDetermineChoice (seller : X → S) (R : ChoiceFunction S)
    (C : ChoiceFunction X) : Prop :=
  ∀ ⦃U V : Set X⦄, RepresentsFinalRoster seller R U → RepresentsFinalRoster seller R V →
    ∀ ⦃x y : X⦄, x ∈ C U → y ∈ C V → seller x = seller y →
      {z ∈ U | seller z = seller x} = {z ∈ V | seller z = seller x} → x = y

/-- Under the staffing identity, hospital IRC and feasibility on full menus,
full-roster contraction is equivalent to independence of other doctors' offers on
full menus. The staffing rule need not be substitutable. -/
theorem fullRosterContraction_iff_ownTermsDetermineChoice
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hCIRC : C.Consistent) :
    FullRosterContraction seller R C ↔ OwnTermsDetermineChoice seller R C := by
  have hImage (Y : Set X) (hY : RepresentsFinalRoster seller R Y) :
      seller '' C Y = R (Set.range seller) := image_of_full hRoster hCIRC hY
  constructor
  · intro h U V hU hV x y hx hy hxy hOwn
    have hUnion := hU.mono (Set.subset_union_left (s := U) (t := V))
    have hxW : seller x ∈ R (Set.range seller) :=
      hImage _ hU ▸ Set.mem_image_of_mem seller hx
    have hxUnion : seller x ∈ seller '' C (U ∪ V) := (hImage _ hUnion).symm ▸ hxW
    obtain ⟨z, hz, hzx⟩ := hxUnion
    have hzMem := C.choose_subset _ hz
    have hzBoth : z ∈ U ∩ V := by
      rcases hzMem with hzU | hzV
      · have hzu : z ∈ {z ∈ U | seller z = seller x} := ⟨hzU, hzx⟩
        have hzv : z ∈ {z ∈ V | seller z = seller x} := hOwn ▸ hzu
        exact ⟨hzU, hzv.1⟩
      · have hzv : z ∈ {z ∈ V | seller z = seller x} := ⟨hzV, hzx⟩
        have hzu : z ∈ {z ∈ U | seller z = seller x} := hOwn.symm ▸ hzv
        exact ⟨hzu.1, hzV⟩
    have hzU := h Set.subset_union_left hU ⟨hz, hzBoth.1⟩
    have hzV := h Set.subset_union_right hV ⟨hz, hzBoth.2⟩
    exact (hFeas U hU hzU hx hzx).symm.trans (hFeas V hV hzV hy (hzx.trans hxy))
  · intro h U V hUV hU x hx
    have hV := hU.mono hUV
    have hi : seller x ∈ seller '' C U := by
      rw [hImage _ hU, ← hImage _ hV]
      exact Set.mem_image_of_mem seller hx.1
    obtain ⟨y, hy, hyx⟩ := hi
    -- Adding the choice from V keeps the same offers for the doctor of x.
    have hT := hU.mono (Set.subset_union_left (t := C V))
    have he : C (U ∪ C V) = C V :=
      hCIRC Set.subset_union_right (Set.union_subset hUV (C.choose_subset V))
    have hxT : x ∈ C (U ∪ C V) := he.symm ▸ hx.1
    have hOwn : {z ∈ U ∪ C V | seller z = seller x} = {z ∈ U | seller z = seller x} := by
      ext z
      exact ⟨fun hz ↦ ⟨hz.1.elim id (fun hzV ↦ (hFeas V hV hzV hx.1 hz.2).symm ▸ hx.2),
        hz.2⟩, fun hz ↦ ⟨Or.inl hz.1, hz.2⟩⟩
    exact (h hT hU hxT hy hyx.symm hOwn).symm ▸ hy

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

-- Deleting rejected terms preserves the hired doctors and the branch of the construction.
private theorem consistent_of_full_and_partial
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hR : ∀ ⦃I J : Set S⦄, R J ⊆ I → I ⊆ J → J ⊆ Set.range seller → R I = R J)
    (hC : ∀ ⦃U V : Set X⦄, RepresentsFinalRoster seller R U → C V ⊆ U → U ⊆ V →
      C U = C V) : (uniformRosterCompletion seller R C).Consistent := by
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
  consistent_of_full_and_partial hRoster
    (fun ⦃_ _⦄ ↦ roster_consistent_on_range hRoster hCIRC)
    (fun ⦃_ _⦄ _ hkeep hUV ↦ hCIRC hkeep hUV)

/-- With staffing IRC and feasibility of hospital choices on full menus, full-roster
contraction implies IRC of the canonical completion. On full menus the nested choices
hire exactly the same doctors, so feasibility forces equality. -/
theorem uniformRosterCompletion_consistent_of_fullRosterContraction
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hRIRC : R.Consistent) (hFull : FullRosterContraction seller R C) :
    (uniformRosterCompletion seller R C).Consistent := by
  refine consistent_of_full_and_partial hRoster
    (fun ⦃_ _⦄ hkeep hIJ _ ↦ hRIRC hkeep hIJ) ?_
  intro U V hU hKeep hUV
  have hSub : C V ⊆ C U := fun _ hx ↦ hFull hUV hU ⟨hx, hKeep hx⟩
  apply ((hFeas U hU).image_eq_image_iff Set.Subset.rfl hSub).mp
  rw [hRoster, hRoster, hU.roster_eq hRIRC, (hU.mono hUV).roster_eq hRIRC]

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

/-- Suppose staffing is substitutable and satisfies IRC, and `C` is feasible on
full menus. Under full-roster contraction one substitutable IRC completion reproduces
the original stable set at every doctor profile. The original hospital need not satisfy IRC. -/
theorem exists_uniform_completion_of_fullRosterContraction
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent)
    (hFull : FullRosterContraction seller R C) :
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      ∀ p : ∀ i, LinearOrder {x : X // seller x = i}, letI := p
        ∀ Y : Set X, (rosterMarket seller C).Stable Y ↔ (rosterMarket seller D).Stable Y := by
  refine ⟨_, uniformRosterCompletion_isCompletionOf hRoster,
    uniformRosterCompletion_substitutable hRoster hRSub hFull,
    uniformRosterCompletion_consistent_of_fullRosterContraction hRoster hFeas hRIRC hFull, ?_⟩
  intro p
  let _ := p
  exact fun _ ↦ (rosterMarket_stable_uniformRosterCompletion_iff hRoster hRIRC).symm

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

-- Only the interval between the chosen set and its menu matters once all
-- potential blocking sets are known to stay in that menu.
private theorem stable_choice_of_blocks_subset [∀ i, LinearOrder {x : X // seller x = i}]
    {Y : Set X} (hFeas : Set.InjOn seller (C Y))
    (hFix : ∀ Z, C Y ⊆ Z → Z ⊆ Y → C Z = C Y)
    (hBlocks : ∀ Z, (rosterMarket seller C).Blocks (C Y) Z → Z ⊆ Y) :
    (rosterMarket seller C).Stable (C Y) := by
  refine ⟨(rosterMarket_indRational_iff_of_feasible seller C hFeas).mpr
    (hFix _ Set.Subset.rfl (C.choose_subset Y)), ?_⟩
  intro Z hZ
  obtain ⟨z, hz⟩ := hZ.1
  have hzC : z ∈ C (C Y ∪ Z) := hZ.2.2.1 () ⟨hz, rfl⟩
  rw [hFix _ Set.subset_union_left (Set.union_subset (C.choose_subset Y) (hBlocks Z hZ))] at hzC
  exact Set.disjoint_left.mp hZ.2.1 hz hzC

/-- If the hospital satisfies IRC and chooses at most one term per doctor from the
grand menu, that choice is stable at every profile. Doctors need not have favorite terms
and no staffing identity is required. -/
theorem rosterMarket_stable_choice_univ [∀ i, LinearOrder {x : X // seller x = i}]
    (hFeas : Set.InjOn seller (C Set.univ)) (hCIRC : C.Consistent) :
    (rosterMarket seller C).Stable (C Set.univ) :=
  stable_choice_of_blocks_subset hFeas (fun _ hkeep hsub ↦ hCIRC hkeep hsub)
    (fun _ _ ↦ Set.subset_univ _)

-- Each doctor involved in a block is already employed. Their proposed term is
-- at least as good as their incumbent and so belongs to the upper menu.
private theorem stable_choice_of_upper_menu [LinearOrder X]
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    {Y : Set X} (hY : RepresentsFinalRoster seller R Y) (hFeas : Set.InjOn seller (C Y))
    (hFix : ∀ Z, C Y ⊆ Z → Z ⊆ Y → C Z = C Y)
    (hUpper : ∀ a ∈ Y, ∀ b, a ≤ b → b ∈ Y) :
    (rosterMarket seller C).Stable (C Y) := by
  apply stable_choice_of_blocks_subset hFeas hFix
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

/-- Under the staffing identity, hospital IRC and feasibility on full menus,
profilewise preservation forces full-roster contraction. A single profile makes the
choices from two nested full menus stable at the same time. -/
theorem fullRosterContraction_of_profilewise_preservation
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hCIRC : C.Consistent)
    (hPres : HasProfilewiseRosterPreservation seller C) :
    FullRosterContraction seller R C := by
  intro U V hUV hU x hx
  obtain ⟨o, hUp, hVp, hTop⟩ := exists_nested_menu_order hUV hx.2
  let _ := o
  obtain ⟨D, hComp, hD, hKeep⟩ := hPres (fun i ↦
    inferInstanceAs (LinearOrder {z : X // seller z = i}))
  have hW (Y : Set X) (hY : RepresentsFinalRoster seller R Y) :
      seller '' C Y = R (Set.range seller) := image_of_full hRoster hCIRC hY
  have hV := hU.mono hUV
  have hA := hKeep _ (stable_choice_of_upper_menu hW hV (hFeas _ hV)
    (fun _ hkeep hsub ↦ hCIRC hkeep hsub) hVp)
  have hB := hKeep _ (stable_choice_of_upper_menu hW hU (hFeas _ hU)
    (fun _ hkeep hsub ↦ hCIRC hkeep hsub) hUp)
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
    (hComp.eq_of_injOn hInj).trans (hCIRC Set.subset_union_left
      (Set.union_subset (C.choose_subset V) ((C.choose_subset U).trans hUV)))
  -- The doctor accepts the top-ranked term x, so it cannot be a new offer against C U.
  have hxD : x ∈ D Y := hEq.symm ▸ hx.1
  exact chosen_mem_of_ge hD hB Set.subset_union_right hxD (fun t _ _ ↦ hTop t)

/-- Under hospital IRC and feasibility on full menus, profilewise preservation is
equivalent to existence of a substitutable completion together with full-roster
contraction. The staffing identity suffices without separate IRC or substitutability of `R`. -/
theorem profilewise_preservation_iff_completable_and_contraction
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hCIRC : C.Consistent) :
    HasProfilewiseRosterPreservation seller C ↔
      C.SubstitutablyCompletable seller ∧ FullRosterContraction seller R C := by
  constructor
  · intro h
    obtain ⟨o, -⟩ := exists_wellFoundedLT X
    let _ := o
    obtain ⟨D, hComp, hD, -⟩ := h (fun i ↦
      inferInstanceAs (LinearOrder {z : X // seller z = i}))
    exact ⟨⟨D, hComp, hD⟩, fullRosterContraction_of_profilewise_preservation
      hRoster hFeas hCIRC h⟩
  · intro h p
    let _ := p
    refine ⟨_, uniformRosterCompletion_isCompletionOf hRoster,
      (uniformRosterCompletion_substitutable_iff hRoster).mpr h, ?_⟩
    exact fun _ ↦ stable_of_agree_on_full (R := R)
      (fun _ _ hY ↦ (image_of_full hRoster hCIRC hY).ge)
      (fun _ hY ↦ uniformRosterCompletion_eq_of_full hY)

/-- Under hospital IRC and feasibility on full menus, profilewise preservation
is equivalent to substitutability of the canonical rule. The latter condition
involves no doctor rankings. -/
theorem profilewise_preservation_iff_uniformRosterCompletion_substitutable
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hCIRC : C.Consistent) :
    HasProfilewiseRosterPreservation seller C ↔
      (uniformRosterCompletion seller R C).Substitutable :=
  (profilewise_preservation_iff_completable_and_contraction hRoster hFeas hCIRC).trans
    (uniformRosterCompletion_substitutable_iff hRoster).symm

/-- With substitutable staffing, hospital IRC and feasibility on full menus,
full-roster contraction characterizes profilewise preservation. Substitutable staffing
already guarantees the existence of a substitutable completion. -/
theorem fullRosterContraction_iff_profilewise_preservation
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hCIRC : C.Consistent) :
    FullRosterContraction seller R C ↔ HasProfilewiseRosterPreservation seller C := by
  rw [profilewise_preservation_iff_completable_and_contraction
    hRoster hFeas hCIRC]
  exact ⟨fun h ↦ ⟨⟨_, uniformRosterCompletion_isCompletionOf hRoster,
    uniformRosterCompletion_substitutable hRoster hRSub h⟩, h⟩, And.right⟩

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
  constructor
  · intro hPres
    refine ⟨_, uniformRosterCompletion_isCompletionOf hRoster,
      (profilewise_preservation_iff_uniformRosterCompletion_substitutable
        hRoster hFeas hCIRC).mp hPres,
      uniformRosterCompletion_consistent hRoster hCIRC, ?_⟩
    intro p
    let _ := p
    exact fun _ ↦ rosterMarket_stable_iff_of_agree_on_full (R := R)
      (fun _ _ hY ↦ (image_of_full hRoster hCIRC hY).ge)
      (fun _ hY ↦ uniformRosterCompletion_eq_of_full hY)
  · rintro ⟨D, hComp, hSub, -, hAll⟩ p
    exact ⟨D, hComp, hSub, fun Y ↦ (hAll p Y).mp⟩

/-! ## The greatest uniformly preserving completion

Hold the completion `D` fixed while varying the doctor rankings. If `D` chooses two
terms of one doctor on a full menu, keep both terms and one offer per other member of
the final roster. Substitutability keeps both terms chosen by `D`. On this restricted
menu, we can rank a rejected term first and test preservation without assuming hospital IRC.
-/

/-- Every term chosen by a substitutable completion belongs to a doctor selected
by `R` on that menu. This gives inclusion of the hired sets. The proof retains the
tested term and restricts the menu to one offer per represented doctor. -/
theorem mem_roster_of_mem_substitutable_completion
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    {Y : Set X} {x : X} (hx : x ∈ D Y) : seller x ∈ R (seller '' Y) := by
  obtain ⟨T, hxT, hTY, hE, hInj⟩ :=
    (Set.injOn_singleton seller x).exists_subset_injOn_subset_range_eq
      (Set.singleton_subset_iff.mpr (D.choose_subset Y hx))
  have hxD := hD.mem_of_subset hTY hx (hxT (Set.mem_singleton x))
  rw [← hE, ← hRoster, ← hComp.eq_of_injOn_menu hInj]
  exact Set.mem_image_of_mem seller hxD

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

private theorem agree_of_preserves
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable)
    (h : PreservesRosterStability seller C D) (Y : Set X) (hY : RepresentsFinalRoster seller R Y) :
    D Y = C Y := by
  apply hComp.eq_of_injOn
  intro x hx y hy hxy
  -- Keep one representative of every other final-roster doctor.
  have hs : Set.SurjOn seller Y (R (Set.range seller) \ {seller x}) :=
    Set.sdiff_subset.trans hY
  obtain ⟨B, hBY, hB, he⟩ := hs.exists_subset_injOn_image_eq
  have other {b : X} (hb : b ∈ B) : seller b ≠ seller x := by
    have hmem := Set.mem_image_of_mem seller hb
    rw [he] at hmem
    exact hmem.2
  let T := insert x (insert y B)
  have hTY : T ⊆ Y := Set.insert_subset (D.choose_subset Y hx)
    (Set.insert_subset (D.choose_subset Y hy) hBY)
  have hT : RepresentsFinalRoster seller R T := by
    intro i hi'
    by_cases hiX : i = seller x
    · exact ⟨x, Set.mem_insert _ _, hiX.symm⟩
    have hiB : i ∈ seller '' B := by rw [he]; exact ⟨hi', hiX⟩
    have hBT : B ⊆ T := (Set.subset_insert y B).trans (Set.subset_insert x _)
    exact Set.image_mono hBT hiB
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
  -- Between C(T) and T, either both offers remain or the menu is feasible.
  have inj {t : X} (ht : seller t = seller x) : Set.InjOn seller (insert t B) := by
    have hnot : seller t ∉ seller '' B := by
      rintro ⟨b, hb, heq⟩
      exact other hb (heq.trans ht)
    have htB : t ∉ B := fun hb ↦ hnot ⟨t, hb, rfl⟩
    exact (Set.injOn_insert htB).mpr ⟨hB, hnot⟩
  have hFix (Z : Set X) (hCZ : C T ⊆ Z) (hZT : Z ⊆ T) : C Z = C T := by
    by_cases hBoth : x ∈ Z ∧ y ∈ Z
    · rw [Set.Subset.antisymm hZT (Set.insert_subset hBoth.1
        (Set.insert_subset hBoth.2 (hBC.trans hCZ)))]
    have hZ : Set.InjOn seller Z := by
      by_cases hxZ : x ∈ Z
      · apply (inj (t := x) rfl).mono
        intro z hz
        rcases hZT hz with rfl | rfl | hzB
        · exact Set.mem_insert _ _
        · exact (hBoth ⟨hxZ, hz⟩).elim
        · exact Set.mem_insert_of_mem _ hzB
      · apply (inj hxy.symm).mono
        intro z hz
        rcases Set.mem_insert_iff.mp (hZT hz) with rfl | ht
        · exact (hxZ hz).elim
        · exact ht
    have hf : RepresentsFinalRoster seller R Z :=
      (show RepresentsFinalRoster seller R (C T) from (hW T hT).ge).mono hCZ
    apply (hZ.image_eq_image_iff (C.choose_subset Z) hCZ).mp
    exact (hW Z hf).trans (hW T hT).symm
  have hSub := subset_of_preserves_of_fixed hW hD h hT (hFeas T hT) hFix
  exact hFeas T hT (hSub (hD.mem_of_subset hTY hx (Set.mem_insert _ _)))
    (hSub (hD.mem_of_subset hTY hy (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) hxy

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
  ⟨agree_of_preserves (R := R) (fun Y hY ↦ (hRoster Y).trans (hY.roster_eq hRIRC)) hFeas hComp hD,
    preservesRosterStability_of_agree_on_full hRoster hRIRC⟩

/-- A substitutable completion lies below the canonical rule on every menu exactly
when it agrees with `C` on full menus. Full-menu feasibility forces agreement there,
and the bound on partial menus follows from staffing. No IRC is needed. -/
theorem le_uniformRosterCompletion_iff_agree_on_full
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hComp : C.IsCompletionOf seller D) (hD : D.Substitutable) :
    D ≤ uniformRosterCompletion seller R C ↔
      ∀ Y, RepresentsFinalRoster seller R Y → D Y = C Y := by
  classical
  constructor
  · intro h Y hY
    have hSub := h Y
    rw [uniformRosterCompletion_eq_of_full hY] at hSub
    exact hComp.eq_of_injOn ((hFeas Y hY).mono hSub)
  · intro h Y x hx
    by_cases hY : RepresentsFinalRoster seller R Y
    · rw [uniformRosterCompletion_eq_of_full hY, ← h Y hY]
      exact hx
    rw [uniformRosterCompletion_eq_of_partial hY]
    exact ⟨D.choose_subset Y hx, mem_roster_of_mem_substitutable_completion hRoster hComp hD hx⟩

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

private theorem greatest_of_substitutable
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hW : ∀ Y, RepresentsFinalRoster seller R Y → seller '' C Y = R (Set.range seller))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hSub : (uniformRosterCompletion seller R C).Substitutable) :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesRosterStability seller C D} (uniformRosterCompletion seller R C) := by
  refine ⟨⟨uniformRosterCompletion_isCompletionOf hRoster, hSub, ?_⟩, ?_⟩
  · intro p
    let _ := p
    exact fun _ ↦ stable_of_agree_on_full (R := R) (fun Y _ hY ↦ (hW Y hY).ge)
      (fun _ hY ↦ uniformRosterCompletion_eq_of_full hY)
  · rintro D ⟨hComp, hD, hPres⟩
    exact (le_uniformRosterCompletion_iff_agree_on_full hRoster hFeas hComp hD).mpr
      (agree_of_preserves hW hFeas hComp hD hPres)

/-- With substitutable IRC staffing, feasibility on full menus and full-roster
contraction, the canonical rule is greatest by pointwise inclusion among substitutable
completions preserving stability at every profile. Competitors need not satisfy IRC.
For IRC of the canonical rule see `uniformRosterCompletion_consistent_of_fullRosterContraction`. -/
theorem isGreatest_uniformRosterCompletion
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent)
    (hFull : FullRosterContraction seller R C) :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesRosterStability seller C D} (uniformRosterCompletion seller R C) :=
  greatest_of_substitutable hRoster (fun Y hY ↦ (hRoster Y).trans (hY.roster_eq hRIRC)) hFeas
    (uniformRosterCompletion_substitutable hRoster hRSub hFull)

/-- Under hospital IRC and feasibility on full menus, profilewise preservation holds
exactly when the canonical rule is greatest among uniformly preserving substitutable
completions. Greatestness includes membership and compares choices by inclusion on
every menu. No separate staffing axioms are needed. -/
theorem isGreatest_uniformRosterCompletion_iff_profilewise_preservation
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hFeas : ∀ Y, RepresentsFinalRoster seller R Y → Set.InjOn seller (C Y))
    (hCIRC : C.Consistent) :
    IsGreatest {D | C.IsCompletionOf seller D ∧ D.Substitutable ∧
      PreservesRosterStability seller C D} (uniformRosterCompletion seller R C) ↔
        HasProfilewiseRosterPreservation seller C := by
  constructor
  · rintro ⟨⟨hComp, hSub, hPres⟩, -⟩ p
    exact ⟨_, hComp, hSub, hPres p⟩
  · intro h
    exact greatest_of_substitutable hRoster (fun _ hY ↦ image_of_full hRoster hCIRC hY)
      hFeas ((profilewise_preservation_iff_uniformRosterCompletion_substitutable
        hRoster hFeas hCIRC).mp h)

end MathEconLib.Matching
