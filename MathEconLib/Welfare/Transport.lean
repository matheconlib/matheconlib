/-
Copyright (c) 2026 Bo Cowgill, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill, Yuanhongde Wang
-/
module

public import MathEconLib.Welfare.Pareto
public import Mathlib.Data.Set.Image
public import Mathlib.Data.Set.Restrict

/-!
# Transport of Pareto efficiency

Reindexing the agents preserves both efficiency criteria when every agent is represented.
Use `S.domRestrict R` to count only agents in `S` while keeping the same outcomes and feasible set.
For a feasible action set `C` and an outcome map `f`, compare outcomes on the attainable set
`f '' C`. If feasibility is given on outcomes instead, use its preimage and check that each
feasible outcome is attainable.
-/

@[expose] public section

namespace MathEconLib.Welfare

open Preferences

variable {I J X Y : Type*} {R : I → Preference X} {F S : Set X} {x : X}

/-- Pareto efficiency persists on a smaller feasible set containing the candidate. -/
theorem IsParetoEfficient.mono (hx : IsParetoEfficient R F x) (hSF : S ⊆ F) (hxs : x ∈ S) :
    IsParetoEfficient R S x := by
  let := (unanimousPreference R).toPreorder
  exact Maximal.mono hx hSF hxs

/-- Weak Pareto efficiency persists on a smaller feasible set containing the candidate. -/
theorem IsWeaklyParetoEfficient.mono (hx : IsWeaklyParetoEfficient R F x) (hSF : S ⊆ F)
    (hxs : x ∈ S) : IsWeaklyParetoEfficient R S x :=
  ⟨hxs, fun y hy ↦ hx.2 y (hSF hy)⟩

variable (R)

/-- Reindexing preserves Pareto efficiency when every agent occurs in the new index. -/
theorem isParetoEfficient_reindex_iff {r : J → I} (hr : Function.Surjective r) :
    IsParetoEfficient (R ∘ r) F x ↔ IsParetoEfficient R F x := by
  rw [isParetoEfficient_iff, isParetoEfficient_iff]
  exact and_congr_right' <| forall₂_congr fun y _ ↦ not_congr <|
    and_congr (hr.forall (p := fun i ↦ (R i).le x y)).symm
      (hr.exists (p := fun i ↦ (R i).lt x y)).symm

/-- Reindexing preserves weak Pareto efficiency when every agent occurs in the new index. -/
theorem isWeaklyParetoEfficient_reindex_iff {r : J → I} (hr : Function.Surjective r) :
    IsWeaklyParetoEfficient (R ∘ r) F x ↔ IsWeaklyParetoEfficient R F x :=
  and_congr_right' <| forall₂_congr fun y _ ↦
    not_congr (hr.forall (p := fun i ↦ (R i).lt x y)).symm

section AgentRestriction

/-- Only agents in `A` contribute to the unanimous weak comparison. -/
theorem unanimousPreference_domRestrict_le_iff (A : Set I) (x y : X) :
    (unanimousPreference (A.domRestrict R)).le x y ↔ ∀ i ∈ A, (R i).le x y := by
  simp only [unanimousPreference_le_iff, Subtype.forall, Set.domRestrict_apply]

/-- A Pareto improvement for `A` benefits someone in `A` and harms no one in `A`. -/
theorem paretoImprovement_domRestrict_iff (A : Set I) (x y : X) :
    ParetoImprovement (A.domRestrict R) x y ↔
      (∀ i ∈ A, (R i).le x y) ∧ ∃ i ∈ A, (R i).lt x y := by
  simp only [ParetoImprovement, unanimousPreference_domRestrict_le_iff, Subtype.exists,
    Set.domRestrict_apply, exists_prop]

/-- A unanimous strict improvement for `A` strictly benefits every agent in `A`. -/
theorem unanimousStrictImprovement_domRestrict_iff (A : Set I) (x y : X) :
    UnanimousStrictImprovement (A.domRestrict R) x y ↔ ∀ i ∈ A, (R i).lt x y := by
  simp only [UnanimousStrictImprovement, Subtype.forall, Set.domRestrict_apply]

/-- Counting all agents recovers ordinary Pareto efficiency for the original profile. -/
@[simp]
theorem isParetoEfficient_domRestrict_univ_iff :
    IsParetoEfficient ((Set.univ : Set I).domRestrict R) F x ↔ IsParetoEfficient R F x :=
  isParetoEfficient_reindex_iff R (r := Subtype.val) fun i ↦ ⟨⟨i, Set.mem_univ i⟩, rfl⟩

/-- Counting all agents recovers weak Pareto efficiency for the original profile. -/
@[simp]
theorem isWeaklyParetoEfficient_domRestrict_univ_iff :
    IsWeaklyParetoEfficient ((Set.univ : Set I).domRestrict R) F x ↔
      IsWeaklyParetoEfficient R F x :=
  isWeaklyParetoEfficient_reindex_iff R (r := Subtype.val) fun i ↦ ⟨⟨i, Set.mem_univ i⟩, rfl⟩

/-- Test Pareto efficiency for every electorate in a nonempty upward-closed family `𝒜`.
For each feasible alternative that strictly benefits someone, it suffices to exclude one
electorate from `𝒜`: all agents who weakly prefer the alternative. This electorate contains
every strict beneficiary and every electorate for which the move is a Pareto improvement. -/
theorem forall_isParetoEfficient_domRestrict_iff_of_isUpperSet {𝒜 : Set (Set I)}
    (h𝒜 : IsUpperSet 𝒜) (hne : 𝒜.Nonempty) :
    (∀ A ∈ 𝒜, IsParetoEfficient (A.domRestrict R) F x) ↔
      x ∈ F ∧ ∀ y ∈ F, (∃ i, (R i).lt x y) → {i | (R i).le x y} ∉ 𝒜 := by
  constructor
  · intro h
    obtain ⟨A, hA⟩ := hne
    refine ⟨(h A hA).1, ?_⟩
    rintro y hy ⟨i, hi⟩ hs
    apply ((isParetoEfficient_iff _ _ _).mp (h _ hs)).2 y hy
    exact (paretoImprovement_domRestrict_iff R _ x y).mpr ⟨fun _ hj ↦ hj, i, hi.1, hi⟩
  · rintro ⟨hx, h⟩ A hA
    refine (isParetoEfficient_iff _ _ _).mpr ⟨hx, fun y hy hxy ↦ ?_⟩
    obtain ⟨hle, i, _, hi⟩ := (paretoImprovement_domRestrict_iff R A x y).mp hxy
    have hsub : A ⊆ {j | (R j).le x y} := fun j hj ↦ hle j hj
    exact h y hy ⟨i, hi⟩ (h𝒜 hsub hA)

/-- Pareto efficiency survives the absence of at most one agent exactly when the candidate
is feasible and each feasible alternative with a strict beneficiary fails the weak comparison
for at least two distinct agents. For incomplete preferences, incomparability also counts. -/
theorem forall_isParetoEfficient_domRestrict_compl_subsingleton_iff :
    (∀ A : Set I, Aᶜ.Subsingleton → IsParetoEfficient (A.domRestrict R) F x) ↔
      x ∈ F ∧ ∀ y ∈ F, (∃ i, (R i).lt x y) → {i | ¬ (R i).le x y}.Nontrivial := by
  have h : IsUpperSet {A : Set I | Aᶜ.Subsingleton} :=
    fun _ _ hAB hA ↦ Set.Subsingleton.anti hA (Set.compl_subset_compl.mpr hAB)
  refine (forall_isParetoEfficient_domRestrict_iff_of_isUpperSet R h
    ⟨Set.univ, by simp⟩).trans ?_
  exact and_congr_right' <| forall₂_congr fun _ _ ↦
    imp_congr_right fun _ ↦ Set.not_subsingleton_iff

variable {R}

/-- With the feasible set fixed, weak Pareto efficiency persists when more agents count. -/
theorem IsWeaklyParetoEfficient.domRestrict_mono {A B : Set I}
    (hx : IsWeaklyParetoEfficient (A.domRestrict R) F x) (hAB : A ⊆ B) :
    IsWeaklyParetoEfficient (B.domRestrict R) F x :=
  ⟨hx.1, fun y hy hxy ↦ hx.2 y hy fun i ↦ hxy ⟨i, hAB i.property⟩⟩

end AgentRestriction

/-- An efficient action is feasible and yields an efficient outcome among those attainable from
`C`. Feasibility of the action matters when several actions give the same outcome. -/
theorem isParetoEfficient_comap_image_iff (f : Y → X) (C : Set Y) (a : Y) :
    IsParetoEfficient (fun i ↦ (R i).comap f) C a ↔
      a ∈ C ∧ IsParetoEfficient R (f '' C) (f a) := by
  let := (unanimousPreference R).toPreorder
  let := (unanimousPreference (fun i ↦ (R i).comap f)).toPreorder
  refine (and_iff_right_of_imp (fun h ↦ h.1)).symm.trans (and_congr_right fun ha ↦ ?_)
  exact (maximal_mem_image_monotone_iff (f := f) ha (fun {_ _} _ _ ↦ Iff.rfl)).symm

/-- A weakly efficient action is feasible and yields a weakly efficient attainable outcome. -/
theorem isWeaklyParetoEfficient_comap_image_iff (f : Y → X) (C : Set Y) (a : Y) :
    IsWeaklyParetoEfficient (fun i ↦ (R i).comap f) C a ↔
      a ∈ C ∧ IsWeaklyParetoEfficient R (f '' C) (f a) := by
  rw [isWeaklyParetoEfficient_iff, isWeaklyParetoEfficient_iff, Set.forall_mem_image]
  exact ⟨fun h ↦ ⟨h.1, Set.mem_image_of_mem f h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩

/-- An outcome map preserves and reflects Pareto efficiency if it covers the feasible set. -/
theorem isParetoEfficient_comap_iff (f : Y → X) (hF : F ⊆ Set.range f) {y : Y} :
    IsParetoEfficient (fun i ↦ (R i).comap f) (f ⁻¹' F) y ↔ IsParetoEfficient R F (f y) := by
  rw [isParetoEfficient_comap_image_iff, Set.image_preimage_eq_of_subset hF]
  exact and_iff_right_of_imp fun h ↦ h.1

/-- An outcome map preserves and reflects weak Pareto efficiency if it covers the feasible set. -/
theorem isWeaklyParetoEfficient_comap_iff (f : Y → X) (hF : F ⊆ Set.range f) {y : Y} :
    IsWeaklyParetoEfficient (fun i ↦ (R i).comap f) (f ⁻¹' F) y ↔
      IsWeaklyParetoEfficient R F (f y) := by
  rw [isWeaklyParetoEfficient_comap_image_iff, Set.image_preimage_eq_of_subset hF]
  exact and_iff_right_of_imp fun h ↦ h.1

variable (F)

/-- A feasible outcome can equivalently be tested for Pareto efficiency on the subtype `F`. -/
theorem isParetoEfficient_subtype_iff (x : F) :
    IsParetoEfficient (fun i ↦ (R i).comap Subtype.val) Set.univ x ↔ IsParetoEfficient R F ↑x := by
  simpa only [Subtype.coe_preimage_self] using
    isParetoEfficient_comap_iff R Subtype.val (fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩) (y := x)

/-- Weak Pareto efficiency on the feasible subtype agrees with weak Pareto efficiency in `F`. -/
theorem isWeaklyParetoEfficient_subtype_iff (x : F) :
    IsWeaklyParetoEfficient (fun i ↦ (R i).comap Subtype.val) Set.univ x ↔
      IsWeaklyParetoEfficient R F ↑x := by
  simpa only [Subtype.coe_preimage_self] using
    isWeaklyParetoEfficient_comap_iff R Subtype.val (fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩) (y := x)

end MathEconLib.Welfare
