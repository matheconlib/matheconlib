/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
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

variable {R}

/-- With the feasible set fixed, weak Pareto efficiency persists when more agents count. -/
theorem IsWeaklyParetoEfficient.domRestrict_mono {A B : Set I}
    (hx : IsWeaklyParetoEfficient (A.domRestrict R) F x) (hAB : A ⊆ B) :
    IsWeaklyParetoEfficient (B.domRestrict R) F x :=
  ⟨hx.1, fun y hy hxy ↦ hx.2 y hy fun i ↦ hxy ⟨i, hAB i.property⟩⟩

end AgentRestriction

/-- At a fixed feasible outcome, testing the two fibers characterizes joint efficiency
for every profile exactly when each nonempty group's fiber covers its projection.
The feasible set need not be a rectangle. For necessity, make one group prefer
coordinates outside its fiber and the other group indifferent. -/
theorem forall_isParetoEfficient_at_iff_fibers_eq_projections (I J : Type*)
    {C : Set (X × Y)} {a : X} {b : Y} (hab : (a, b) ∈ C) :
    (∀ (P : I → Preference X) (Q : J → Preference Y),
      IsParetoEfficient
          (Sum.elim (fun i ↦ (P i).comap Prod.fst) (fun j ↦ (Q j).comap Prod.snd)) C (a, b) ↔
        IsParetoEfficient P {u | (u, b) ∈ C} a ∧ IsParetoEfficient Q {v | (a, v) ∈ C} b) ↔
      (Nonempty I → {u | (u, b) ∈ C} = Prod.fst '' C) ∧
      (Nonempty J → {v | (a, v) ∈ C} = Prod.snd '' C) := by
  constructor
  · intro h
    let T := Preference.ofPreorder (inferInstance : Preorder Prop)
    constructor
    · rintro ⟨i⟩
      refine Set.Subset.antisymm (fun u hu ↦ ⟨(u, b), hu, rfl⟩) ?_
      rintro _ ⟨⟨u, v⟩, huv, rfl⟩
      let P : I → Preference X := fun _ ↦ T.comap (fun z ↦ (z, b) ∉ C)
      let Q : J → Preference Y := fun _ ↦ T.comap (fun _ ↦ True)
      have he := (h P Q).mpr
        ⟨⟨hab, fun {_} hz _ _ hn ↦ (hn hz).elim⟩, ⟨hab, fun _ _ _ _ ↦ id⟩⟩
      by_contra hn
      exact he.2 (y := (u, v)) huv
        (fun | .inl _ => fun _ ↦ hn | .inr _ => id) (.inl i) hn hab
    · rintro ⟨j⟩
      refine Set.Subset.antisymm (fun v hv ↦ ⟨(a, v), hv, rfl⟩) ?_
      rintro _ ⟨⟨u, v⟩, huv, rfl⟩
      let P : I → Preference X := fun _ ↦ T.comap (fun _ ↦ True)
      let Q : J → Preference Y := fun _ ↦ T.comap (fun z ↦ (a, z) ∉ C)
      have he := (h P Q).mpr
        ⟨⟨hab, fun _ _ _ _ ↦ id⟩, ⟨hab, fun {_} hz _ _ hn ↦ (hn hz).elim⟩⟩
      by_contra hn
      exact he.2 (y := (u, v)) huv
        (fun | .inl _ => id | .inr _ => fun _ ↦ hn) (.inr j) hn hab
  · rintro ⟨h₁, h₂⟩ P Q
    constructor
    · intro he
      refine ⟨⟨hab, ?_⟩, ⟨hab, ?_⟩⟩
      · intro u hu hw i
        exact he.2 (y := (u, b)) hu
          (fun | .inl k => hw k | .inr j => (Q j).le_refl b) (.inl i)
      · intro v hv hw j
        exact he.2 (y := (a, v)) hv
          (fun | .inl i => (P i).le_refl a | .inr k => hw k) (.inr j)
    · rintro ⟨ha, hb⟩
      refine ⟨hab, ?_⟩
      rintro ⟨u, v⟩ huv hw (i | j)
      · have hu : u ∈ {z | (z, b) ∈ C} := by
          rw [h₁ ⟨i⟩]
          exact ⟨(u, v), huv, rfl⟩
        exact ha.2 hu (fun k ↦ hw (.inl k)) i
      · have hv : v ∈ {z | (a, z) ∈ C} := by
          rw [h₂ ⟨j⟩]
          exact ⟨(u, v), huv, rfl⟩
        exact hb.2 hv (fun k ↦ hw (.inr k)) j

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
