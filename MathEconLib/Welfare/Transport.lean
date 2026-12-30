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
For groups comparing separate coordinates, `forall_isParetoEfficient_fiberwise_iff_prod` identifies
when the two fiber tests suffice for every profile.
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

section Product

/-- When the two groups care only about their respective coordinates, a jointly
efficient outcome is efficient on each fiber, even for a coupled feasible set. -/
theorem IsParetoEfficient.fibers (P : I → Preference X) (Q : J → Preference Y)
    {C : Set (X × Y)} {a : X} {b : Y}
    (h : IsParetoEfficient
      (Sum.elim (fun i ↦ (P i).comap Prod.fst) (fun j ↦ (Q j).comap Prod.snd)) C (a, b)) :
    IsParetoEfficient P {u | (u, b) ∈ C} a ∧ IsParetoEfficient Q {v | (a, v) ∈ C} b := by
  constructor
  · refine ⟨h.1, ?_⟩
    intro u hu hw i
    exact h.2 (y := (u, b)) hu
      (fun | .inl k => hw k | .inr j => (Q j).le_refl b) (.inl i)
  · refine ⟨h.1, ?_⟩
    intro v hv hw j
    exact h.2 (y := (a, v)) hv
      (fun | .inl i => (P i).le_refl a | .inr k => hw k) (.inr j)

/-- On a rectangle, either group can change its coordinate without moving the
other one. Thus the two fiber tests together characterize joint efficiency. -/
theorem isParetoEfficient_iff_fibers_of_prod (P : I → Preference X) (Q : J → Preference Y)
    {C : Set (X × Y)} (hC : C = (Prod.fst '' C) ×ˢ (Prod.snd '' C)) (a : X) (b : Y) :
    IsParetoEfficient
        (Sum.elim (fun i ↦ (P i).comap Prod.fst) (fun j ↦ (Q j).comap Prod.snd)) C (a, b) ↔
      IsParetoEfficient P {u | (u, b) ∈ C} a ∧ IsParetoEfficient Q {v | (a, v) ∈ C} b := by
  refine ⟨IsParetoEfficient.fibers P Q, ?_⟩
  rintro ⟨ha, hb⟩
  have hab : (a, b) ∈ C := ha.1
  refine ⟨hab, ?_⟩
  rintro ⟨u, v⟩ huv hw (i | j)
  · have hub : (u, b) ∈ C := hC.symm ▸
      (show (u, b) ∈ (Prod.fst '' C) ×ˢ (Prod.snd '' C) from
        ⟨⟨(u, v), huv, rfl⟩, ⟨(a, b), hab, rfl⟩⟩)
    exact ha.2 (y := u) hub (fun k ↦ hw (.inl k)) i
  · have hav : (a, v) ∈ C := hC.symm ▸
      (show (a, v) ∈ (Prod.fst '' C) ×ˢ (Prod.snd '' C) from
        ⟨⟨(a, b), hab, rfl⟩, ⟨(u, v), huv, rfl⟩⟩)
    exact hb.2 (y := v) hav (fun k ↦ hw (.inr k)) j

/-- With at least one agent, the fiber test is exact for every pair of group
profiles precisely on rectangles. For a missing cross, it suffices to make one
group care only about attaining the missing coordinate and the other indifferent. -/
theorem forall_isParetoEfficient_fiberwise_iff_prod (I J : Type*) [Nonempty (I ⊕ J)]
    (C : Set (X × Y)) :
    (∀ (P : I → Preference X) (Q : J → Preference Y) (a : X) (b : Y),
      IsParetoEfficient
          (Sum.elim (fun i ↦ (P i).comap Prod.fst) (fun j ↦ (Q j).comap Prod.snd)) C (a, b) ↔
        IsParetoEfficient P {u | (u, b) ∈ C} a ∧ IsParetoEfficient Q {v | (a, v) ∈ C} b) ↔
      C = (Prod.fst '' C) ×ˢ (Prod.snd '' C) := by
  refine ⟨fun h ↦ Set.Subset.antisymm Set.subset_prod ?_,
    fun hC P Q ↦ isParetoEfficient_iff_fibers_of_prod P Q hC⟩
  rintro ⟨a, b⟩ ⟨⟨⟨x, v⟩, hxv, hx⟩, ⟨⟨u, y⟩, huy, hy⟩⟩
  change x = a at hx
  change y = b at hy
  subst x y
  by_contra hab
  let T := Preference.ofPreorder (inferInstance : Preorder Prop)
  obtain ⟨i | j⟩ := ‹Nonempty (I ⊕ J)›
  · let P : I → Preference X := fun _ ↦ T.comap (fun z ↦ z = a)
    let Q : J → Preference Y := fun _ ↦ T.comap (fun _ ↦ True)
    have he := (h P Q u b).mpr
      ⟨⟨huy, fun {z} hz _ _ (e : z = a) ↦ (hab (e ▸ hz)).elim⟩,
       ⟨huy, fun _ _ _ _ ↦ id⟩⟩
    have e : u = a := he.2 (y := (a, v)) hxv
      (fun | .inl _ => fun _ ↦ rfl | .inr _ => id) (.inl i) rfl
    exact hab (e ▸ huy)
  · let P : I → Preference X := fun _ ↦ T.comap (fun _ ↦ True)
    let Q : J → Preference Y := fun _ ↦ T.comap (fun z ↦ z = b)
    have he := (h P Q a v).mpr
      ⟨⟨hxv, fun _ _ _ _ ↦ id⟩,
       ⟨hxv, fun {z} hz _ _ (e : z = b) ↦ (hab (e ▸ hz)).elim⟩⟩
    have e : v = b := he.2 (y := (u, b)) huy
      (fun | .inl _ => id | .inr _ => fun _ ↦ rfl) (.inr j) rfl
    exact hab (e ▸ hxv)

end Product

end MathEconLib.Welfare
