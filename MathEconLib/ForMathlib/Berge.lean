/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Berge's maximum theorem

Assembly of Berge's maximum theorem (Berge, 1959/1963) from Mathlib's
hemicontinuity API (`UpperHemicontinuous`, `LowerHemicontinuous` in
`Mathlib.Topology.Semicontinuity`) and its tube lemma for compact sets
(`IsCompact.mem_prod_nhdsSet_of_forall`). Mathlib has the hemicontinuity
definitions and characterizations but, at the pinned revision, no maximum
theorem; the definitions used here are Mathlib's own, unchanged, so this file
is a donor-match assembly, not a new definition.

For a correspondence `C : Θ → Set X` with nonempty compact values, both upper
and lower hemicontinuous, and a jointly continuous objective
`f : Θ → X → ℝ`:

* `Berge.continuous_maxValue`: the value function is continuous;
* `Berge.upperHemicontinuous_argmaxSet`: the maximizer correspondence is
  upper hemicontinuous;
* `Berge.argmaxSet_nonempty`, `Berge.isCompact_argmaxSet`: its values are
  nonempty and compact.

The two halves of value continuity are separated, as in Berge's proof:
upper semicontinuity uses only upper hemicontinuity of `C`
(`Berge.upperSemicontinuous_maxValue`), lower semicontinuity only lower
hemicontinuity (`Berge.lowerSemicontinuous_maxValue`). Dropping either
hemicontinuity hypothesis destroys the corresponding half in general
(test file: a jumping feasible interval).

## References

Claude Berge, *Topological Spaces* (1963), Chapter VI.
Aliprantis and Border, *Infinite Dimensional Analysis* (2006), Theorem 17.31.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MathEconLib.Berge

variable {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X]
variable {C : Θ → Set X} {f : Θ → X → ℝ}

/-- The value function: supremum of the objective over the feasible set.
On nonempty compact values with continuous objective this is a maximum
(`maxValue_eq_of_mem_argmaxSet`). -/
noncomputable def maxValue (C : Θ → Set X) (f : Θ → X → ℝ) (θ : Θ) : ℝ :=
  sSup (f θ '' C θ)

/-- The maximizer correspondence. -/
def argmaxSet (C : Θ → Set X) (f : Θ → X → ℝ) (θ : Θ) : Set X :=
  {x ∈ C θ | ∀ y ∈ C θ, f θ y ≤ f θ x}

omit [TopologicalSpace Θ] [TopologicalSpace X] in
theorem mem_argmaxSet {θ : Θ} {x : X} :
    x ∈ argmaxSet C f θ ↔ x ∈ C θ ∧ ∀ y ∈ C θ, f θ y ≤ f θ x :=
  Iff.rfl

omit [TopologicalSpace Θ] [TopologicalSpace X] in
theorem argmaxSet_subset (θ : Θ) : argmaxSet C f θ ⊆ C θ :=
  fun _ hx ↦ hx.1

section Pointwise

variable {θ : Θ} (hC : IsCompact (C θ)) (hCne : (C θ).Nonempty)
  (hf : Continuous fun p : Θ × X ↦ f p.1 p.2)

include hC hCne hf in
/-- A maximizer exists on nonempty compact values. -/
theorem argmaxSet_nonempty : (argmaxSet C f θ).Nonempty := by
  obtain ⟨x, hx, hmax⟩ :=
    hC.exists_isMaxOn hCne ((hf.comp (continuous_const.prodMk continuous_id)).continuousOn)
  exact ⟨x, hx, fun y hy ↦ hmax hy⟩

include hC hCne hf in
theorem le_maxValue {x : X} (hx : x ∈ C θ) : f θ x ≤ maxValue C f θ := by
  obtain ⟨x₀, hx₀⟩ := argmaxSet_nonempty hC hCne hf
  refine (hx₀.2 x hx).trans_eq ?_
  show f θ x₀ = maxValue C f θ
  unfold maxValue
  exact le_antisymm
    (le_csSup ⟨f θ x₀, by rintro _ ⟨y, hy, rfl⟩; exact hx₀.2 y hy⟩ ⟨x₀, hx₀.1, rfl⟩)
    (csSup_le (hCne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hx₀.2 y hy))

include hC hCne hf in
theorem maxValue_eq_of_mem_argmaxSet {x : X} (hx : x ∈ argmaxSet C f θ) :
    maxValue C f θ = f θ x := by
  unfold maxValue
  exact le_antisymm
    (csSup_le (hCne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy))
    (le_maxValue hC hCne hf hx.1)

omit hCne [TopologicalSpace Θ] [TopologicalSpace X] in
theorem maxValue_le {a : ℝ} (h : ∀ x ∈ C θ, f θ x ≤ a) (hCne' : (C θ).Nonempty) :
    maxValue C f θ ≤ a := by
  unfold maxValue
  exact csSup_le (hCne'.image _) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

include hC hf in
/-- Maximizers form a compact set: a closed subset of the compact feasible set. -/
theorem isCompact_argmaxSet : IsCompact (argmaxSet C f θ) := by
  by_cases hne : (C θ).Nonempty
  · have hcont : Continuous (f θ) :=
      hf.comp (continuous_const.prodMk continuous_id)
    have heq : argmaxSet C f θ = C θ ∩ f θ ⁻¹' {maxValue C f θ} := by
      ext x
      constructor
      · intro hx
        refine ⟨hx.1, ?_⟩
        change f θ x ∈ ({maxValue C f θ} : Set ℝ)
        rw [maxValue_eq_of_mem_argmaxSet hC hne hf hx]
        exact rfl
      · rintro ⟨hx, hfx⟩
        refine ⟨hx, fun y hy ↦ ?_⟩
        have hle : f θ y ≤ maxValue C f θ := le_maxValue hC hne hf hy
        have hfx' : f θ x = maxValue C f θ := hfx
        rw [hfx']
        exact hle
    rw [heq]
    exact hC.inter_right (isClosed_singleton.preimage hcont)
  · have : argmaxSet C f θ = ∅ := by
      ext x
      simp [argmaxSet, Set.not_nonempty_iff_eq_empty.mp hne]
    rw [this]; exact isCompact_empty

end Pointwise

/-- Tube step: if `f θ₀ x < a` on a compact set `K`, then `f θ x < a` for
`θ` near `θ₀` and `x` in some neighborhood of `K`. This is Mathlib's
`IsCompact.mem_prod_nhdsSet_of_forall` applied to the open sublevel set. -/
private theorem eventually_forall_lt_of_compact
    (hf : Continuous fun p : Θ × X ↦ f p.1 p.2) {θ₀ : Θ} {K : Set X}
    (hK : IsCompact K) {a : ℝ} (h : ∀ x ∈ K, f θ₀ x < a) :
    ∃ U ∈ 𝓝ˢ K, ∀ᶠ θ in 𝓝 θ₀, ∀ x ∈ U, f θ x < a := by
  have hopen : IsOpen {p : Θ × X | f p.1 p.2 < a} :=
    isOpen_lt hf continuous_const
  have hmem : {p : Θ × X | f p.1 p.2 < a} ∈ 𝓝 θ₀ ×ˢ 𝓝ˢ K := by
    refine hK.mem_prod_nhdsSet_of_forall fun x hx ↦ ?_
    rw [← nhds_prod_eq]
    exact hopen.mem_nhds (h x hx)
  obtain ⟨A, hA, U, hU, hAU⟩ := mem_prod_iff.mp hmem
  exact ⟨U, hU, Filter.eventually_of_mem hA fun θ hθ x hx ↦
    hAU (show (θ, x) ∈ A ×ˢ U from ⟨hθ, hx⟩)⟩

section Main

variable (hC : ∀ θ, IsCompact (C θ)) (hCne : ∀ θ, (C θ).Nonempty)
  (hf : Continuous fun p : Θ × X ↦ f p.1 p.2)

include hC hCne hf in
/-- Upper semicontinuity half of Berge: only upper hemicontinuity of the
feasible correspondence is used. -/
theorem upperSemicontinuous_maxValue (hU : UpperHemicontinuous C) :
    UpperSemicontinuous (maxValue C f) := by
  intro θ₀ a ha
  obtain ⟨U, hUmem, hEv⟩ := eventually_forall_lt_of_compact hf (hC θ₀)
    (fun x hx ↦ (le_maxValue (hC θ₀) (hCne θ₀) hf hx).trans_lt ha)
  have hCU : ∀ᶠ θ in 𝓝 θ₀, C θ ⊆ U :=
    (hU θ₀ U hUmem).mono fun θ hθ ↦ subset_of_mem_nhdsSet hθ
  filter_upwards [hEv, hCU] with θ hθ hθC
  obtain ⟨x₀, hx₀⟩ := argmaxSet_nonempty (hC θ) (hCne θ) hf
  rw [maxValue_eq_of_mem_argmaxSet (hC θ) (hCne θ) hf hx₀]
  exact hθ x₀ (hθC hx₀.1)

include hC hCne hf in
/-- Lower semicontinuity half of Berge: only lower hemicontinuity of the
feasible correspondence is used. -/
theorem lowerSemicontinuous_maxValue (hL : LowerHemicontinuous C) :
    LowerSemicontinuous (maxValue C f) := by
  intro θ₀ a ha
  obtain ⟨x₀, hx₀⟩ := argmaxSet_nonempty (hC θ₀) (hCne θ₀) hf
  have hfx₀ : a < f θ₀ x₀ := by
    rwa [maxValue_eq_of_mem_argmaxSet (hC θ₀) (hCne θ₀) hf hx₀] at ha
  -- Open set of actions that beat `a` at parameters near `θ₀`.
  have hopen : IsOpen {p : Θ × X | a < f p.1 p.2} :=
    isOpen_lt continuous_const hf
  have hmem : {p : Θ × X | a < f p.1 p.2} ∈ 𝓝 (θ₀, x₀) := hopen.mem_nhds hfx₀
  rw [nhds_prod_eq] at hmem
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp hmem
  obtain ⟨B', hB'sub, hB'open, hx₀B'⟩ := mem_nhds_iff.mp hB
  have hmeet : ∀ᶠ θ in 𝓝 θ₀, ((C θ) ∩ B').Nonempty :=
    (lowerHemicontinuousAt_iff.mp (hL θ₀)) B' hB'open ⟨x₀, hx₀.1, hx₀B'⟩
  filter_upwards [Filter.eventually_of_mem hA (fun θ hθ ↦ hθ), hmeet] with θ hθ ⟨x, hxC, hxB⟩
  have hax : a < f θ x := hAB (show (θ, x) ∈ A ×ˢ B from ⟨hθ, hB'sub hxB⟩)
  exact hax.trans_le (le_maxValue (hC θ) (hCne θ) hf hxC)

include hC hCne hf in
/-- **Berge's maximum theorem, value part.** The value function of a jointly
continuous objective over a hemicontinuous (upper and lower) correspondence
with nonempty compact values is continuous. -/
theorem continuous_maxValue (hU : UpperHemicontinuous C)
    (hL : LowerHemicontinuous C) : Continuous (maxValue C f) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 := upperSemicontinuous_maxValue hC hCne hf hU θ₀
    (maxValue C f θ₀ + ε) (by linarith)
  have h2 := lowerSemicontinuous_maxValue hC hCne hf hL θ₀
    (maxValue C f θ₀ - ε) (by linarith)
  filter_upwards [h1, h2] with θ hθ1 hθ2
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

include hC hCne hf in
/-- **Berge's maximum theorem, correspondence part.** The maximizer
correspondence is upper hemicontinuous. Proof: outside any open neighborhood
`U` of the maximizers at `θ₀`, the objective on the compact set
`C θ₀ ∩ Uᶜ` is bounded away from the value; the tube step and value
continuity keep nearby maximizers inside `U`. -/
theorem upperHemicontinuous_argmaxSet
    (hU : UpperHemicontinuous C) (hL : LowerHemicontinuous C) :
    UpperHemicontinuous (argmaxSet C f) := by
  rw [upperHemicontinuous_iff_forall_isOpen]
  intro θ₀ U hUopen hsub
  by_cases hK : (C θ₀ ∩ Uᶜ).Nonempty
  · -- The gap: maximum of `f θ₀` on `C θ₀ ∩ Uᶜ` is below the value.
    have hKcompact : IsCompact (C θ₀ ∩ Uᶜ) :=
      (hC θ₀).inter_right hUopen.isClosed_compl
    obtain ⟨x₁, hx₁, hmax₁⟩ := hKcompact.exists_isMaxOn hK
      ((hf.comp (continuous_const.prodMk continuous_id)).continuousOn)
    have hgap : f θ₀ x₁ < maxValue C f θ₀ := by
      refine (le_maxValue (hC θ₀) (hCne θ₀) hf hx₁.1).lt_of_ne fun heq ↦ ?_
      have hx₁arg : x₁ ∈ argmaxSet C f θ₀ := by
        refine ⟨hx₁.1, fun y hy ↦ ?_⟩
        exact heq.symm ▸ le_maxValue (hC θ₀) (hCne θ₀) hf hy
      exact hx₁.2 (hsub hx₁arg)
    obtain ⟨a, hax₁, haV⟩ := exists_between hgap
    obtain ⟨W, hWmem, hEv⟩ := eventually_forall_lt_of_compact hf hKcompact
      (fun x hx ↦ (hmax₁ hx).trans_lt hax₁)
    -- `U ∪ W` is a neighborhood of `C θ₀`, so nearby feasible sets lie in it.
    have hUW : U ∪ W ∈ 𝓝ˢ (C θ₀) := by
      refine mem_nhdsSet_iff_forall.mpr fun x hx ↦ ?_
      by_cases hxU : x ∈ U
      · exact mem_nhds_iff.mpr ⟨U, Set.subset_union_left, hUopen, hxU⟩
      · exact mem_of_superset (mem_nhdsSet_iff_forall.mp hWmem x ⟨hx, hxU⟩) Set.subset_union_right
    have hCsub : ∀ᶠ θ in 𝓝 θ₀, C θ ⊆ U ∪ W :=
      (hU θ₀ _ hUW).mono fun θ hθ ↦ subset_of_mem_nhdsSet hθ
    have hV : ∀ᶠ θ in 𝓝 θ₀, a < maxValue C f θ :=
      lowerSemicontinuous_maxValue hC hCne hf hL θ₀ a haV
    filter_upwards [hEv, hCsub, hV] with θ hθW hθC hθV x hx
    by_contra hxU
    have hxW : x ∈ W := by
      rcases hθC hx.1 with h | h
      · exact absurd h hxU
      · exact h
    have : f θ x < a := hθW x hxW
    rw [← maxValue_eq_of_mem_argmaxSet (hC θ) (hCne θ) hf hx] at this
    exact absurd this (not_lt.mpr hθV.le)
  · -- No feasible point outside `U` at `θ₀`: upper hemicontinuity of `C`.
    have hCsubU : C θ₀ ⊆ U := by
      intro x hx
      by_contra hxU
      exact hK ⟨x, hx, hxU⟩
    have : ∀ᶠ θ in 𝓝 θ₀, C θ ⊆ U :=
      (hU θ₀ U (hUopen.mem_nhdsSet.mpr hCsubU)).mono fun θ hθ ↦ subset_of_mem_nhdsSet hθ
    exact this.mono fun θ hθ ↦ (argmaxSet_subset θ).trans hθ

end Main

end MathEconLib.Berge
