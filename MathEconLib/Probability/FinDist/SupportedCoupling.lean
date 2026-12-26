/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Probability.FinDist.Map
public import MathEconLib.Probability.FinDist.ObservableMixture
public import MathEconLib.Probability.FinDist.StochasticDominance

/-!
# Couplings supported on a relation

Let `μ` and `ν` be two finite laws, and let a relation `R` say which pairs of values may occur
together. This file characterizes when `μ` and `ν` are compatible with `R`, in the sense that some
joint law has marginals `μ` and `ν` and gives positive mass only to pairs related by `R`. This
happens exactly when, for every set `B`, the mass that `ν` gives to `B` is at most the mass that `μ`
gives to the values related to some element of `B`.

In an economic model with several equilibria, `μ` is the law of a type, `ν` is the law of the
outcome, and `R a b` says that `b` is a pure equilibrium outcome of type `a`. The inequalities say
which outcome laws the model can produce under unrestricted, possibly randomized selection among the
permitted pure equilibrium outcomes.

The type need not be finite in the application. Suppose that there are finitely many outcomes, that
the set of permitted outcomes depends measurably on a continuously distributed type, and that
selection may be random without restriction. Then the type matters for the outcome law only through
its permitted set, which takes finitely many values and can serve as the type here. The reduction is
exact for the outcome law. It need not preserve quantities that depend on the type itself, such as
welfare. It is not formalized.

When `R` is a preorder, a supported coupling moves each unit of mass upward, and the inequalities
reduce to first-order stochastic dominance. For the laws of an outcome without and with a treatment,
dominance says that some joint law has a monotone treatment response. It does not say that the
response is monotone in the population.

## Main statements

* `FinDist.exists_supported_coupling_iff_sum_le`: a supported coupling exists exactly when the
  subset inequalities hold.
* `FinDist.exists_supported_coupling_iff_isMixture`: a supported coupling exists exactly when `ν` is
  a mixture of the outcome laws of deterministic selections.
* `FinDist.stochasticLE_toMeasure_iff_exists_coupling`: on a finite preorder, `q` dominates `p`
  exactly when some coupling of `p` and `q` puts all its mass on pairs `a ≤ b`.

## Implementation notes

No type needs a permitted outcome in advance. The inequality for the set of all outcomes already
gives one to every type of positive mass, and a type of zero mass may have none.

The selection of an outcome may be random given the type. A deterministic selection need not
suffice, because the type has finitely many values. The inequalities for single outcomes do not
suffice either. `MathEconLibTest.Probability.FinDist.SupportedCoupling` has examples of both.

The permitted objects are outcomes, not laws of outcomes. If a type may only have outcome law
`(1/2, 1/2)`, as in a mixed-strategy equilibrium, letting it select any outcome in the support
allows too much. A model that permits a set of laws for each type is covered only if randomizing
among them gives every law on the permitted outcomes.

For the sufficiency of the inequalities, order the outcomes by the coordinates of a test direction.
The selection that picks a largest permitted outcome dominates `ν` in this order, so `ν` satisfies
every support inequality of the deterministic selections and is a mixture of their outcome laws.

## References

The equivalence with the subset inequalities is the finite case of a theorem of Strassen. Artstein
gives the corresponding inequalities for random sets, and Galichon and Henry apply them to models
with multiple equilibria.

* Volker Strassen (1965), *The Existence of Probability Measures with Given Marginals*, *Annals of
  Mathematical Statistics* **36**(2), 423–439.
  [DOI: 10.1214/aoms/1177700153](https://doi.org/10.1214/aoms/1177700153).
* Zvi Artstein (1983), *Distributions of random sets and random selections*, *Israel Journal of
  Mathematics* **46**, 313–324. [DOI: 10.1007/BF02762891](https://doi.org/10.1007/BF02762891).
* Alfred Galichon and Marc Henry (2011), *Set Identification in Models with Multiple Equilibria*,
  *Review of Economic Studies* **78**(4), 1264–1298, Theorems 1 and 3.
  [DOI: 10.1093/restud/rdr008](https://doi.org/10.1093/restud/rdr008). Here the types and the
  outcomes are finite, there are no covariates, and only pure outcomes are selected.

## Tags

coupling, random set, selection, multiple equilibria, stochastic dominance, finite distributions
-/

public section

open MeasureTheory

namespace MathEconLib.Probability.FinDist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The mass of the values satisfying a predicate is the mass of the points mapped to them. -/
private lemma sum_filter_map [DecidableEq β] (d : FinDist α) (f : α → β) (P : β → Prop)
    [DecidablePred P] : ∑ b with P b, d.map f b = ∑ a with P (f a), d a := by
  simp_rw [map_apply, Finset.sum_filter]
  simp_rw [← Finset.sum_filter (s := Finset.univ) (p := P)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by simp

/-- Pushing a mixture of pushforwards forward again composes the functions. -/
private lemma map_finMixture_map {γ δ : Type*} [Fintype γ] [Fintype δ] [DecidableEq β]
    [DecidableEq δ] (d : FinDist γ) (μ : FinDist α) (f : γ → α → β) (g : β → δ) :
    (finMixture d fun c ↦ μ.map (f c)).map g = finMixture d fun c ↦ μ.map (g ∘ f c) := by
  simp only [map, finMixture_assoc, finMixture_pure_left, Function.comp_apply]

section Relation

variable [DecidableEq α] [DecidableEq β] {μ : FinDist α} {ν : FinDist β} {R : α → β → Prop}

/-- A supported coupling satisfies the subset inequalities. -/
private lemma sum_le_of_coupling [DecidableRel R] {γ : FinDist (α × β)}
    (hR : ∀ a b, 0 < γ (a, b) → R a b) (B : Finset β) :
    ∑ b ∈ B, γ.map Prod.snd b ≤ ∑ a with ∃ b ∈ B, R a b, γ.map Prod.fst a := by
  have hB : ∑ b ∈ B, γ.map Prod.snd b = ∑ b with b ∈ B, γ.map Prod.snd b := by simp
  rw [hB, sum_filter_map, sum_filter_map, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have h0 : 0 ≤ γ x := γ.nonneg x
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact not_lt.1 fun hx ↦ h2 ⟨x.2, h1, hR x.1 x.2 hx⟩
  · exact h0
  · exact le_rfl

/-- The subset inequalities place `ν` among the mixtures of deterministic selections. -/
private lemma isMixture_of_sum_le [DecidableRel R]
    (h : ∀ B : Finset β, ∑ b ∈ B, ν b ≤ ∑ a with ∃ b ∈ B, R a b, μ a) :
    FiniteMixture.IsMixture
      (fun f : {f : α → β // ∀ a, 0 < μ a → R a (f a)} ↦ (μ.map f.1).pmf) ν.pmf := by
  -- Every type of positive mass has a permitted outcome.
  have hex : ∀ a, 0 < μ a → ∃ b, R a b := by
    intro a ha
    by_contra ha'
    have h1 := h Finset.univ
    simp only [Finset.mem_univ, true_and] at h1
    rw [show ∑ b, ν b = 1 from ν.sum_one, ← show ∑ a, μ a = 1 from μ.sum_one] at h1
    exact h1.not_gt (Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) (Finset.mem_univ a)
      (by simpa using ha') ha fun j _ _ ↦ μ.nonneg j)
  obtain ⟨b₀, -⟩ := ν.exists_pmf_pos
  rw [FiniteMixture.isMixture_iff_forall_exists_dot_ge]
  intro w
  -- Select a permitted outcome with the largest weight.
  have hmax : ∀ a, ∃ b, (0 < μ a → R a b) ∧ ∀ c, R a c → w c ≤ w b := by
    intro a
    by_cases ha : ∃ b, R a b
    · obtain ⟨b, hb, hm⟩ := Finset.exists_max_image (Finset.univ.filter (R a)) w
        (by simpa [Finset.filter_nonempty_iff] using ha)
      exact ⟨b, fun _ ↦ by simpa using hb, fun c hc ↦ hm c (by simpa using hc)⟩
    · exact ⟨b₀, fun h0 ↦ (ha (hex a h0)).elim, fun c hc ↦ (ha ⟨c, hc⟩).elim⟩
  choose f hf hfm using hmax
  refine ⟨⟨f, hf⟩, ?_⟩
  -- In the order given by `w`, the selected outcome dominates `ν`.
  let : Preorder β := Preorder.lift w
  let : MeasurableSpace β := ⊤
  have hd : StochasticLE ν.toMeasure (μ.map f).toMeasure := by
    rw [stochasticLE_toMeasure_iff_probEvent_le]
    intro s _ hs
    rw [probEvent_eq_sum_filter, probEvent_eq_sum_filter, sum_filter_map]
    refine (h _).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ ↦ μ.nonneg a)
    intro a ha
    obtain ⟨b, hb, hab⟩ := (Finset.mem_filter.1 ha).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ a, hs (hfm a b hab) (Finset.mem_filter.1 hb).2⟩
  have he := stochasticLE_toMeasure_iff_expect_le.1 hd w fun _ _ hab ↦ hab
  simpa only [expect_eq_sum, smul_eq_mul, dotProduct, mul_comm] using he

/-- Drawing a deterministic selection independently of the type gives a supported coupling. -/
private lemma exists_coupling_of_isMixture [DecidableRel R]
    (h : FiniteMixture.IsMixture
      (fun f : {f : α → β // ∀ a, 0 < μ a → R a (f a)} ↦ (μ.map f.1).pmf) ν.pmf) :
    ∃ γ : FinDist (α × β), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      ∀ a b, 0 < γ (a, b) → R a b := by
  obtain ⟨d, hd⟩ := h
  refine ⟨finMixture d fun f ↦ μ.map fun a ↦ (a, f.1 a), ?_, ?_, fun a b hab ↦ ?_⟩
  · rw [map_finMixture_map]
    simp only [map, Function.comp_apply, finMixture_pure_right, finMixture_const]
  · rw [map_finMixture_map]
    ext b
    exact (finMixture_pmf _ _ b).trans (hd b).symm
  · rw [← pmf_eq_coe, finMixture_pmf] at hab
    obtain ⟨f, -, hf⟩ := (Finset.sum_pos_iff_of_nonneg fun f _ ↦
      mul_nonneg (d.nonneg f) (nonneg _ _)).1 hab
    have hf' := pos_of_mul_pos_right hf (d.nonneg f)
    rw [pmf_eq_coe, map_apply] at hf'
    obtain ⟨c, hc, hc0⟩ := (Finset.sum_pos_iff_of_nonneg fun c _ ↦ μ.nonneg c).1 hf'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Finset.mem_filter.1 hc).2
    exact f.2 _ hc0

/-- **Supported couplings and subset inequalities.** Some joint law has marginals `μ` and `ν` and
gives positive mass only to pairs related by `R` exactly when, for every set `B` of outcomes, `ν`
gives `B` at most the mass of the types related to some outcome in `B`. -/
theorem exists_supported_coupling_iff_sum_le [DecidableRel R] :
    (∃ γ : FinDist (α × β), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
        ∀ a b, 0 < γ (a, b) → R a b) ↔
      ∀ B : Finset β, ∑ b ∈ B, ν b ≤ ∑ a with ∃ b ∈ B, R a b, μ a := by
  refine ⟨?_, fun h ↦ exists_coupling_of_isMixture (isMixture_of_sum_le h)⟩
  rintro ⟨γ, rfl, rfl, hR⟩
  exact sum_le_of_coupling hR

/-- **Supported couplings and deterministic selections.** A supported coupling of `μ` and `ν` exists
exactly when `ν` is a mixture of the laws of `f a`, where `f` assigns a permitted outcome to every
type of positive mass. -/
theorem exists_supported_coupling_iff_isMixture [DecidableRel R] :
    (∃ γ : FinDist (α × β), γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
        ∀ a b, 0 < γ (a, b) → R a b) ↔
      FiniteMixture.IsMixture
        (fun f : {f : α → β // ∀ a, 0 < μ a → R a (f a)} ↦ (μ.map f.1).pmf) ν.pmf :=
  ⟨fun h ↦ isMixture_of_sum_le (exists_supported_coupling_iff_sum_le.1 h),
    exists_coupling_of_isMixture⟩

end Relation

/-- **Ordered couplings.** On a finite preorder, `q` first-order stochastically dominates `p`
exactly when some joint law with marginals `p` and `q` gives positive mass only to pairs
`a ≤ b`. -/
theorem stochasticLE_toMeasure_iff_exists_coupling [DecidableEq α] [Preorder α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : FinDist α} :
    StochasticLE p.toMeasure q.toMeasure ↔
      ∃ γ : FinDist (α × α), γ.map Prod.fst = p ∧ γ.map Prod.snd = q ∧
        ∀ a b, 0 < γ (a, b) → a ≤ b := by
  classical
  have hsplit (d : FinDist α) (P : α → Prop) [DecidablePred P] :
      ∑ a with P a, d a + ∑ a with ¬ P a, d a = 1 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).trans d.sum_one
  rw [exists_supported_coupling_iff_sum_le, stochasticLE_toMeasure_iff_probEvent_le]
  constructor
  · intro h B
    have h1 := h {a | ¬ ∃ b ∈ B, a ≤ b} fun a c hac ha ⟨b, hb, hcb⟩ ↦ ha ⟨b, hb, hac.trans hcb⟩
    simp only [probEvent_eq_sum_filter, Set.mem_ofPred_eq] at h1
    have h2 : ∑ b ∈ B, q b ≤ ∑ a with ∃ b ∈ B, a ≤ b, q a :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun b hb ↦ Finset.mem_filter.2 ⟨Finset.mem_univ b, b, hb, le_rfl⟩)
        fun a _ _ ↦ q.nonneg a
    linarith [hsplit p fun a ↦ ∃ b ∈ B, a ≤ b, hsplit q fun a ↦ ∃ b ∈ B, a ≤ b]
  · intro h s _ hs
    have h1 : ∑ a with a ∉ s, q a ≤ ∑ a with a ∉ s, p a := by
      refine (h (Finset.univ.filter fun a ↦ a ∉ s)).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ ?_) fun a _ _ ↦ p.nonneg a
      obtain ⟨b, hb, hab⟩ := (Finset.mem_filter.1 ha).2
      exact Finset.mem_filter.2
        ⟨Finset.mem_univ a, fun has ↦ (Finset.mem_filter.1 hb).2 (hs hab has)⟩
    rw [probEvent_eq_sum_filter, probEvent_eq_sum_filter]
    have h3 := hsplit p (· ∈ s)
    have h4 := hsplit q (· ∈ s)
    linarith

end MathEconLib.Probability.FinDist
