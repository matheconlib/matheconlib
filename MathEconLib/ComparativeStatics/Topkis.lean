/-
Copyright (c) 2026 Sven Benson, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson, Yuanhongde Wang
-/
module

public import MathEconLib.ComparativeStatics.MilgromShannon

/-!
# Cardinal conditions for monotone comparative statics

Topkis (1978) gives cardinal conditions for maximizers to rise with a parameter: the objective is
supermodular in the action and has increasing differences in the action and the parameter.
Milgrom and Shannon (1994) replace them by the ordinal conditions `Quasisupermodular` and
`SingleCrossing` of `MathEconLib.ComparativeStatics.MilgromShannon`. This file shows that the
cardinal conditions imply the ordinal ones, and composes the implications with the sufficiency
half of Milgrom and Shannon (1994, Theorem 4) in `MilgromShannon`. Their Theorem 5 states
the real-valued cardinal result and credits Topkis.

Values lie in an ordered cancellative additive commutative monoid, such as `ℝ` or `ℤ`.
Supermodularity of `u : X → V` on a lattice `X` is the inequality
`u x + u y ≤ u (x ⊔ y) + u (x ⊓ y)`, and `f : X → T → V` has increasing differences when
`f y t + f x t' ≤ f y t' + f x t` for `x ≤ y` and `t ≤ t'`. When `V` is an ordered additive group,
this says `f y t - f x t ≤ f y t' - f x t'`. Both conditions are stated as hypotheses, in the
additive form already used in `MathEconLib.Matching.Contracts.RosterSupermodular`; this file
introduces no new definitions.

## Main statements

* `quasisupermodular_ofUtility_of_supermodular`: a supermodular objective is quasisupermodular.
* `singleCrossing_ofUtility_of_increasingDifferences`: increasing differences give the single
  crossing property.
* `strongSetLE_ofValue_sub_iff`: on a chain, characterize rising maximizers under all common
  charges by menu order and increasing differences on the overlap.
* `increasingDifferences_of_supermodular_prod`: supermodularity on the product lattice `X × T`
  gives increasing differences.
* `strongSetLE_ofValue_of_supermodular`: under supermodularity in the action and increasing
  differences, maximizers rise in the strong set order with the parameter and the feasible set.
* `strongSetLE_ofValue_of_supermodular_prod`: the same conclusion from supermodularity on
  `X × T`.
* `monotone_of_ofValue_eq_singleton_of_supermodular`: unique maximizers rise with the parameter.
* `supermodular_of_isGreatest_image`: attained partial maximization preserves supermodularity
  when the feasible graph is a sublattice.
* `supermodular_of_isLUB_image`: the analogous supremal-value result for ordered additive
  groups without assuming attainment (Topkis 1998, Theorem 2.7.6).

## Implementation notes

The value order may be partial. Maximizers weakly beat every feasible alternative. Ties are
retained and the strong set comparison holds vacuously if either maximizer set is empty.
Both ordinal conditions are preserved by order embeddings, including strictly increasing
transformations of real-valued objectives. Strict monotonicity alone can introduce comparisons
between previously incomparable values.

The library's `SingleCrossing.strict` propagates a strict preference to a strict preference.
The paper's separate strict single crossing condition takes a weak preference to a strict
preference when both the action and parameter comparisons are strict. Strictly increasing
differences on strictly ordered pairs suffice. The Boolean test has gains of 2 and then 1,
so it satisfies that stronger crossing condition even though increasing differences fail.

## References

Donald M. Topkis (1978), *Minimizing a Submodular Function on a Lattice*, *Operations Research*
**26**(2), 305–321. [DOI: 10.1287/opre.26.2.305](https://doi.org/10.1287/opre.26.2.305).

Donald M. Topkis (1998), *Supermodularity and Complementarity*, Princeton University Press,
Section 2.7.2, Theorem 2.7.6 (preservation under maximization).
[DOI: 10.1515/9781400822539](https://doi.org/10.1515/9781400822539).

Paul Milgrom and Chris Shannon (1994), *Monotone Comparative Statics*, *Econometrica* **62**(1),
157–180. [DOI: 10.2307/2951479](https://doi.org/10.2307/2951479).

The ordinal results used here are in `MathEconLib.ComparativeStatics.MilgromShannon`, by Arthur
Freitas Ramos, David Barros Hulak, and Ruy Jose Guerra Barretto de Queiroz.

## Tags

monotone comparative statics, supermodularity, increasing differences, Topkis
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics

open Preferences Choice

variable {X T V : Type*} [AddCommMonoid V] [PartialOrder V] [IsOrderedCancelAddMonoid V]

/-- A supermodular objective is quasisupermodular: from `u x + u y ≤ u (x ⊔ y) + u (x ⊓ y)`, a
weak (strict) gain from `x ⊓ y` to `x` gives a weak (strict) gain from `y` to `x ⊔ y`. -/
theorem quasisupermodular_ofUtility_of_supermodular [Lattice X] {u : X → V}
    (hu : ∀ x y, u x + u y ≤ u (x ⊔ y) + u (x ⊓ y)) :
    Quasisupermodular (Preference.ofUtility u) := by
  rw [quasisupermodular_ofUtility_iff]
  refine ⟨fun x y h ↦ ?_, fun x y h ↦ ?_⟩
  · refine le_of_add_le_add_left (a := u (x ⊓ y)) ?_
    calc u (x ⊓ y) + u y ≤ u x + u y := by gcongr
      _ ≤ u (x ⊔ y) + u (x ⊓ y) := hu x y
      _ = u (x ⊓ y) + u (x ⊔ y) := add_comm _ _
  · refine lt_of_add_lt_add_left (a := u (x ⊓ y)) ?_
    calc u (x ⊓ y) + u y < u x + u y := by gcongr
      _ ≤ u (x ⊔ y) + u (x ⊓ y) := hu x y
      _ = u (x ⊓ y) + u (x ⊔ y) := add_comm _ _

/-- Increasing differences give the single crossing property: if `x ≤ y`, `t ≤ t'`, and
`f y t + f x t' ≤ f y t' + f x t`, then a weak (strict) preference for `y` over `x` at `t`
persists at `t'`. -/
theorem singleCrossing_ofUtility_of_increasingDifferences [Preorder X] [Preorder T]
    {f : X → T → V}
    (hf : ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f y t + f x t' ≤ f y t' + f x t) :
    SingleCrossing fun t ↦ Preference.ofUtility (f · t) := by
  rw [singleCrossing_ofUtility_iff]
  refine ⟨fun x y t t' hxy ht h ↦ ?_, fun x y t t' hxy ht h ↦ ?_⟩
  · refine le_of_add_le_add_right (a := f x t) ?_
    calc f x t' + f x t = f x t + f x t' := add_comm _ _
      _ ≤ f y t + f x t' := by gcongr
      _ ≤ f y t' + f x t := hf hxy ht
  · refine lt_of_add_lt_add_right (a := f x t) ?_
    calc f x t' + f x t = f x t + f x t' := add_comm _ _
      _ < f y t + f x t' := by gcongr
      _ ≤ f y t' + f x t := hf hxy ht

omit [IsOrderedCancelAddMonoid V] in
/-- Supermodularity on the product lattice `X × T` gives increasing differences in `(x; t)`. -/
theorem increasingDifferences_of_supermodular_prod [Lattice X] [Lattice T] {g : X × T → V}
    (hg : ∀ p q, g p + g q ≤ g (p ⊔ q) + g (p ⊓ q)) ⦃x y : X⦄ ⦃t t' : T⦄ (hxy : x ≤ y)
    (ht : t ≤ t') : g (y, t) + g (x, t') ≤ g (y, t') + g (x, t) := by
  have h := hg (y, t) (x, t')
  rwa [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.mpr hxy, sup_eq_right.mpr ht,
    inf_eq_right.mpr hxy, inf_eq_left.mpr ht] at h

/-- For two fixed menus on a chain, maximizers rise under **every common action charge**
exactly when the menus are strongly ordered and the payoff change is monotone on their
intersection. Thus increasing differences need only be checked on jointly feasible actions.
Charges may have either sign, and neither menu needs to attain a maximum for every charge. -/
theorem strongSetLE_ofValue_sub_iff {W : Type*} [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] [LinearOrder X] {u v : X → W} {S T : Set X} :
    (∀ c : X → W, StrongSetLE (ChoiceFunction.ofValue (fun z ↦ u z - c z) S)
      (ChoiceFunction.ofValue (fun z ↦ v z - c z) T)) ↔
      StrongSetLE S T ∧ MonotoneOn (fun z ↦ v z - u z) (S ∩ T) := by
  constructor
  · intro h
    classical
    -- Cap the two net payoffs at 0 and k, binding at x and y respectively.
    have expose {x y : X} (hx : x ∈ S) (hy : y ∈ T) (hyx : y ≤ x) (k : W)
        (hkx : x ∈ T → v x - u x ≤ k) (hky : y ∈ S → k ≤ v y - u y) :
        y ∈ S ∧ x ∈ T ∧ v y - u y ≤ k := by
      let c (z : X) :=
        if z ∈ S then
          if z ∈ T then max (u z) (v z - k) else u z
        else v z - k
      have cx : c x = u x := by
        by_cases ht : x ∈ T
        · simp [c, hx, ht, max_eq_left (sub_le_comm.mp (hkx ht))]
        · simp [c, hx, ht]
      have cy : c y = v y - k := by
        by_cases hs : y ∈ S
        · simp [c, hs, hy, max_eq_right (le_sub_comm.mp (hky hs))]
        · simp [c, hs]
      have hux : x ∈ ChoiceFunction.ofValue (fun z ↦ u z - c z) S := by
        rw [ChoiceFunction.mem_ofValue, isMaxOn_iff]
        refine ⟨hx, fun z hz ↦ ?_⟩
        rw [cx, sub_self, sub_nonpos]
        by_cases ht : z ∈ T <;> simp [c, hz, ht]
      have hvy : y ∈ ChoiceFunction.ofValue (fun z ↦ v z - c z) T := by
        rw [ChoiceFunction.mem_ofValue, isMaxOn_iff]
        refine ⟨hy, fun z hz ↦ ?_⟩
        rw [cy, sub_sub_cancel, sub_le_comm]
        by_cases hs : z ∈ S <;> simp [c, hs, hz]
      have hswap := h c hux hvy
      rw [inf_eq_right.mpr hyx, sup_eq_left.mpr hyx] at hswap
      simp only [ChoiceFunction.mem_ofValue, isMaxOn_iff] at hswap
      have he := hswap.1.2 x hx
      rw [cx, sub_self, sub_nonneg, cy, sub_le_comm] at he
      exact ⟨hswap.1.1, hswap.2.1, he⟩
    constructor
    · intro x hx y hy
      rcases le_total x y with hxy | hyx
      · rw [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy]
        exact ⟨hx, hy⟩
      rw [inf_eq_right.mpr hyx, sup_eq_left.mpr hyx]
      -- If either cross-membership fails, only one constraint on k remains.
      by_cases hxt : x ∈ T
      · refine ⟨?_, hxt⟩
        by_contra hys
        have hf := expose hx hy hyx (v x - u x) (fun _ ↦ le_rfl) (by simp [hys])
        exact hys hf.1
      · have hf := expose hx hy hyx (v y - u y) (by simp [hxt]) (fun _ ↦ le_rfl)
        exact ⟨hf.1, hf.2.1⟩
    · intro y hy x hx hyx
      rcases le_total (v y - u y) (v x - u x) with hle | hge
      · exact hle
      exact (expose hx.1 hy.2 hyx (v x - u x) (fun _ ↦ le_rfl) (fun _ ↦ hge)).2.2
  · rintro ⟨hST, hmono⟩ c x hx y hy
    rcases le_total x y with hxy | hyx
    · rw [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy]
      exact ⟨hx, hy⟩
    -- A reversed pair must be feasible on both menus and tied under both net payoffs.
    rw [inf_eq_right.mpr hyx, sup_eq_left.mpr hyx]
    simp only [ChoiceFunction.mem_ofValue, isMaxOn_iff] at hx hy ⊢
    have hmem := hST hx.1 hy.1
    rw [inf_eq_right.mpr hyx, sup_eq_left.mpr hyx] at hmem
    have hd : (v y - c y) - (u y - c y) ≤ (v x - c x) - (u x - c x) := by
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      exact hmono ⟨hmem.1, hy.1⟩ ⟨hx.1, hmem.2⟩ hyx
    refine ⟨⟨hmem.1, fun z hz ↦ (hx.2 z hz).trans ?_⟩,
      ⟨hmem.2, fun z hz ↦ (hy.2 z hz).trans ?_⟩⟩
    · exact (sub_le_sub_iff_left _).mp (hd.trans (sub_le_sub_right (hy.2 x hmem.2) _))
    · exact (sub_le_sub_iff_right _).mp (hd.trans (sub_le_sub_left (hx.2 y hmem.1) _))

section Lattice

variable [Lattice X] [Preorder T]

/-- **Topkis's theorem via Milgrom and Shannon.** If `f · t` is supermodular for every `t` and
`f` has increasing differences, then maximizers rise in the strong set order as the parameter and
the feasible set rise. Existence of maximizers is not assumed. -/
theorem strongSetLE_ofValue_of_supermodular {f : X → T → V}
    (hsup : ∀ t x y, f x t + f y t ≤ f (x ⊔ y) t + f (x ⊓ y) t)
    (hid : ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f y t + f x t' ≤ f y t' + f x t)
    {t t' : T} (ht : t ≤ t') {S S' : Set X} (hS : StrongSetLE S S') :
    StrongSetLE (ChoiceFunction.ofValue (f · t) S) (ChoiceFunction.ofValue (f · t') S') :=
  strongSetLE_ofValue (fun t ↦ quasisupermodular_ofUtility_of_supermodular (hsup t))
    (singleCrossing_ofUtility_of_increasingDifferences hid) ht hS

/-- Under supermodularity in the action and increasing differences, suppose every feasible set
`S t` has the unique maximizer `x t`, and the feasible sets rise in the strong set order with the
parameter. Then `x` is monotone. -/
theorem monotone_of_ofValue_eq_singleton_of_supermodular {f : X → T → V}
    (hsup : ∀ t x y, f x t + f y t ≤ f (x ⊔ y) t + f (x ⊓ y) t)
    (hid : ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f y t + f x t' ≤ f y t' + f x t)
    {S : T → Set X} (hS : ∀ ⦃t t' : T⦄, t ≤ t' → StrongSetLE (S t) (S t')) {x : T → X}
    (hx : ∀ t, ChoiceFunction.ofValue (f · t) (S t) = {x t}) : Monotone x :=
  monotone_of_maximizers_eq_singleton
    (fun t ↦ quasisupermodular_ofUtility_of_supermodular (hsup t))
    (singleCrossing_ofUtility_of_increasingDifferences hid) hS hx

end Lattice

/-- **Topkis's theorem for a jointly supermodular objective.** If `g` is supermodular on the
product lattice `X × T`, then maximizers of `g (·, t)` rise in the strong set order as the
parameter and the feasible set rise. Existence of maximizers is not assumed. -/
theorem strongSetLE_ofValue_of_supermodular_prod [Lattice X] [Lattice T] {g : X × T → V}
    (hg : ∀ p q, g p + g q ≤ g (p ⊔ q) + g (p ⊓ q)) {t t' : T} (ht : t ≤ t') {S S' : Set X}
    (hS : StrongSetLE S S') :
    StrongSetLE (ChoiceFunction.ofValue (fun x ↦ g (x, t)) S)
      (ChoiceFunction.ofValue (fun x ↦ g (x, t')) S') := by
  refine strongSetLE_ofValue_of_supermodular (f := fun x t ↦ g (x, t)) (fun t x y ↦ ?_)
    (fun _ _ _ _ hxy ht ↦ increasingDifferences_of_supermodular_prod hg hxy ht) ht hS
  simpa only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_idem, inf_idem] using hg (x, t) (y, t)


private theorem le_add_of_feasible [Lattice X] [Lattice T] {g : X × T → V}
    {S : T → Set X} (hS : IsSublattice {p : X × T | p.1 ∈ S p.2})
    (hg : ∀ p q : X × T, p.1 ∈ S p.2 → q.1 ∈ S q.2 →
      g p + g q ≤ g (p ⊔ q) + g (p ⊓ q))
    {v : T → V} (hv : ∀ t, v t ∈ upperBounds ((fun x ↦ g (x, t)) '' S t))
    {s t : T} {x y : X} (hx : x ∈ S s) (hy : y ∈ S t) :
    g (x, s) + g (y, t) ≤ v (s ⊔ t) + v (s ⊓ t) := by
  refine (hg (x, s) (y, t) hx hy).trans (add_le_add ?_ ?_)
  · exact (hv (s ⊔ t)) ⟨x ⊔ y, hS.supClosed (a := (x, s)) (b := (y, t)) hx hy, rfl⟩
  · exact (hv (s ⊓ t)) ⟨x ⊓ y, hS.infClosed (a := (x, s)) (b := (y, t)) hx hy, rfl⟩

/-- Partial maximization preserves supermodularity when the feasible graph is a sublattice.
For example, optimizing operating decisions leaves complementary investment decisions
complementary. Menus may depend on the investments. Only feasible pairs need to satisfy the
payoff inequality, and the optimum need not be unique. -/
theorem supermodular_of_isGreatest_image [Lattice X] [Lattice T] {g : X × T → V}
    {S : T → Set X} (hS : IsSublattice {p : X × T | p.1 ∈ S p.2})
    (hg : ∀ p q : X × T, p.1 ∈ S p.2 → q.1 ∈ S q.2 →
      g p + g q ≤ g (p ⊔ q) + g (p ⊓ q))
    {v : T → V} (hv : ∀ t, IsGreatest ((fun x ↦ g (x, t)) '' S t) (v t)) (s t : T) :
    v s + v t ≤ v (s ⊔ t) + v (s ⊓ t) := by
  obtain ⟨x, hx, hxs⟩ := (hv s).1
  obtain ⟨y, hy, hyt⟩ := (hv t).1
  rw [← hxs, ← hyt]
  exact le_add_of_feasible hS hg (fun u ↦ (hv u).isLUB.1) hx hy

/-- Supermodularity also passes to supremal values when the operating decision need not
attain its optimum. For group-valued payoffs, subtraction lets us take the two least upper
bounds separately, without topology or an approximating sequence. -/
theorem supermodular_of_isLUB_image {W : Type*} [AddCommGroup W] [PartialOrder W]
    [IsOrderedAddMonoid W] [Lattice X] [Lattice T] {g : X × T → W}
    {S : T → Set X} (hS : IsSublattice {p : X × T | p.1 ∈ S p.2})
    (hg : ∀ p q : X × T, p.1 ∈ S p.2 → q.1 ∈ S q.2 →
      g p + g q ≤ g (p ⊔ q) + g (p ⊓ q))
    {v : T → W} (hv : ∀ t, IsLUB ((fun x ↦ g (x, t)) '' S t) (v t)) (s t : T) :
    v s + v t ≤ v (s ⊔ t) + v (s ⊓ t) := by
  apply le_sub_iff_add_le.mp
  apply (hv s).2
  rintro _ ⟨x, hx, rfl⟩
  apply le_sub_iff_add_le.mpr
  apply le_sub_iff_add_le'.mp
  apply (hv t).2
  rintro _ ⟨y, hy, rfl⟩
  exact le_sub_iff_add_le'.mpr (le_add_of_feasible hS hg (fun u ↦ (hv u).1) hx hy)

end MathEconLib.ComparativeStatics
