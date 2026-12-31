/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Preferences.Complete
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Basic

/-!
# Limited-consideration preference profiles and aggregation rules

When agents have limited attention or limited consideration, an unconsidered alternative is not
ranked below the considered set: pairs involving an unconsidered alternative are simply left
incomparable. This module defines profiles of incomplete preferences (`Preference X`), bounded and
exact-capacity consideration domains, and aggregation axioms for rules that may output either a
complete or an incomplete social preference.

## Main definitions

* `IncompleteProfile N X`: an incomplete preference (`Preference X`) for each agent `i : N`.
* `IncompleteSocialWelfareFunction D`: an aggregation rule returning a transitive (possibly
  incomplete) social preference on each admissible profile in `D`.
* `Comparable`, `Incomparable`: comparability and incomparability of two alternatives under a
  `Preference X`.
* `considerationPreference C R`: restrict a preference `R` to pairs inside a consideration set `C`,
  leaving all non-reflexive comparisons outside `C` incomparable.
* `incomparablePreference`: the trivial preference leaving every distinct pair incomparable.
* `singlePairPreference x y`: the preference that strictly ranks `y` above `x` and leaves every
  other distinct pair incomparable.
* `boundedConsiderationProfiles N X k`: profiles in which each agent only compares alternatives
  within some finite consideration set of cardinality at most `k`.
* `exactCapacityLinearProfiles N X k`: profiles in which each agent linearly ranks a finite
  consideration set of exact cardinality `k` and leaves all other distinct pairs incomparable.
* `incompleteSupporters`: the agents who strictly prefer `x` to `y` at an incomplete profile.
* `IsIncompletePareto`, `IsInformedPareto`, `IsIncompleteIIA`, `IsIncompleteAnonymous`,
  `IsIncompleteNeutral`, `IsIncompleteDictator`, `IsIncompleteDictatorial`, `IsSocialComplete`:
  social choice axioms for incomplete-preference aggregation.

## References

* K. J. Arrow, *Social Choice and Individual Values* (1951, 2nd ed. 1963)
* M. S. Pini, F. Rossi, K. B. Venable, and T. Walsh, *Aggregating Partially Ordered Preferences*,
  Journal of Logic and Computation **19** (2009), 475–502
* A. Sen, *The Impossibility of a Paretian Liberal*, Journal of Political Economy **78** (1970),
  152–157
-/

@[expose] public section

namespace MathEconLib.SocialChoice

open MathEconLib.Preferences

universe u v w

variable {N : Type u} {X : Type v}

/-- A profile of possibly incomplete individual preferences on `X`. -/
abbrev IncompleteProfile (N : Type u) (X : Type v) : Type (max u v) :=
  N → Preference X

namespace IncompleteProfile

/-- Reindex agents along `g : M → N`. -/
def reindexAgents {M : Type w} (P : IncompleteProfile N X) (g : M → N) :
    IncompleteProfile M X :=
  fun j => P (g j)

@[simp]
theorem reindexAgents_apply {M : Type w} (P : IncompleteProfile N X) (g : M → N) (j : M) :
    P.reindexAgents g j = P (g j) := rfl

/-- Relabel alternatives along `f : Y → X` for every agent. -/
def comap {Y : Type w} (P : IncompleteProfile N X) (f : Y → X) :
    IncompleteProfile N Y :=
  fun i => (P i).comap f

@[simp]
theorem comap_apply {Y : Type w} (P : IncompleteProfile N X) (f : Y → X) (i : N) :
    P.comap f i = (P i).comap f := rfl

end IncompleteProfile

/-- An aggregation rule mapping each incomplete profile in `D` to a transitive (possibly
incomplete) social preference. -/
abbrev IncompleteSocialWelfareFunction (D : Set (IncompleteProfile N X)) : Type (max u v) :=
  {P // P ∈ D} → Preference X

/-- Embed a complete-output aggregation rule into `IncompleteSocialWelfareFunction D`. -/
def ofCompleteRule {D : Set (IncompleteProfile N X)}
    (F : {P // P ∈ D} → CompletePreference X) : IncompleteSocialWelfareFunction D :=
  fun P => (F P).toPreference

@[simp]
theorem ofCompleteRule_apply {D : Set (IncompleteProfile N X)}
    (F : {P // P ∈ D} → CompletePreference X) (P : {P // P ∈ D}) :
    ofCompleteRule F P = (F P).toPreference := rfl

/-- Two alternatives are comparable under `R` if at least one weak comparison holds. -/
def Comparable (R : Preference X) (x y : X) : Prop :=
  x ≼[R] y ∨ y ≼[R] x

/-- Two alternatives are incomparable under `R` if neither weak comparison holds. -/
def Incomparable (R : Preference X) (x y : X) : Prop :=
  ¬ x ≼[R] y ∧ ¬ y ≼[R] x

theorem incomparable_iff_not_comparable (R : Preference X) (x y : X) :
    Incomparable R x y ↔ ¬ Comparable R x y := by
  simp [Incomparable, Comparable, not_or]

theorem incomparable_symm {R : Preference X} {x y : X} (h : Incomparable R x y) :
    Incomparable R y x :=
  ⟨h.2, h.1⟩

theorem comparable_symm {R : Preference X} {x y : X} (h : Comparable R x y) :
    Comparable R y x :=
  h.symm

/-- Restrict a preference `R` to a consideration set `C`: pairs inside `C` keep their comparison
under `R`, while distinct alternatives outside `C × C` become incomparable. -/
def considerationPreference (C : Set X) (R : Preference X) : Preference X where
  le x y := x = y ∨ (x ∈ C ∧ y ∈ C ∧ x ≼[R] y)
  isPreorder :=
    { refl := fun _ => Or.inl rfl
      trans := by
        intro x y z hxy hyz
        rcases hxy with rfl | ⟨hx, hy, hxy⟩
        · exact hyz
        · rcases hyz with rfl | ⟨_, hz, hyz⟩
          · exact Or.inr ⟨hx, hy, hxy⟩
          · exact Or.inr ⟨hx, hz, R.le_trans hxy hyz⟩ }

@[simp]
theorem considerationPreference_le_iff {C : Set X} {R : Preference X} {x y : X} :
    x ≼[considerationPreference C R] y ↔ x = y ∨ (x ∈ C ∧ y ∈ C ∧ x ≼[R] y) :=
  Iff.rfl

theorem considerationPreference_lt_iff {C : Set X} {R : Preference X} {x y : X} :
    x ≺[considerationPreference C R] y ↔ x ∈ C ∧ y ∈ C ∧ x ≺[R] y := by
  constructor
  · rintro ⟨hxy, hyx⟩
    rcases hxy with rfl | ⟨hx, hy, hle⟩
    · exact (hyx (Or.inl rfl)).elim
    · exact ⟨hx, hy, hle, fun h => hyx (Or.inr ⟨hy, hx, h⟩)⟩
  · rintro ⟨hx, hy, hle, hnle⟩
    refine ⟨Or.inr ⟨hx, hy, hle⟩, ?_⟩
    rintro (rfl | ⟨_, _, h⟩)
    · exact hnle (R.le_refl y)
    · exact hnle h

theorem considerationPreference_incomparable_of_not_mem_right {C : Set X} {R : Preference X}
    {x y : X} (hxy : x ≠ y) (hy : y ∉ C) :
    Incomparable (considerationPreference C R) x y := by
  constructor
  · rintro (rfl | ⟨_, hy', _⟩)
    · exact hxy rfl
    · exact hy hy'
  · rintro (rfl | ⟨hy', _, _⟩)
    · exact hxy rfl
    · exact hy hy'

theorem considerationPreference_antisymm {C : Set X} {R : Preference X} [Std.Antisymm R.le] :
    Std.Antisymm (considerationPreference C R).le := by
  refine ⟨fun x y hxy hyx => ?_⟩
  rcases hxy with rfl | ⟨_, _, hxy⟩
  · rfl
  · rcases hyx with rfl | ⟨_, _, hyx⟩
    · rfl
    · exact antisymm hxy hyx

/-- The trivial preference leaving every pair of distinct alternatives incomparable. -/
def incomparablePreference : Preference X where
  le u v := u = v
  isPreorder :=
    { refl := fun _ => rfl
      trans := fun _ _ _ huv hvw => huv.trans hvw }

@[simp]
theorem incomparablePreference_le_iff {u v : X} :
    u ≼[(incomparablePreference : Preference X)] v ↔ u = v :=
  Iff.rfl

theorem not_incomparablePreference_lt (u v : X) :
    ¬ (u ≺[(incomparablePreference : Preference X)] v) := by
  rintro ⟨rfl, h⟩
  exact h rfl

/-- The incomplete preference that strictly prefers `y` to `x` and leaves every other pair of
distinct alternatives incomparable. -/
def singlePairPreference (x y : X) : Preference X where
  le u v := u = v ∨ (u = x ∧ v = y)
  isPreorder :=
    { refl := fun _ => Or.inl rfl
      trans := by
        intro u v w huv hvw
        rcases huv with rfl | ⟨rfl, rfl⟩
        · exact hvw
        · rcases hvw with rfl | ⟨_, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩ }

@[simp]
theorem singlePairPreference_le_iff {x y u v : X} :
    u ≼[singlePairPreference x y] v ↔ u = v ∨ (u = x ∧ v = y) :=
  Iff.rfl

theorem singlePairPreference_lt {x y : X} (hxy : x ≠ y) :
    x ≺[singlePairPreference x y] y := by
  refine ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩
  rintro (h | ⟨h, _⟩)
  · exact hxy h.symm
  · exact hxy h.symm

theorem singlePairPreference_incomparable {x y u v : X} (huv : u ≠ v)
    (h₁ : ¬ (u = x ∧ v = y)) (h₂ : ¬ (v = x ∧ u = y)) :
    Incomparable (singlePairPreference x y) u v := by
  constructor
  · rintro (rfl | h)
    · exact huv rfl
    · exact h₁ h
  · rintro (rfl | h)
    · exact huv rfl
    · exact h₂ h

theorem singlePairPreference_incomparable_of_ne {x y u v : X} (huv : u ≠ v)
    (h : (u ≠ x ∧ u ≠ y) ∨ (v ≠ x ∧ v ≠ y)) :
    Incomparable (singlePairPreference x y) u v := by
  refine singlePairPreference_incomparable huv ?_ ?_
  · rintro ⟨rfl, rfl⟩
    rcases h with ⟨hux, _⟩ | ⟨_, hvy⟩
    · exact hux rfl
    · exact hvy rfl
  · rintro ⟨rfl, rfl⟩
    rcases h with ⟨_, huy⟩ | ⟨hvx, _⟩
    · exact huy rfl
    · exact hvx rfl

theorem singlePairPreference_antisymm (x y : X) :
    Std.Antisymm (singlePairPreference x y).le := by
  refine ⟨fun u v huv hvu => ?_⟩
  rcases huv with rfl | ⟨rfl, rfl⟩
  · rfl
  · rcases hvu with h | ⟨h, _⟩
    · exact h.symm
    · exact h.symm

/-- Profiles where every agent has consideration capacity at most `k`: all comparisons between
distinct alternatives occur within a finite consideration set of cardinality at most `k`. -/
def boundedConsiderationProfiles (N : Type u) (X : Type v) (k : ℕ) :
    Set (IncompleteProfile N X) :=
  {P | ∀ i, ∃ C : Finset X, C.card ≤ k ∧
    ∀ x y, x ≠ y → x ≼[P i] y → x ∈ C ∧ y ∈ C}

/-- Profiles where every agent linearly ranks a finite consideration set of exact cardinality `k`
and leaves all other distinct pairs incomparable. -/
def exactCapacityLinearProfiles (N : Type u) (X : Type v) (k : ℕ) :
    Set (IncompleteProfile N X) :=
  {P | ∀ i, ∃ C : Finset X, C.card = k ∧ Std.Antisymm (P i).le ∧
    (∀ x ∈ C, ∀ y ∈ C, x ≼[P i] y ∨ y ≼[P i] x) ∧
    (∀ x y, x ≠ y → x ≼[P i] y → x ∈ C ∧ y ∈ C)}

theorem exactCapacityLinearProfiles_subset_boundedConsiderationProfiles (k : ℕ) :
    exactCapacityLinearProfiles N X k ⊆ boundedConsiderationProfiles N X k := by
  intro P hP i
  obtain ⟨C, hcard, _, _, hmem⟩ := hP i
  exact ⟨C, hcard.le, hmem⟩

theorem boundedConsiderationProfiles_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    boundedConsiderationProfiles N X k₁ ⊆ boundedConsiderationProfiles N X k₂ := by
  intro P hP i
  obtain ⟨C, hcard, hmem⟩ := hP i
  exact ⟨C, hcard.trans hk, hmem⟩

theorem reindexAgents_mem_boundedConsiderationProfiles {M : Type w} {k : ℕ}
    {P : IncompleteProfile N X} (hP : P ∈ boundedConsiderationProfiles N X k) (g : M → N) :
    P.reindexAgents g ∈ boundedConsiderationProfiles M X k :=
  fun j => hP (g j)

theorem comap_mem_boundedConsiderationProfiles {k : ℕ}
    {P : IncompleteProfile N X} (hP : P ∈ boundedConsiderationProfiles N X k) (τ : X ≃ X) :
    P.comap τ.symm ∈ boundedConsiderationProfiles N X k := by
  classical
  intro i
  obtain ⟨C, hcard, hmem⟩ := hP i
  refine ⟨C.map τ.toEmbedding, ?_, ?_⟩
  · simpa using hcard
  · intro x y hxy hle
    have hneq : τ.symm x ≠ τ.symm y := fun h => hxy (τ.symm.injective h)
    obtain ⟨hx, hy⟩ := hmem (τ.symm x) (τ.symm y) hneq hle
    exact ⟨Finset.mem_map.2 ⟨τ.symm x, hx, τ.apply_symm_apply x⟩,
      Finset.mem_map.2 ⟨τ.symm y, hy, τ.apply_symm_apply y⟩⟩

open Classical in
/-- The agents who strictly prefer `x` to `y` at an incomplete profile `P`. -/
noncomputable def incompleteSupporters [Fintype N] (P : IncompleteProfile N X) (x y : X) :
    Finset N :=
  Finset.univ.filter fun i => y ≺[P i] x

@[simp]
theorem mem_incompleteSupporters [Fintype N] {P : IncompleteProfile N X} {x y : X} {i : N} :
    i ∈ incompleteSupporters P x y ↔ y ≺[P i] x := by
  classical
  simp [incompleteSupporters]

theorem card_incompleteSupporters_reindexAgents [Fintype N] (σ : N ≃ N)
    (P : IncompleteProfile N X) (x y : X) :
    (incompleteSupporters (P.reindexAgents σ) x y).card = (incompleteSupporters P x y).card := by
  classical
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simpa [mem_incompleteSupporters] using hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simpa [mem_incompleteSupporters] using hj

theorem incompleteSupporters_comap [Fintype N] {Y : Type w}
    (P : IncompleteProfile N X) (f : Y → X) (x y : Y) :
    incompleteSupporters (P.comap f) x y = incompleteSupporters P (f x) (f y) := by
  ext i
  simp [mem_incompleteSupporters, Preference.lt]

section Axioms

variable {D : Set (IncompleteProfile N X)}

/-- Unanimous weak Pareto: if every agent strictly prefers `x` to `y`, then society does too. -/
def IsIncompletePareto (F : IncompleteSocialWelfareFunction D) : Prop :=
  ∀ (P : {P // P ∈ D}) (x y : X), (∀ i, y ≺[P.1 i] x) → y ≺[F P] x

/-- Informed (active-voter) Pareto: if at least one agent strictly prefers `x` to `y` and every
agent who compares `x` and `y` strictly prefers `x` to `y`, then society strictly prefers `x`
to `y`. -/
def IsInformedPareto (F : IncompleteSocialWelfareFunction D) : Prop :=
  ∀ (P : {P // P ∈ D}) (x y : X),
    (∃ i, y ≺[P.1 i] x) →
    (∀ i, Comparable (P.1 i) x y → y ≺[P.1 i] x) →
    y ≺[F P] x

/-- Informed Pareto implies unanimous weak Pareto on any nonempty electorate. -/
theorem IsInformedPareto.isIncompletePareto [Nonempty N]
    {F : IncompleteSocialWelfareFunction D} (h : IsInformedPareto F) :
    IsIncompletePareto F := by
  intro P x y hall
  obtain ⟨i₀⟩ := ‹Nonempty N›
  exact h P x y ⟨i₀, hall i₀⟩ (fun i _ => hall i)

/-- Independence of irrelevant alternatives for incomplete profiles: the agents' comparisons of
`x` and `y` (including whether they are incomparable) fix society's comparison of `x` and `y`. -/
def IsIncompleteIIA (F : IncompleteSocialWelfareFunction D) : Prop :=
  ∀ (P Q : {P // P ∈ D}) (x y : X),
    (∀ i, (y ≼[P.1 i] x ↔ y ≼[Q.1 i] x) ∧ (x ≼[P.1 i] y ↔ x ≼[Q.1 i] y)) →
      (y ≼[F P] x ↔ y ≼[F Q] x)

/-- Anonymity: permuting the agents leaves society's preference unchanged. -/
def IsIncompleteAnonymous (F : IncompleteSocialWelfareFunction D) : Prop :=
  ∀ (σ : N ≃ N) (P : {P // P ∈ D}) (hσ : P.1.reindexAgents σ ∈ D), F ⟨_, hσ⟩ = F P

/-- Neutrality: relabelling the alternatives by `τ` relabels society's preference by `τ`. -/
def IsIncompleteNeutral (F : IncompleteSocialWelfareFunction D) : Prop :=
  ∀ (τ : X ≃ X) (P : {P // P ∈ D}) (hτ : P.1.comap τ.symm ∈ D) (x y : X),
    y ≼[F ⟨_, hτ⟩] x ↔ τ.symm y ≼[F P] τ.symm x

/-- Agent `i` is a dictator for `F` if every strict preference of `i` becomes a strict social
preference. -/
def IsIncompleteDictator (F : IncompleteSocialWelfareFunction D) (i : N) : Prop :=
  ∀ (P : {P // P ∈ D}) (x y : X), x ≺[P.1 i] y → x ≺[F P] y

/-- `F` is dictatorial if some agent is a dictator. -/
def IsIncompleteDictatorial (F : IncompleteSocialWelfareFunction D) : Prop :=
  ∃ i, IsIncompleteDictator F i

/-- Society's output is complete at every admissible profile. -/
def IsSocialComplete (F : IncompleteSocialWelfareFunction D) : Prop :=
  ∀ P : {P // P ∈ D}, Std.Total (F P).le

theorem isSocialComplete_ofCompleteRule (F : {P // P ∈ D} → CompletePreference X) :
    IsSocialComplete (ofCompleteRule F) :=
  fun P => (F P).isTotal

/-- An anonymous rule cannot be dictatorial whenever the domain is closed under permuting agents
and allows two distinct voters to hold opposite strict preferences on any pair of distinct
alternatives. -/
theorem IsIncompleteAnonymous.not_isIncompleteDictatorial [Nontrivial N] [Nontrivial X]
    {F : IncompleteSocialWelfareFunction D} (hA : IsIncompleteAnonymous F)
    (hClosed : ∀ (σ : N ≃ N) {P}, P ∈ D → P.reindexAgents σ ∈ D)
    (hOpp : ∀ {i j : N}, i ≠ j → ∀ {x y : X}, x ≠ y →
      ∃ P ∈ D, x ≺[P i] y ∧ y ≺[P j] x) :
    ¬ IsIncompleteDictatorial F := by
  classical
  rintro ⟨i, hi⟩
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨P, hP, hixy, hjyx⟩ := hOpp hji.symm hxy
  have hswap := hClosed (Equiv.swap i j) hP
  have hrev := hi ⟨P.reindexAgents (Equiv.swap i j), hswap⟩ y x (by
    change y ≺[P ((Equiv.swap i j) i)] x
    rw [Equiv.swap_apply_left]
    exact hjyx)
  rw [hA (Equiv.swap i j) ⟨P, hP⟩ hswap] at hrev
  exact (F ⟨P, hP⟩).lt_asymm (hi ⟨P, hP⟩ x y hixy) hrev

end Axioms

end MathEconLib.SocialChoice
