/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import MathEconLib.Choice.Conditions
public import Mathlib.Data.Finset.Card

/-!
# Rationalizing observed singleton refusals

Fix a baseline finite menu and fix exactly which additional contracts would be
refused when offered alone against that baseline. Under substitutes and the
law of aggregate demand, every observed fixed menu meets the baseline/refusal
set in at most the size of the baseline. A single priority/quota choice gives
the converse for any family of finite menu observations. In the pair case with
one incumbent, the accepted outside contracts are exactly the vertex covers
of the observed pair family.

This is a one-choice-function observation problem. It is not the joint buyer
completion problem in `MathEconLib.Matching.Contracts.JointPreservation`.
-/

@[expose] public section

namespace MathEconLib.Matching.ObservedContractRejections

variable {α : Type*}

section Capacity
variable [DecidableEq α]

/-- The choice must be a subset of the offered menu. -/
def IsChoice (C : Finset α → Finset α) : Prop := ∀ S, C S ⊆ S

/-- Acceptance contracts when the menu shrinks around the accepted contract. -/
def Substitutes (C : Finset α → Finset α) : Prop :=
  ∀ ⦃S T⦄, S ⊆ T → ∀ ⦃a⦄, a ∈ S → a ∈ C T → a ∈ C S

/-- Choice cardinality does not fall when the menu grows. -/
def AggregateDemand (C : Finset α → Finset α) : Prop :=
  ∀ ⦃S T⦄, S ⊆ T → (C S).card ≤ (C T).card

theorem accepted_core (C : Finset α → Finset α) (hC : IsChoice C)
    (hSUB : Substitutes C) (hLAD : AggregateDemand C) {X R : Finset α}
    (hX : C X = X)
    (hR : ∀ a ∈ R, a ∉ C (insert a X)) : C (X ∪ R) = X := by
  have hsmall : C (X ∪ R) ⊆ X := by
    intro a ha
    rcases Finset.mem_union.mp (hC _ ha) with hx | hr
    · exact hx
    · have hh : insert a X ⊆ X ∪ R := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact Finset.mem_union_right X hr
        · exact Finset.mem_union_left R hb
      exact (hR a hr (hSUB hh (Finset.mem_insert_self _ _) ha)).elim
  apply Finset.eq_of_subset_of_card_le hsmall
  simpa only [hX] using hLAD (show X ⊆ X ∪ R from fun _ h => Finset.mem_union_left _ h)

theorem observed_capacity (C : Finset α → Finset α) (hC : IsChoice C)
    (hSUB : Substitutes C) (hLAD : AggregateDemand C) {X R Y : Finset α}
    (hX : C X = X) (hY : C Y = Y)
    (hR : ∀ a ∈ R, a ∉ C (insert a X)) : (Y ∩ (X ∪ R)).card ≤ X.card := by
  have hsubY : Y ∩ (X ∪ R) ⊆ Y := Finset.inter_subset_left
  have hsubU : Y ∩ (X ∪ R) ⊆ X ∪ R := Finset.inter_subset_right
  have hr : (Y ∩ (X ∪ R)) ⊆ C (Y ∩ (X ∪ R)) := by
    intro a ha
    apply hSUB hsubY ha
    rw [hY]
    exact hsubY ha
  exact (Finset.card_le_card hr).trans
    (by simpa only [accepted_core C hC hSUB hLAD hX hR] using hLAD hsubU)

end Capacity

section Priority

variable [LinearOrder α]

/-- The number of alternatives in the menu with higher priority. -/
def rank (S : Finset α) (a : α) : ℕ := (S.filter (· < a)).card

/-- The first `k` menu entries in priority order. -/
def quotaPrefix (k : ℕ) (S : Finset α) : Finset α := S.filter (fun a => rank S a < k)

theorem rank_lt_rank {S : Finset α} {a b : α} (ha : a ∈ S) (hab : a < b) :
    rank S a < rank S b := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro c hc
    obtain ⟨hcs, hca⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hcs, hca.trans hab⟩
  · intro he
    have hx : a ∈ S.filter (· < a) := he ▸ Finset.mem_filter.mpr ⟨ha, hab⟩
    exact lt_irrefl _ (Finset.mem_filter.mp hx).2

theorem rank_lt_card {S : Finset α} {a : α} (ha : a ∈ S) : rank S a < S.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
  intro he
  have hx : a ∈ S.filter (· < a) := he.symm ▸ ha
  exact lt_irrefl _ (Finset.mem_filter.mp hx).2

theorem rank_injOn (S : Finset α) : Set.InjOn (rank S) S := by
  intro a ha b hb he
  rcases lt_trichotomy a b with h | h | h
  · exact (Nat.ne_of_lt (rank_lt_rank ha h) he).elim
  · exact h
  · exact (Nat.ne_of_lt (rank_lt_rank hb h) he.symm).elim

theorem rank_image (S : Finset α) : S.image (rank S) = Finset.range S.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro q hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_range.mpr (rank_lt_card ha)
  · rw [Finset.card_range, Finset.card_image_of_injOn (rank_injOn S)]

theorem card_prefix (k : ℕ) (S : Finset α) : (quotaPrefix k S).card = min k S.card := by
  have he : (quotaPrefix k S).image (rank S) = Finset.range (min k S.card) := by
    ext q
    constructor
    · intro hq
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨haS, hak⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_range.mpr (lt_min hak (rank_lt_card haS))
    · intro hq
      have h := Finset.mem_range.mp hq
      have hq' : q ∈ S.image (rank S) := by
        rw [rank_image]
        exact Finset.mem_range.mpr (lt_of_lt_of_le h (min_le_right _ _))
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq'
      exact Finset.mem_image.mpr ⟨a,
        Finset.mem_filter.mpr ⟨ha, lt_of_lt_of_le h (min_le_left _ _)⟩, rfl⟩
  rw [← Finset.card_range (min k S.card), ← he]
  symm
  apply Finset.card_image_of_injOn
  exact (rank_injOn S).mono (Finset.filter_subset _ _)

/-- Take all unrestricted entries and the first `k` entries in the constrained block. -/
def quotaChoice (k : ℕ) (B S : Finset α) : Finset α :=
  (S \ B) ∪ quotaPrefix k (S ∩ B)

theorem quota_isChoice (k : ℕ) (B : Finset α) : IsChoice (quotaChoice k B) := by
  intro S a ha
  rcases Finset.mem_union.mp ha with h | h
  · exact (Finset.mem_sdiff.mp h).1
  · exact Finset.inter_subset_left ((Finset.mem_filter.mp h).1)

theorem quota_substitutes (k : ℕ) (B : Finset α) : Substitutes (quotaChoice k B) := by
  intro S T hST a ha hac
  rcases Finset.mem_union.mp hac with h | h
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, (Finset.mem_sdiff.mp h).2⟩)
  · obtain ⟨hmem, hrank⟩ := Finset.mem_filter.mp h
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_inter.mpr ⟨ha, (Finset.mem_inter.mp hmem).2⟩, ?_⟩)
    apply lt_of_le_of_lt _ hrank
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hiS, hia⟩ := Finset.mem_filter.mp hi
    obtain ⟨hiS, hiB⟩ := Finset.mem_inter.mp hiS
    exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hST hiS, hiB⟩, hia⟩

theorem card_quotaChoice (k : ℕ) (B S : Finset α) :
    (quotaChoice k B S).card = (S \ B).card + min k (S ∩ B).card := by
  rw [quotaChoice, Finset.card_union_of_disjoint, card_prefix]
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact (Finset.mem_sdiff.mp ha).2 ((Finset.mem_inter.mp (Finset.mem_filter.mp hb).1).2)

theorem quota_lad (k : ℕ) (B : Finset α) : AggregateDemand (quotaChoice k B) := by
  intro S T hST
  simp only [card_quotaChoice]
  apply Nat.add_le_add
  · exact Finset.card_le_card (Finset.sdiff_subset_sdiff_left B hST)
  · apply min_le_min_left
    exact Finset.card_le_card (Finset.inter_subset_inter_right hST)

theorem quota_ir_of_card {k : ℕ} {B S : Finset α} (h : (S ∩ B).card ≤ k) :
    quotaChoice k B S = S := by
  apply Finset.eq_of_subset_of_card_le (quota_isChoice k B S)
  rw [card_quotaChoice, min_eq_right h, Finset.card_sdiff_add_card_inter]

/-- Removing only rejected entries does not change the choice. -/
def Irrelevance (C : Finset α → Finset α) : Prop :=
  ∀ ⦃S T⦄, C T ⊆ S → S ⊆ T → C S = C T

omit [LinearOrder α] in
theorem irrelevance_of_substitutes_lad {C : Finset α → Finset α}
    (hSUB : Substitutes C) (hLAD : AggregateDemand C) : Irrelevance C := by
  intro S T hCS hST
  exact (Finset.eq_of_subset_of_card_le (fun _ ha => hSUB hST (hCS ha) ha) (hLAD hST)).symm

theorem quota_refusal_iff {X R : Finset α}
    (hBefore : ∀ x ∈ X, ∀ r ∈ R, x < r) {a : α} (ha : a ∉ X) :
    a ∉ quotaChoice X.card (X ∪ R) (insert a X) ↔ a ∈ R := by
  constructor
  · intro hno
    by_contra hR
    apply hno
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,
      fun h => (Finset.mem_union.mp h).elim ha hR⟩)
  · intro har hChosen
    rcases Finset.mem_union.mp hChosen with hfree | hquota
    · exact (Finset.mem_sdiff.mp hfree).2 (Finset.mem_union_right _ har)
    · have hcap := (Finset.mem_filter.mp hquota).2
      have hrank : X.card ≤ rank ((insert a X) ∩ (X ∪ R)) a := by
        apply Finset.card_le_card
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem hx, Finset.mem_union_left _ hx⟩, hBefore x hx a har⟩
      exact (not_lt_of_ge hrank) hcap

/-- Exact extension test at a fixed baseline. The linear order represents a priority
that places baseline contracts ahead of the prescribed refusals. -/
theorem rationalizable_refusals_iff (X R : Finset α) (Menus : Set (Finset α))
    (hBefore : ∀ x ∈ X, ∀ r ∈ R, x < r) :
    (∃ C : Finset α → Finset α,
      IsChoice C ∧ Substitutes C ∧ AggregateDemand C ∧ Irrelevance C ∧
      C X = X ∧ (∀ Y ∈ Menus, C Y = Y) ∧
      ∀ a ∉ X, a ∉ C (insert a X) ↔ a ∈ R) ↔
    ∀ Y ∈ Menus, (Y ∩ (X ∪ R)).card ≤ X.card := by
  constructor
  · rintro ⟨C, hC, hSUB, hLAD, _, hX, hY, hR⟩ Y hy
    apply observed_capacity C hC hSUB hLAD hX (hY Y hy)
    intro a ha
    have hn : a ∉ X := fun hx => lt_irrefl a (hBefore a hx a ha)
    exact (hR a hn).mpr ha
  · intro h
    refine ⟨quotaChoice X.card (X ∪ R), quota_isChoice _ _, quota_substitutes _ _,
      quota_lad _ _, irrelevance_of_substitutes_lad (quota_substitutes _ _) (quota_lad _ _),
      quota_ir_of_card (Finset.card_le_card Finset.inter_subset_left), ?_, ?_⟩
    · exact fun Y hy => quota_ir_of_card (h Y hy)
    · exact fun _ ha => quota_refusal_iff hBefore ha

end Priority

/-- With one incumbent and a dataset of two-contract outcomes, possible blocker
sets (against the incumbent, on the tested vertices) are exactly vertex covers. -/
theorem pair_observations_iff_vertex_cover (V Z : Finset ℕ) (Menus : Set (Finset ℕ))
    (hV : 0 ∉ V) (hZ : Z ⊆ V)
    (hPair : ∀ Y ∈ Menus, Y ⊆ V ∧ Y.card = 2) :
    (∃ C : Finset ℕ → Finset ℕ,
      IsChoice C ∧ Substitutes C ∧ AggregateDemand C ∧ Irrelevance C ∧
      C {0} = {0} ∧ (∀ Y ∈ Menus, C Y = Y) ∧
      ∀ a ∈ V, a ∈ C {0, a} ↔ a ∈ Z) ↔
    ∀ Y ∈ Menus, ∃ a ∈ Y, a ∈ Z := by
  classical
  constructor
  · rintro ⟨C, hC, hSUB, hLAD, _, hX, hY, hTest⟩ Y hy
    have hYV := (hPair Y hy).1
    have hcard := (hPair Y hy).2
    by_contra hno
    have hR : ∀ a ∈ Y, a ∉ C (insert a ({0} : Finset ℕ)) := by
      intro a ha hca
      have he : insert a ({0} : Finset ℕ) = {0, a} := Finset.pair_comm _ _
      exact hno ⟨a, ha, (hTest a (hYV ha)).mp (he ▸ hca)⟩
    have hh := observed_capacity C hC hSUB hLAD hX (hY Y hy) hR
    rw [Finset.inter_eq_left.mpr (show Y ⊆ {0} ∪ Y from fun _ h => Finset.mem_union_right _ h),
      hcard, Finset.card_singleton] at hh
    omega
  · intro hCover
    let R := V \ Z
    have hp : ∀ x ∈ ({0} : Finset ℕ), ∀ r ∈ R, x < r := by
      intro x hx r hr
      rw [Finset.mem_singleton.mp hx]
      exact Nat.pos_of_ne_zero (fun h0 => hV (h0 ▸ (Finset.mem_sdiff.mp hr).1))
    have hcap : ∀ Y ∈ Menus, (Y ∩ (({0} : Finset ℕ) ∪ R)).card ≤ ({0} : Finset ℕ).card := by
      intro Y hy
      obtain ⟨a, ha, haz⟩ := hCover Y hy
      have ha0 : a ≠ 0 := fun h0 => hV (h0 ▸ hZ haz)
      have hs : Y ∩ (({0} : Finset ℕ) ∪ R) ⊆ Y.erase a := by
        intro i hi
        obtain ⟨hiy, hiR⟩ := Finset.mem_inter.mp hi
        apply Finset.mem_erase.mpr
        refine ⟨fun he => ?_, hiy⟩
        subst i
        rcases Finset.mem_union.mp hiR with h0 | hR
        · exact ha0 (Finset.mem_singleton.mp h0)
        · exact (Finset.mem_sdiff.mp hR).2 haz
      exact (Finset.card_le_card hs).trans
        (by rw [Finset.card_erase_of_mem ha, (hPair Y hy).2, Finset.card_singleton])
    obtain ⟨C, hC, hSUB, hLAD, hIRC, hX, hY, hR⟩ :=
      (rationalizable_refusals_iff {0} R Menus hp).mpr hcap
    refine ⟨C, hC, hSUB, hLAD, hIRC, hX, hY, ?_⟩
    intro a ha
    have hn : a ∉ ({0} : Finset ℕ) := fun h => hV (Finset.mem_singleton.mp h ▸ ha)
    have he : insert a ({0} : Finset ℕ) = {0, a} := Finset.pair_comm _ _
    specialize hR a hn
    rw [he] at hR
    simpa only [R, Finset.mem_sdiff, ha, true_and, not_not] using not_congr hR

section NativeChoice

open MathEconLib.Choice

/-- A native choice from a finite menu is finite. -/
theorem finite_choice (C : ChoiceFunction α) (S : Finset α) :
    (C (S : Set α)).Finite :=
  S.finite_toSet.subset (C.choose_subset _)

/-- Restrict a native choice function to finite menus without altering the selected set. -/
noncomputable def menuChoice (C : ChoiceFunction α) (S : Finset α) : Finset α :=
  (finite_choice C S).toFinset

/-- The finite-menu adapter preserves pointwise acceptance. -/
@[simp] theorem mem_menuChoice (C : ChoiceFunction α) (S : Finset α) (a : α) :
    a ∈ menuChoice C S ↔ a ∈ C (S : Set α) :=
  (finite_choice C S).mem_toFinset

/-- The finite-menu adapter preserves cardinality. -/
theorem card_menuChoice (C : ChoiceFunction α) (S : Finset α) :
    (menuChoice C S).card = (C (S : Set α)).ncard :=
  (Set.ncard_eq_toFinset_card _ (finite_choice C S)).symm

/-- A native choice function selects only offered contracts on finite menus. -/
theorem menuChoice_isChoice (C : ChoiceFunction α) : IsChoice (menuChoice C) := by
  intro S a ha
  exact C.choose_subset _ ((mem_menuChoice C S a).mp ha)

/-- Native substitutability implies finite-menu contraction of acceptance. -/
theorem menuChoice_substitutes (C : ChoiceFunction α) (hC : C.Substitutable) :
    Substitutes (menuChoice C) := by
  intro S T hST a ha hca
  exact (mem_menuChoice C S a).mpr
    (hC.mem_of_subset (fun _ h => hST h) ((mem_menuChoice C T a).mp hca) ha)

/-- Native size monotonicity gives the law of aggregate demand on finite menus. -/
theorem menuChoice_aggregateDemand (C : ChoiceFunction α) (hC : C.SizeMonotone) :
    AggregateDemand (menuChoice C) := by
  intro S T hST
  simp only [card_menuChoice]
  exact hC.ncard_le_of_finite T.finite_toSet (fun _ h => hST h)

variable [DecidableEq α]

/-- Observed singleton refusals imply the capacity bound for native choices. -/
theorem observed_capacity_of_choiceFunction (C : ChoiceFunction α)
    (hSUB : C.Substitutable) (hLAD : C.SizeMonotone) {X R Y : Finset α}
    (hX : C (X : Set α) = X) (hY : C (Y : Set α) = Y)
    (hR : ∀ a ∈ R, a ∉ C (↑(insert a X) : Set α)) :
    (Y ∩ (X ∪ R)).card ≤ X.card := by
  have hx : menuChoice C X = X := by
    ext a
    simp only [mem_menuChoice, hX, Finset.mem_coe]
  have hy : menuChoice C Y = Y := by
    ext a
    simp only [mem_menuChoice, hY, Finset.mem_coe]
  exact observed_capacity (menuChoice C) (menuChoice_isChoice C)
    (menuChoice_substitutes C hSUB) (menuChoice_aggregateDemand C hLAD) hx hy
    (fun a ha hb => hR a ha ((mem_menuChoice C _ a).mp hb))

end NativeChoice

section Hypergraph

variable [LinearOrder α]

private theorem paddedCapacity_iff {X V Z P E : Finset α}
    (hXV : Disjoint X V) (hP : P ⊆ X) (hE : E ⊆ V)
    (hsize : P.card + E.card = X.card + 1) :
    ((P ∪ E) ∩ (X ∪ (V \ Z))).card ≤ X.card ↔ ∃ a ∈ E, a ∈ Z := by
  have hd : Disjoint P (E \ Z) :=
    Finset.disjoint_left.mpr fun _ hpx hEZ =>
      Finset.disjoint_left.mp hXV (hP hpx) (hE (Finset.mem_sdiff.mp hEZ).1)
  have he : (P ∪ E) ∩ (X ∪ (V \ Z)) = P ∪ (E \ Z) := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp ha
      rcases Finset.mem_union.mp ha with hpa | hea
      · exact Finset.mem_union_left _ hpa
      · rcases Finset.mem_union.mp hb with hxa | hva
        · exact (Finset.disjoint_left.mp hXV hxa (hE hea)).elim
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hea, (Finset.mem_sdiff.mp hva).2⟩)
    · intro ha
      rcases Finset.mem_union.mp ha with hpa | hea
      · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hpa, Finset.mem_union_left _ (hP hpa)⟩
      · obtain ⟨hh, hn⟩ := Finset.mem_sdiff.mp hea
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hh,
          Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hE hh, hn⟩)⟩
  rw [he, Finset.card_union_of_disjoint hd]
  constructor
  · intro h
    obtain ⟨a, ha, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (E \ Z).card < E.card by omega)
    refine ⟨a, ha, ?_⟩
    by_contra hnz
    exact hn (Finset.mem_sdiff.mpr ⟨ha, hnz⟩)
  · rintro ⟨a, ha, hz⟩
    have h : (E \ Z).card < E.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      intro heq
      exact (Finset.mem_sdiff.mp (heq.symm ▸ ha)).2 hz
    omega

/-- Any bounded-rank hypergraph on alternatives is representable by individually
rational observations. Each edge contributes one observation with baseline padding.
The feasible blocker sets are exactly its transversals. -/
theorem hypergraph_blockers_realization
    (X V : Finset α) (Edges : Set (Finset α))
    (hBefore : ∀ x ∈ X, ∀ a ∈ V, x < a)
    (hEdges : ∀ E ∈ Edges, E ⊆ V ∧ 1 ≤ E.card ∧ E.card ≤ X.card + 1) :
    ∃ Menus : Set (Finset α),
      (∀ Y ∈ Menus, Y.card = X.card + 1) ∧
      ∀ Z ⊆ V,
        (∃ C : Finset α → Finset α,
          IsChoice C ∧ Substitutes C ∧ AggregateDemand C ∧ Irrelevance C ∧
          C X = X ∧ (∀ Y ∈ Menus, C Y = Y) ∧
          ∀ a ∈ V, a ∈ C (insert a X) ↔ a ∈ Z) ↔
        ∀ E ∈ Edges, ∃ a ∈ E, a ∈ Z := by
  classical
  have hXV : Disjoint X V :=
    Finset.disjoint_left.mpr fun a hx hv => lt_irrefl a (hBefore a hx a hv)
  have hPad : ∀ E : Finset α, E ∈ Edges →
      ∃ P ⊆ X, P.card + E.card = X.card + 1 := by
    intro E hE
    obtain ⟨_, hne, hle⟩ := hEdges E hE
    obtain ⟨P, hP, hc⟩ := Finset.exists_subset_card_eq
      (s := X) (n := X.card + 1 - E.card) (by omega)
    exact ⟨P, hP, by omega⟩
  choose pad hpadSub hpadCard using hPad
  let Menus : Set (Finset α) := {Y | ∃ (E : Finset α) (h : E ∈ Edges),
    Y = pad E h ∪ E}
  refine ⟨Menus, ?_, ?_⟩
  · rintro Y ⟨E, hE, rfl⟩
    have hd : Disjoint (pad E hE) E := Finset.disjoint_left.mpr
      fun _ hpa hea => Finset.disjoint_left.mp hXV (hpadSub E hE hpa) ((hEdges E hE).1 hea)
    rw [Finset.card_union_of_disjoint hd, hpadCard E hE]
  · intro Z hZ
    constructor
    · rintro ⟨C, hC, hSUB, hLAD, _, hX, hMenu, hTest⟩ E hE
      have hR : ∀ a ∈ V \ Z, a ∉ C (insert a X) := by
        intro a ha h
        obtain ⟨hv, hz⟩ := Finset.mem_sdiff.mp ha
        exact hz ((hTest a hv).mp h)
      exact (paddedCapacity_iff hXV (hpadSub E hE) (hEdges E hE).1 (hpadCard E hE)).mp
        (observed_capacity C hC hSUB hLAD hX (hMenu _ ⟨E, hE, rfl⟩) hR)
    · intro hHit
      have hCap : ∀ Y ∈ Menus, (Y ∩ (X ∪ (V \ Z))).card ≤ X.card := by
        rintro _ ⟨E, hE, rfl⟩
        exact (paddedCapacity_iff hXV (hpadSub E hE) (hEdges E hE).1 (hpadCard E hE)).mpr
          (hHit E hE)
      obtain ⟨C, hC, hSUB, hLAD, hIRC, hX, hY, hR⟩ :=
        (rationalizable_refusals_iff X (V \ Z) Menus
          (fun x hx a ha => hBefore x hx a (Finset.mem_sdiff.mp ha).1)).mpr hCap
      refine ⟨C, hC, hSUB, hLAD, hIRC, hX, hY, ?_⟩
      intro a ha
      have hn : a ∉ X := fun hx => Finset.disjoint_left.mp hXV hx ha
      simpa only [Finset.mem_sdiff, ha, true_and, not_not] using not_congr (hR a hn)

/-- The rank bound `E.card ≤ X.card + 1` in `hypergraph_blockers_realization`
is sharp for a fixed baseline: no family of observed menus, of any sizes,
realizes a single edge with `X.card + 2` vertices as the exact blocker
condition. The empty blocker set forces some menu to violate the capacity
bound, while each singleton blocker set forces that menu to contain the
whole edge and to meet the bound after deleting any one of its vertices. -/
theorem hypergraph_rank_bound_sharp
    (X V E : Finset α)
    (hBefore : ∀ x ∈ X, ∀ a ∈ V, x < a) (hE : E ⊆ V)
    (hcard : E.card = X.card + 2) :
    ¬ ∃ Menus : Set (Finset α),
      ∀ Z ⊆ V,
        (∃ C : Finset α → Finset α,
          IsChoice C ∧ Substitutes C ∧ AggregateDemand C ∧ Irrelevance C ∧
          C X = X ∧ (∀ Y ∈ Menus, C Y = Y) ∧
          ∀ a ∈ V, a ∈ C (insert a X) ↔ a ∈ Z) ↔
        ∃ a ∈ E, a ∈ Z := by
  classical
  rintro ⟨Menus, hMenus⟩
  have hXV : Disjoint X V :=
    Finset.disjoint_left.mpr fun a hx hv => lt_irrefl a (hBefore a hx a hv)
  -- Each singleton blocker set is feasible, so every menu meets capacity
  -- against `X ∪ (V \ {a})`.
  have hcap_single : ∀ a ∈ E, ∀ Y ∈ Menus,
      (Y ∩ (X ∪ (V \ {a}))).card ≤ X.card := by
    intro a ha Y hY
    obtain ⟨C, hC, hSUB, hLAD, _, hX, hMenu, hTest⟩ :=
      (hMenus {a} (Finset.singleton_subset_iff.mpr (hE ha))).mpr
        ⟨a, ha, Finset.mem_singleton_self a⟩
    refine observed_capacity C hC hSUB hLAD hX (hMenu Y hY) ?_
    intro b hb hmem
    exact (Finset.mem_sdiff.mp hb).2 ((hTest b (Finset.mem_sdiff.mp hb).1).mp hmem)
  -- The empty blocker set is infeasible, so some menu violates capacity
  -- against `X ∪ V`; otherwise the priority quota would rationalize it.
  obtain ⟨Y, hY, hYcard⟩ : ∃ Y ∈ Menus, X.card < (Y ∩ (X ∪ V)).card := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨C, hC, hSUB, hLAD, hIRC, hX, hMenu, hR⟩ :=
      (rationalizable_refusals_iff X V Menus hBefore).mpr hcon
    obtain ⟨a, -, ha⟩ := (hMenus ∅ (Finset.empty_subset V)).mp
      ⟨C, hC, hSUB, hLAD, hIRC, hX, hMenu, fun a haV => by
        have hn : a ∉ X := fun hx => Finset.disjoint_left.mp hXV hx haV
        constructor
        · intro hmem
          exact absurd hmem ((hR a hn).mpr haV)
        · intro h
          exact absurd h (Finset.notMem_empty a)⟩
    exact Finset.notMem_empty a ha
  -- That menu contains the whole edge: deleting a vertex outside the menu
  -- would leave the capacity violation unchanged.
  have hEY : E ⊆ Y := by
    intro a ha
    by_contra haY
    have hcap := hcap_single a ha Y hY
    have heq : Y ∩ (X ∪ (V \ {a})) = Y ∩ (X ∪ V) := by
      ext b
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hb, hx | ⟨hv, -⟩⟩
        · exact ⟨hb, Or.inl hx⟩
        · exact ⟨hb, Or.inr hv⟩
      · rintro ⟨hb, hx | hv⟩
        · exact ⟨hb, Or.inl hx⟩
        · exact ⟨hb, Or.inr ⟨hv, fun h => haY (h ▸ hb)⟩⟩
    rw [heq] at hcap
    omega
  -- But deleting one edge vertex from the menu drops its counted part by
  -- exactly one, so capacity there bounds the whole counted part by
  -- `X.card + 1`, contradicting `E.card = X.card + 2`.
  obtain ⟨a, ha⟩ : E.Nonempty := Finset.card_pos.mp (by omega)
  have hmem : a ∈ Y ∩ (X ∪ V) :=
    Finset.mem_inter.mpr ⟨hEY ha, Finset.mem_union_right X (hE ha)⟩
  have herase : Y ∩ (X ∪ (V \ {a})) = (Y ∩ (X ∪ V)).erase a := by
    ext b
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro ⟨hb, hx | ⟨hv, hne⟩⟩
      · refine ⟨fun h => ?_, hb, Or.inl hx⟩
        exact Finset.disjoint_left.mp hXV (h ▸ hx) (hE ha)
      · exact ⟨hne, hb, Or.inr hv⟩
    · rintro ⟨hne, hb, hx | hv⟩
      · exact ⟨hb, Or.inl hx⟩
      · exact ⟨hb, Or.inr ⟨hv, hne⟩⟩
  have hcap := hcap_single a ha Y hY
  rw [herase, Finset.card_erase_of_mem hmem] at hcap
  have hsub : E ⊆ Y ∩ (X ∪ V) :=
    fun b hb => Finset.mem_inter.mpr ⟨hEY hb, Finset.mem_union_right X (hE hb)⟩
  have hle := Finset.card_le_card hsub
  omega

/-- The nonemptiness hypothesis on edges is also necessary: no family of
observed menus realizes the empty edge, since the blocker set `V` itself is
always rationalizable by the priority quota (capacity against `X` alone)
but never hits the empty edge. -/
theorem empty_edge_not_realizable
    (X V : Finset α) (hBefore : ∀ x ∈ X, ∀ a ∈ V, x < a) :
    ¬ ∃ Menus : Set (Finset α),
      ∀ Z ⊆ V,
        (∃ C : Finset α → Finset α,
          IsChoice C ∧ Substitutes C ∧ AggregateDemand C ∧ Irrelevance C ∧
          C X = X ∧ (∀ Y ∈ Menus, C Y = Y) ∧
          ∀ a ∈ V, a ∈ C (insert a X) ↔ a ∈ Z) ↔
        ∃ a ∈ (∅ : Finset α), a ∈ Z := by
  classical
  rintro ⟨Menus, hMenus⟩
  have hXV : Disjoint X V :=
    Finset.disjoint_left.mpr fun a hx hv => lt_irrefl a (hBefore a hx a hv)
  obtain ⟨C, hC, hSUB, hLAD, hIRC, hX, hMenu, hR⟩ :=
    (rationalizable_refusals_iff X ∅ Menus (by simp)).mpr (fun Y _ => by
      refine (Finset.card_le_card ?_).trans (le_refl X.card)
      intro b hb
      exact (Finset.mem_union.mp (Finset.mem_inter.mp hb).2).elim id
        (fun h => absurd h (Finset.notMem_empty b)))
  obtain ⟨a, ha, -⟩ := (hMenus V (Finset.Subset.refl V)).mp
    ⟨C, hC, hSUB, hLAD, hIRC, hX, hMenu, fun a haV => by
      have hn : a ∉ X := fun hx => Finset.disjoint_left.mp hXV hx haV
      constructor
      · intro _
        exact haV
      · intro _
        by_contra hmem
        exact Finset.notMem_empty a ((hR a hn).mp hmem)⟩
  exact Finset.notMem_empty a ha

end Hypergraph

end MathEconLib.Matching.ObservedContractRejections
