/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.SocialChoice.LimitedConsideration
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Tauto

/-!
# Arrow aggregation under limited consideration

On complete preference profiles with at least three alternatives and finitely many voters,
Arrow's theorem forces dictatorship. Under true limited consideration—where each agent ranks only
alternatives inside a consideration set and leaves pairs involving unconsidered alternatives
incomparable—dictatorship is **not** the outcome. Instead, the axioms split sharply depending on
whether society must output a complete ranking and which Pareto condition is imposed:

1. **No complete social welfare function (total impossibility).** Whenever a domain contains
   unanimous pairwise comparisons on a triple `{a, b, c}` that leave the third alternative
   unconsidered (`PairOmissionRich`), **no** complete, transitive social welfare function satisfies
   unanimous weak Pareto and IIA—not even a dictatorship, and even with a single voter. This holds
   on `boundedConsiderationProfiles N X k` for every `k ≥ 2`, on `exactCapacityLinearProfiles N X k`
   for every `2 ≤ k < |X|`, and on all incomplete preference profiles `Set.univ`.
2. **Total impossibility under informed Pareto, even without completeness.** Strengthening weak
   Pareto to informed (active-voter) Pareto rules out even incomplete transitive social preferences:
   with three distinct voters, a Sen-style consideration cycle fails without IIA; with two voters
   and IIA, transitivity still fails.
3. **Incomplete social rules with majority allowing (possibility).** Allowing society to output an
   incomplete `Preference X` under unanimous weak Pareto restores anonymous, neutral, IIA,
   nondictatorial aggregation. At consideration capacity `k = 2`, strict supporters of any two
   distinct non-trivial pairs are disjoint, so every quota rule with `2 * q > |N|`—and in
   particular **simple majority** (`2 * supporters > |N|`)—is automatically a transitive,
   antisymmetric `Preference X` for arbitrary alternative sets `X`. Moreover, any quota with
   `3 * q > |N|` eliminates all simple directed cycles of length at least three, independent of
   `|X|`. For arbitrary capacity `k`, unanimity (and nonempty oligarchies) still yields an
   incomplete Pareto, IIA rule.

## Main definitions

* `HasUnanimousOmission`, `PairOmissionRich`: minimal domain condition for the tournament-parity
  impossibility theorem.
* `capacityTwoQuotaRule`, `capacityTwoMajorityRule`: transitive, antisymmetric incomplete social
  welfare functions on capacity-2 limited-consideration profiles.
* `quotaStrict`: strict `q`-quota comparison on incomplete profiles.
* `oligarchyIncompleteRule`, `unanimityIncompleteRule`: incomplete Pareto-preserving aggregation
  rules for arbitrary capacity.

## Main statements

* `not_isSocialComplete_of_pairOmissionRich`, `not_exists_completeRule_boundedConsideration`,
  `not_exists_completeRule_exactCapacityLinear`, `not_exists_completeRule_univ`: total
  impossibility of complete social welfare functions under limited consideration.
* `not_isInformedPareto_of_three_voters`, `not_isInformedPareto_of_isIncompleteIIA`: total
  impossibility under informed Pareto even without social completeness.
* `exists_majority_incompleteRule_capacityTwo`: anonymous, neutral, Pareto, IIA, nondictatorial
  simple-majority aggregation at capacity `2`.
* `not_simple_cycle_quotaStrict_of_capacity_two`: cycle-freeness of `q`-quota comparisons at
  capacity `2` whenever `3 * q > |N|`.
* `exists_unanimity_incompleteRule_boundedConsideration`: anonymous, neutral, Pareto, IIA,
  nondictatorial unanimity aggregation for arbitrary capacity `k ≥ 2`.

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

universe u v

variable {N : Type u} {X : Type v}

/-! ### Part 1: Total impossibility of complete social welfare functions -/

/-- The domain `D` contains a profile where every agent strictly prefers `v` to `u` while leaving
both `{u, w}` and `{v, w}` incomparable. -/
def HasUnanimousOmission (D : Set (IncompleteProfile N X)) (u v w : X) : Prop :=
  ∃ P ∈ D, ∀ i, u ≺[P i] v ∧ Incomparable (P i) u w ∧ Incomparable (P i) v w

/-- A domain is pair-omission rich on `{a, b, c}` if every ordered pair in `{a, b, c}` can be
unanimously ranked while the third alternative is left incomparable by every agent. -/
structure PairOmissionRich (D : Set (IncompleteProfile N X)) (a b c : X) : Prop where
  /-- Unanimous `a ≺ b` with `c` omitted. -/
  ab : HasUnanimousOmission D a b c
  /-- Unanimous `b ≺ a` with `c` omitted. -/
  ba : HasUnanimousOmission D b a c
  /-- Unanimous `b ≺ c` with `a` omitted. -/
  bc : HasUnanimousOmission D b c a
  /-- Unanimous `c ≺ b` with `a` omitted. -/
  cb : HasUnanimousOmission D c b a
  /-- Unanimous `c ≺ a` with `b` omitted. -/
  ca : HasUnanimousOmission D c a b
  /-- Unanimous `a ≺ c` with `b` omitted. -/
  ac : HasUnanimousOmission D a c b

theorem HasUnanimousOmission.mono {D₁ D₂ : Set (IncompleteProfile N X)} (hsub : D₁ ⊆ D₂)
    {u v w : X} (h : HasUnanimousOmission D₁ u v w) : HasUnanimousOmission D₂ u v w := by
  obtain ⟨P, hP, hprop⟩ := h
  exact ⟨P, hsub hP, hprop⟩

theorem PairOmissionRich.mono {D₁ D₂ : Set (IncompleteProfile N X)} (hsub : D₁ ⊆ D₂)
    {a b c : X} (h : PairOmissionRich D₁ a b c) : PairOmissionRich D₂ a b c where
  ab := h.ab.mono hsub
  ba := h.ba.mono hsub
  bc := h.bc.mono hsub
  cb := h.cb.mono hsub
  ca := h.ca.mono hsub
  ac := h.ac.mono hsub

private theorem singlePairPreference_mem_boundedConsideration {k : ℕ} (hk : 2 ≤ k) (u v : X) :
    (fun _ : N => singlePairPreference u v) ∈ boundedConsiderationProfiles N X k := by
  classical
  intro _
  refine ⟨{u, v}, Finset.card_le_two.trans hk, ?_⟩
  intro x y hxy hle
  rcases hle with rfl | ⟨rfl, rfl⟩
  · exact (hxy rfl).elim
  · simp

private theorem hasUnanimousOmission_boundedConsideration {k : ℕ} (hk : 2 ≤ k)
    {u v w : X} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    HasUnanimousOmission (boundedConsiderationProfiles N X k) u v w := by
  refine ⟨fun _ => singlePairPreference u v,
    singlePairPreference_mem_boundedConsideration hk u v, fun _ => ?_⟩
  exact ⟨singlePairPreference_lt huv,
    singlePairPreference_incomparable_of_ne huw (Or.inr ⟨huw.symm, hvw.symm⟩),
    singlePairPreference_incomparable_of_ne hvw (Or.inr ⟨huw.symm, hvw.symm⟩)⟩

/-- Any capacity-`k` bounded-consideration domain with `k ≥ 2` is pair-omission rich on every
triple of distinct alternatives. -/
theorem pairOmissionRich_boundedConsiderationProfiles {k : ℕ} (hk : 2 ≤ k)
    {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    PairOmissionRich (boundedConsiderationProfiles N X k) a b c where
  ab := hasUnanimousOmission_boundedConsideration hk hab hac hbc
  ba := hasUnanimousOmission_boundedConsideration hk hab.symm hbc hac
  bc := hasUnanimousOmission_boundedConsideration hk hbc hab.symm hac.symm
  cb := hasUnanimousOmission_boundedConsideration hk hbc.symm hac.symm hab.symm
  ca := hasUnanimousOmission_boundedConsideration hk hac.symm hbc.symm hab
  ac := hasUnanimousOmission_boundedConsideration hk hac hab hbc.symm

/-- The unrestricted domain of all incomplete preference profiles is pair-omission rich on every
triple of distinct alternatives. -/
theorem pairOmissionRich_univ {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    PairOmissionRich (Set.univ : Set (IncompleteProfile N X)) a b c :=
  (pairOmissionRich_boundedConsiderationProfiles (N := N) (k := 2) le_rfl hab hac hbc).mono
    (Set.subset_univ _)

private theorem exists_exactCapacityLinear_omitting [Fintype X] {k : ℕ} (hk : 2 ≤ k)
    (hklt : k < Fintype.card X) {u v w : X} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ R : Preference X,
      (∃ C : Finset X, C.card = k ∧ Std.Antisymm R.le ∧
        (∀ x ∈ C, ∀ y ∈ C, x ≼[R] y ∨ y ≼[R] x) ∧
        (∀ x y, x ≠ y → x ≼[R] y → x ∈ C ∧ y ∈ C)) ∧
      u ≺[R] v ∧ Incomparable R u w ∧ Incomparable R v w := by
  classical
  let T : Finset X := Finset.univ.erase w
  have hTcard : T.card = Fintype.card X - 1 := by
    simp [T]
  have huv_sub : ({u, v} : Finset X) ⊆ T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_erase.2 ⟨huw, Finset.mem_univ _⟩
    · exact Finset.mem_erase.2 ⟨hvw, Finset.mem_univ _⟩
  have hcard_sdiff : k - 2 ≤ (T \ {u, v}).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 huv_sub, Finset.card_pair huv, hTcard]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard_sdiff
  let C : Finset X := {u, v} ∪ S
  have hdisj : Disjoint ({u, v} : Finset X) S :=
    Finset.disjoint_left.2 fun z hz hzS => (Finset.mem_sdiff.1 (hSsub hzS)).2 hz
  have hCcard : C.card = k := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair huv, hScard]
    omega
  have huC : u ∈ C := Finset.mem_union_left _ (by simp)
  have hvC : v ∈ C := Finset.mem_union_left _ (by simp)
  have hwC : w ∉ C := by
    intro hw
    rcases Finset.mem_union.1 hw with hw' | hw'
    · exact (Finset.mem_erase.1 (huv_sub hw')).1 rfl
    · exact (Finset.mem_erase.1 (Finset.mem_sdiff.1 (hSsub hw')).1).1 rfl
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let score : X → ℕ := fun z =>
    if z = v then Fintype.card X + 1
    else if z = u then Fintype.card X
    else (e z).val
  have hscore_inj : Function.Injective score := by
    intro x y hxy
    by_cases hxv : x = v <;> by_cases hyv : y = v
    · exact hxv.trans hyv.symm
    · exfalso
      by_cases hyu : y = u
      · simp only [score, hxv, hyu, huv, ↓reduceIte] at hxy
        omega
      · have hy_lt : (e y).val < Fintype.card X := (e y).isLt
        simp only [score, hxv, hyv, hyu, ↓reduceIte] at hxy
        omega
    · exfalso
      by_cases hxu : x = u
      · simp only [score, hyv, hxu, huv, ↓reduceIte] at hxy
        omega
      · have hx_lt : (e x).val < Fintype.card X := (e x).isLt
        simp only [score, hxv, hyv, hxu, ↓reduceIte] at hxy
        omega
    · by_cases hxu : x = u <;> by_cases hyu : y = u
      · exact hxu.trans hyu.symm
      · exfalso
        have hy_lt : (e y).val < Fintype.card X := (e y).isLt
        simp only [score, hyv, hxu, hyu, huv, ↓reduceIte] at hxy
        omega
      · exfalso
        have hx_lt : (e x).val < Fintype.card X := (e x).isLt
        simp only [score, hxv, hxu, hyu, huv, ↓reduceIte] at hxy
        omega
      · simp only [score, hxv, hyv, hxu, hyu, ↓reduceIte] at hxy
        exact e.injective (Fin.ext hxy)
  let base : Preference X :=
    { le := fun x y => score x ≤ score y
      isPreorder := { refl := fun _ => le_rfl, trans := fun _ _ _ => le_trans } }
  have : Std.Antisymm base.le := ⟨fun x y hxy hyx => hscore_inj (le_antisymm hxy hyx)⟩
  let R : Preference X := considerationPreference (C : Set X) base
  refine ⟨R, ⟨C, hCcard, considerationPreference_antisymm, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx y hy
    rcases le_total (score x) (score y) with h | h
    · exact Or.inl (Or.inr ⟨hx, hy, h⟩)
    · exact Or.inr (Or.inr ⟨hy, hx, h⟩)
  · intro x y hxy hle
    rcases hle with rfl | ⟨hx, hy, _⟩
    · exact (hxy rfl).elim
    · exact ⟨hx, hy⟩
  · rw [considerationPreference_lt_iff]
    refine ⟨huC, hvC, ?_⟩
    change score u ≤ score v ∧ ¬ score v ≤ score u
    simp only [score, huv, ↓reduceIte]
    omega
  · exact considerationPreference_incomparable_of_not_mem_right huw hwC
  · exact considerationPreference_incomparable_of_not_mem_right hvw hwC

/-- Even when every agent must use their full capacity `k` (`2 ≤ k < |X|`) and rank their
consideration set linearly, the domain is pair-omission rich on every triple of distinct
alternatives. -/
theorem pairOmissionRich_exactCapacityLinearProfiles [Fintype X] {k : ℕ} (hk : 2 ≤ k)
    (hklt : k < Fintype.card X) {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    PairOmissionRich (exactCapacityLinearProfiles N X k) a b c := by
  have mk : ∀ {u v w : X}, u ≠ v → u ≠ w → v ≠ w →
      HasUnanimousOmission (exactCapacityLinearProfiles N X k) u v w := by
    intro u v w huv huw hvw
    obtain ⟨R, hR, hlt, hin1, hin2⟩ := exists_exactCapacityLinear_omitting hk hklt huv huw hvw
    exact ⟨fun _ => R, fun _ => hR, fun _ => ⟨hlt, hin1, hin2⟩⟩
  exact
    { ab := mk hab hac hbc
      ba := mk hab.symm hbc hac
      bc := mk hbc hab.symm hac.symm
      cb := mk hbc.symm hac.symm hab.symm
      ca := mk hac.symm hbc.symm hab
      ac := mk hac hab hbc.symm }

private theorem incomparable_le_iff {D : Set (IncompleteProfile N X)}
    {F : IncompleteSocialWelfareFunction D} (hI : IsIncompleteIIA F)
    {P Q : {P // P ∈ D}} {x y : X}
    (hP : ∀ i, Incomparable (P.1 i) x y) (hQ : ∀ i, Incomparable (Q.1 i) x y) :
    x ≼[F P] y ↔ x ≼[F Q] y := by
  refine hI P Q y x fun i => ?_
  exact ⟨⟨fun h => ((hP i).1 h).elim, fun h => ((hQ i).1 h).elim⟩,
    ⟨fun h => ((hP i).2 h).elim, fun h => ((hQ i).2 h).elim⟩⟩

/-- **Tournament-parity impossibility theorem**: on any pair-omission-rich domain (with three
distinct alternatives), no complete, transitive social welfare function satisfies unanimous weak
Pareto and IIA. In particular, not even a dictatorship exists, and no assumption on electorate size
is needed. -/
theorem not_isSocialComplete_of_pairOmissionRich {D : Set (IncompleteProfile N X)}
    {a b c : X} (hRich : PairOmissionRich D a b c)
    {F : IncompleteSocialWelfareFunction D}
    (hP : IsIncompletePareto F) (hI : IsIncompleteIIA F) :
    ¬ IsSocialComplete F := by
  intro hC
  obtain ⟨Pab, hPabD, hPab⟩ := hRich.ab
  obtain ⟨Pba, hPbaD, hPba⟩ := hRich.ba
  obtain ⟨Pbc, hPbcD, hPbc⟩ := hRich.bc
  obtain ⟨Pcb, hPcbD, hPcb⟩ := hRich.cb
  obtain ⟨Pca, hPcaD, hPca⟩ := hRich.ca
  obtain ⟨Pac, hPacD, hPac⟩ := hRich.ac
  let qab : {P // P ∈ D} := ⟨Pab, hPabD⟩
  let qba : {P // P ∈ D} := ⟨Pba, hPbaD⟩
  let qbc : {P // P ∈ D} := ⟨Pbc, hPbcD⟩
  let qcb : {P // P ∈ D} := ⟨Pcb, hPcbD⟩
  let qca : {P // P ∈ D} := ⟨Pca, hPcaD⟩
  let qac : {P // P ∈ D} := ⟨Pac, hPacD⟩
  have no_mid : ∀ {u v w : X} (Q : {P // P ∈ D}),
      (∀ i, u ≺[Q.1 i] v) → ¬ (v ≼[F Q] w ∧ w ≼[F Q] u) := by
    intro u v w Q hQ ⟨hvw, hwu⟩
    exact (hP Q v u hQ).2 ((F Q).le_trans hvw hwu)
  let ab : Prop := a ≼[F qca] b
  let ba : Prop := b ≼[F qca] a
  let bc : Prop := b ≼[F qab] c
  let cb : Prop := c ≼[F qab] b
  let ca : Prop := c ≼[F qbc] a
  let ac : Prop := a ≼[F qbc] c
  have tot_ab : ab ∨ ba := (hC qca).total a b
  have tot_bc : bc ∨ cb := (hC qab).total b c
  have tot_ca : ca ∨ ac := (hC qbc).total c a
  have h1 : ¬ (bc ∧ ca) := by
    rintro ⟨hbc', hca'⟩
    have hca_ab : c ≼[F qab] a :=
      (incomparable_le_iff hI (fun i => (hPbc i).2.2) (fun i => incomparable_symm (hPab i).2.1)).1
        hca'
    exact no_mid qab (fun i => (hPab i).1) ⟨hbc', hca_ab⟩
  have h2 : ¬ (ac ∧ cb) := by
    rintro ⟨hac', hcb'⟩
    have hac_ba : a ≼[F qba] c :=
      (incomparable_le_iff hI (fun i => incomparable_symm (hPbc i).2.2)
        (fun i => (hPba i).2.2)).1 hac'
    have hcb_ba : c ≼[F qba] b :=
      (incomparable_le_iff hI (fun i => incomparable_symm (hPab i).2.2)
        (fun i => incomparable_symm (hPba i).2.1)).1 hcb'
    exact no_mid qba (fun i => (hPba i).1) ⟨hac_ba, hcb_ba⟩
  have h3 : ¬ (ca ∧ ab) := by
    rintro ⟨hca', hab'⟩
    have hab_bc : a ≼[F qbc] b :=
      (incomparable_le_iff hI (fun i => (hPca i).2.2) (fun i => incomparable_symm (hPbc i).2.1)).1
        hab'
    exact no_mid qbc (fun i => (hPbc i).1) ⟨hca', hab_bc⟩
  have h4 : ¬ (ba ∧ ac) := by
    rintro ⟨hba', hac'⟩
    have hba_cb : b ≼[F qcb] a :=
      (incomparable_le_iff hI (fun i => incomparable_symm (hPca i).2.2)
        (fun i => (hPcb i).2.2)).1 hba'
    have hac_cb : a ≼[F qcb] c :=
      (incomparable_le_iff hI (fun i => incomparable_symm (hPbc i).2.2)
        (fun i => incomparable_symm (hPcb i).2.1)).1 hac'
    exact no_mid qcb (fun i => (hPcb i).1) ⟨hba_cb, hac_cb⟩
  have h5 : ¬ (ab ∧ bc) := by
    rintro ⟨hab', hbc'⟩
    have hbc_ca : b ≼[F qca] c :=
      (incomparable_le_iff hI (fun i => (hPab i).2.2) (fun i => incomparable_symm (hPca i).2.1)).1
        hbc'
    exact no_mid qca (fun i => (hPca i).1) ⟨hab', hbc_ca⟩
  have h6 : ¬ (cb ∧ ba) := by
    rintro ⟨hcb', hba'⟩
    have hcb_ac : c ≼[F qac] b :=
      (incomparable_le_iff hI (fun i => incomparable_symm (hPab i).2.2)
        (fun i => (hPac i).2.2)).1 hcb'
    have hba_ac : b ≼[F qac] a :=
      (incomparable_le_iff hI (fun i => incomparable_symm (hPca i).2.2)
        (fun i => incomparable_symm (hPac i).2.1)).1 hba'
    exact no_mid qac (fun i => (hPac i).1) ⟨hcb_ac, hba_ac⟩
  tauto

/-- Equivalent nonexistence formulation for rules valued directly in `CompletePreference X`. -/
theorem not_exists_completeRule_of_pairOmissionRich {D : Set (IncompleteProfile N X)}
    {a b c : X} (hRich : PairOmissionRich D a b c) :
    ¬ ∃ F : {P // P ∈ D} → CompletePreference X,
      IsIncompletePareto (ofCompleteRule F) ∧ IsIncompleteIIA (ofCompleteRule F) := by
  rintro ⟨F, hP, hI⟩
  exact not_isSocialComplete_of_pairOmissionRich hRich hP hI (isSocialComplete_ofCompleteRule F)

/-- No complete, transitive social welfare function satisfies Pareto and IIA on bounded
limited-consideration profiles of capacity `k ≥ 2` with at least three alternatives. -/
theorem not_exists_completeRule_boundedConsideration {k : ℕ} (hk : 2 ≤ k)
    {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∃ F : {P // P ∈ boundedConsiderationProfiles N X k} → CompletePreference X,
      IsIncompletePareto (ofCompleteRule F) ∧ IsIncompleteIIA (ofCompleteRule F) :=
  not_exists_completeRule_of_pairOmissionRich
    (pairOmissionRich_boundedConsiderationProfiles hk hab hac hbc)

/-- Even when every agent uses exact capacity `k` (`2 ≤ k < |X|`) with a linear ranking on their
consideration set, no complete, transitive social welfare function satisfies Pareto and IIA. -/
theorem not_exists_completeRule_exactCapacityLinear [Fintype X] {k : ℕ} (hk : 2 ≤ k)
    (hklt : k < Fintype.card X) {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∃ F : {P // P ∈ exactCapacityLinearProfiles N X k} → CompletePreference X,
      IsIncompletePareto (ofCompleteRule F) ∧ IsIncompleteIIA (ofCompleteRule F) :=
  not_exists_completeRule_of_pairOmissionRich
    (pairOmissionRich_exactCapacityLinearProfiles hk hklt hab hac hbc)

/-- On the unrestricted domain of all incomplete preferences over at least three alternatives,
no complete, transitive social welfare function satisfies Pareto and IIA. -/
theorem not_exists_completeRule_univ {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∃ F : {P // P ∈ (Set.univ : Set (IncompleteProfile N X))} → CompletePreference X,
      IsIncompletePareto (ofCompleteRule F) ∧ IsIncompleteIIA (ofCompleteRule F) :=
  not_exists_completeRule_of_pairOmissionRich (pairOmissionRich_univ hab hac hbc)

/-! ### Part 2: Total impossibility under informed Pareto without social completeness -/

private theorem singlePairPreference_mem_exactCapacityTwo {x y : X} (hxy : x ≠ y) :
    ∃ C : Finset X, C.card = 2 ∧ Std.Antisymm (singlePairPreference x y).le ∧
      (∀ u ∈ C, ∀ v ∈ C, u ≼[singlePairPreference x y] v ∨ v ≼[singlePairPreference x y] u) ∧
      (∀ u v, u ≠ v → u ≼[singlePairPreference x y] v → u ∈ C ∧ v ∈ C) := by
  classical
  refine ⟨{x, y}, Finset.card_pair hxy, singlePairPreference_antisymm x y, ?_, ?_⟩
  · intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inl rfl)
  · intro u v huv hle
    rcases hle with rfl | ⟨rfl, rfl⟩
    · exact (huv rfl).elim
    · simp

/-- **Sen-style limited-consideration cycle (no IIA, no completeness)**: with three distinct voters
and three distinct alternatives, no incomplete transitive preference rule satisfies informed
(active-voter) Pareto on any domain containing the capacity-2 linear consideration profiles. -/
theorem not_isInformedPareto_of_three_voters {D : Set (IncompleteProfile N X)}
    (hD : exactCapacityLinearProfiles N X 2 ⊆ D)
    {i₁ i₂ i₃ : N} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃)
    {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (F : IncompleteSocialWelfareFunction D) :
    ¬ IsInformedPareto F := by
  classical
  intro hInf
  let P : IncompleteProfile N X := fun i =>
    if i = i₂ then singlePairPreference b c
    else if i = i₃ then singlePairPreference c a
    else singlePairPreference a b
  have hPexact : P ∈ exactCapacityLinearProfiles N X 2 := by
    intro i
    by_cases h₂ : i = i₂
    · simpa [P, h₂] using singlePairPreference_mem_exactCapacityTwo hbc
    · by_cases h₃ : i = i₃
      · simpa [P, h₃, h₂₃.symm] using singlePairPreference_mem_exactCapacityTwo hac.symm
      · simpa [P, h₂, h₃] using singlePairPreference_mem_exactCapacityTwo hab
  let q : {P // P ∈ D} := ⟨P, hD hPexact⟩
  have hab_soc : a ≺[F q] b := by
    refine hInf q b a ⟨i₁, ?_⟩ ?_
    · simpa [q, P, h₁₂, h₁₃] using singlePairPreference_lt hab
    · intro i hcomp
      by_cases h₂ : i = i₂
      · exfalso
        have hinc : Incomparable (singlePairPreference b c) b a :=
          singlePairPreference_incomparable_of_ne hab.symm (Or.inr ⟨hab, hac⟩)
        exact (incomparable_iff_not_comparable _ _ _).1 hinc (by simpa [q, P, h₂] using hcomp)
      · by_cases h₃ : i = i₃
        · exfalso
          have hinc : Incomparable (singlePairPreference c a) b a :=
            singlePairPreference_incomparable_of_ne hab.symm (Or.inl ⟨hbc, hab.symm⟩)
          exact (incomparable_iff_not_comparable _ _ _).1 hinc
            (by simpa [q, P, h₃, h₂₃.symm] using hcomp)
        · simpa [q, P, h₂, h₃] using singlePairPreference_lt hab
  have hbc_soc : b ≺[F q] c := by
    refine hInf q c b ⟨i₂, ?_⟩ ?_
    · simpa [q, P] using singlePairPreference_lt hbc
    · intro i hcomp
      by_cases h₂ : i = i₂
      · simpa [q, P, h₂] using singlePairPreference_lt hbc
      · by_cases h₃ : i = i₃
        · exfalso
          have hinc : Incomparable (singlePairPreference c a) c b :=
            singlePairPreference_incomparable_of_ne hbc.symm (Or.inr ⟨hbc, hab.symm⟩)
          exact (incomparable_iff_not_comparable _ _ _).1 hinc
            (by simpa [q, P, h₃, h₂₃.symm] using hcomp)
        · exfalso
          have hinc : Incomparable (singlePairPreference a b) c b :=
            singlePairPreference_incomparable_of_ne hbc.symm (Or.inl ⟨hac.symm, hbc.symm⟩)
          exact (incomparable_iff_not_comparable _ _ _).1 hinc (by simpa [q, P, h₂, h₃] using hcomp)
  have hca_soc : c ≺[F q] a := by
    refine hInf q a c ⟨i₃, ?_⟩ ?_
    · simpa [q, P, h₂₃.symm] using singlePairPreference_lt hac.symm
    · intro i hcomp
      by_cases h₂ : i = i₂
      · exfalso
        have hinc : Incomparable (singlePairPreference b c) a c :=
          singlePairPreference_incomparable_of_ne hac (Or.inl ⟨hab, hac⟩)
        exact (incomparable_iff_not_comparable _ _ _).1 hinc (by simpa [q, P, h₂] using hcomp)
      · by_cases h₃ : i = i₃
        · simpa [q, P, h₃, h₂₃.symm] using singlePairPreference_lt hac.symm
        · exfalso
          have hinc : Incomparable (singlePairPreference a b) a c :=
            singlePairPreference_incomparable_of_ne hac (Or.inr ⟨hac.symm, hbc.symm⟩)
          exact (incomparable_iff_not_comparable _ _ _).1 hinc (by simpa [q, P, h₂, h₃] using hcomp)
  exact (F q).lt_irrefl a ((F q).lt_trans ((F q).lt_trans hab_soc hbc_soc) hca_soc)

/-- Even with only two voters and incomplete social output, informed Pareto and IIA are jointly
inconsistent on any domain containing the capacity-2 linear consideration profiles. -/
theorem not_isInformedPareto_of_isIncompleteIIA [Nontrivial N] {D : Set (IncompleteProfile N X)}
    (hD : exactCapacityLinearProfiles N X 2 ⊆ D)
    {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {F : IncompleteSocialWelfareFunction D} (hI : IsIncompleteIIA F) :
    ¬ IsInformedPareto F := by
  classical
  intro hInf
  obtain ⟨i₁, i₂, h₁₂⟩ := exists_pair_ne N
  let P₁ : IncompleteProfile N X := fun i =>
    if i = i₁ then singlePairPreference a b else singlePairPreference b c
  let P₂ : IncompleteProfile N X := fun i =>
    if i = i₁ then singlePairPreference b a else singlePairPreference c b
  have hP₁ : P₁ ∈ exactCapacityLinearProfiles N X 2 := by
    intro i
    by_cases h : i = i₁
    · simpa [P₁, h] using singlePairPreference_mem_exactCapacityTwo hab
    · simpa [P₁, h] using singlePairPreference_mem_exactCapacityTwo hbc
  have hP₂ : P₂ ∈ exactCapacityLinearProfiles N X 2 := by
    intro i
    by_cases h : i = i₁
    · simpa [P₂, h] using singlePairPreference_mem_exactCapacityTwo hab.symm
    · simpa [P₂, h] using singlePairPreference_mem_exactCapacityTwo hbc.symm
  let q₁ : {P // P ∈ D} := ⟨P₁, hD hP₁⟩
  let q₂ : {P // P ∈ D} := ⟨P₂, hD hP₂⟩
  have h1_ab : a ≺[F q₁] b := by
    refine hInf q₁ b a ⟨i₁, by simpa [q₁, P₁] using singlePairPreference_lt hab⟩ ?_
    intro i hcomp
    by_cases h : i = i₁
    · simpa [q₁, P₁, h] using singlePairPreference_lt hab
    · exfalso
      have hinc : Incomparable (singlePairPreference b c) b a :=
        singlePairPreference_incomparable_of_ne hab.symm (Or.inr ⟨hab, hac⟩)
      exact (incomparable_iff_not_comparable _ _ _).1 hinc (by simpa [q₁, P₁, h] using hcomp)
  have h1_bc : b ≺[F q₁] c := by
    refine hInf q₁ c b ⟨i₂, by simpa [q₁, P₁, h₁₂.symm] using singlePairPreference_lt hbc⟩ ?_
    intro i hcomp
    by_cases h : i = i₁
    · exfalso
      have hinc : Incomparable (singlePairPreference a b) c b :=
        singlePairPreference_incomparable_of_ne hbc.symm (Or.inl ⟨hac.symm, hbc.symm⟩)
      exact (incomparable_iff_not_comparable _ _ _).1 hinc (by simpa [q₁, P₁, h] using hcomp)
    · simpa [q₁, P₁, h] using singlePairPreference_lt hbc
  have h1_ac : a ≺[F q₁] c := (F q₁).lt_trans h1_ab h1_bc
  have h2_ba : b ≺[F q₂] a := by
    refine hInf q₂ a b ⟨i₁, by simpa [q₂, P₂] using singlePairPreference_lt hab.symm⟩ ?_
    intro i hcomp
    by_cases h : i = i₁
    · simpa [q₂, P₂, h] using singlePairPreference_lt hab.symm
    · exfalso
      have hinc : Incomparable (singlePairPreference c b) a b :=
        singlePairPreference_incomparable_of_ne hab (Or.inl ⟨hac, hab⟩)
      exact (incomparable_iff_not_comparable _ _ _).1 hinc (by simpa [q₂, P₂, h] using hcomp)
  have h2_cb : c ≺[F q₂] b := by
    refine hInf q₂ b c ⟨i₂, by simpa [q₂, P₂, h₁₂.symm] using singlePairPreference_lt hbc.symm⟩ ?_
    intro i hcomp
    by_cases h : i = i₁
    · exfalso
      have hinc : Incomparable (singlePairPreference b a) b c :=
        singlePairPreference_incomparable_of_ne hbc (Or.inr ⟨hbc.symm, hac.symm⟩)
      exact (incomparable_iff_not_comparable _ _ _).1 hinc (by simpa [q₂, P₂, h] using hcomp)
    · simpa [q₂, P₂, h] using singlePairPreference_lt hbc.symm
  have h2_ca : c ≺[F q₂] a := (F q₂).lt_trans h2_cb h2_ba
  have hinc₁ : ∀ i, Incomparable (P₁ i) c a := by
    intro i
    by_cases h : i = i₁
    · simpa [P₁, h] using singlePairPreference_incomparable_of_ne hac.symm
        (Or.inl ⟨hac.symm, hbc.symm⟩)
    · simpa [P₁, h] using singlePairPreference_incomparable_of_ne hac.symm
        (Or.inr ⟨hab, hac⟩)
  have hinc₂ : ∀ i, Incomparable (P₂ i) c a := by
    intro i
    by_cases h : i = i₁
    · simpa [P₂, h] using singlePairPreference_incomparable_of_ne hac.symm
        (Or.inl ⟨hbc.symm, hac.symm⟩)
    · simpa [P₂, h] using singlePairPreference_incomparable_of_ne hac.symm
        (Or.inr ⟨hac, hab⟩)
  have hca₁ : c ≼[F q₁] a := (incomparable_le_iff hI hinc₁ hinc₂).2 h2_ca.1
  exact h1_ac.2 hca₁

/-! ### Part 3: Possibility with incomplete social output and majority allowing -/

/-- At consideration capacity `2`, no voter can strictly support two distinct consecutive
comparisons `z ≺ y` and `y ≺ x` (nor opposite comparisons of the same pair). -/
theorem disjoint_incompleteSupporters_of_capacity_two [Fintype N]
    {P : IncompleteProfile N X} (hP : P ∈ boundedConsiderationProfiles N X 2)
    {x y z : X} (hzy : z ≠ y) (hyx : y ≠ x) :
    Disjoint (incompleteSupporters P y z) (incompleteSupporters P x y) := by
  classical
  refine Finset.disjoint_left.2 fun i hiz hiy => ?_
  have hzy_lt : z ≺[P i] y := mem_incompleteSupporters.1 hiz
  have hyx_lt : y ≺[P i] x := mem_incompleteSupporters.1 hiy
  by_cases hzx : z = x
  · subst hzx
    exact (P i).lt_asymm hzy_lt hyx_lt
  · obtain ⟨C, hCcard, hCmem⟩ := hP i
    have hzyC := hCmem z y hzy hzy_lt.1
    have hyxC := hCmem y x hyx hyx_lt.1
    have hsub : ({x, y, z} : Finset X) ⊆ C := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hyxC.2
      · exact hzyC.2
      · exact hzyC.1
    have h3 : ({x, y, z} : Finset X).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hzy.symm]
      · simp [hyx.symm, Ne.symm hzx]
    have hle := Finset.card_le_card hsub
    omega

/-- At consideration capacity `2`, any quota `q` strictly above half the electorate (`|N| < 2 * q`)
defines a transitive, antisymmetric incomplete social preference: `x` beats `y` whenever at least
`q` agents strictly prefer `x` to `y`. -/
noncomputable def capacityTwoQuotaRule [Fintype N] (q : ℕ) (hq : Fintype.card N < 2 * q) :
    IncompleteSocialWelfareFunction (boundedConsiderationProfiles N X 2) := fun P =>
  { le := fun y x => y = x ∨ q ≤ (incompleteSupporters P.1 x y).card
    isPreorder :=
      { refl := fun _ => Or.inl rfl
        trans := by
          classical
          intro z y x hzy hyx
          rcases hzy with rfl | hzyq
          · exact hyx
          · rcases hyx with rfl | hyxq
            · exact Or.inr hzyq
            · by_cases hzy_eq : z = y
              · subst hzy_eq; exact Or.inr hyxq
              · by_cases hyx_eq : y = x
                · subst hyx_eq; exact Or.inr hzyq
                · exfalso
                  have hdisj := disjoint_incompleteSupporters_of_capacity_two P.2 hzy_eq hyx_eq
                  have hsum :
                      (incompleteSupporters P.1 y z ∪ incompleteSupporters P.1 x y).card ≤
                        Fintype.card N :=
                    Finset.card_le_univ _
                  rw [Finset.card_union_of_disjoint hdisj] at hsum
                  omega } }

@[simp]
theorem capacityTwoQuotaRule_le_iff [Fintype N] (q : ℕ) (hq : Fintype.card N < 2 * q)
    (P : {P // P ∈ boundedConsiderationProfiles N X 2}) (y x : X) :
    y ≼[capacityTwoQuotaRule q hq P] x ↔ y = x ∨ q ≤ (incompleteSupporters P.1 x y).card :=
  Iff.rfl

/-- Strict social preference under `capacityTwoQuotaRule` coincides exactly with clearing the quota
`q`. -/
theorem capacityTwoQuotaRule_lt_iff [Fintype N] (q : ℕ) (hq : Fintype.card N < 2 * q)
    (P : {P // P ∈ boundedConsiderationProfiles N X 2}) (y x : X) :
    y ≺[capacityTwoQuotaRule q hq P] x ↔ q ≤ (incompleteSupporters P.1 x y).card := by
  classical
  constructor
  · rintro ⟨hxy, hyx⟩
    rcases hxy with rfl | hqle
    · exact (hyx (Or.inl rfl)).elim
    · exact hqle
  · intro hqle
    have hne : y ≠ x := by
      rintro rfl
      have hemp : incompleteSupporters P.1 y y = ∅ :=
        Finset.eq_empty_of_forall_notMem fun i hi =>
          (P.1 i).lt_irrefl y (mem_incompleteSupporters.1 hi)
      rw [hemp, Finset.card_empty] at hqle
      omega
    refine ⟨Or.inr hqle, ?_⟩
    rintro (rfl | hrev)
    · exact hne rfl
    · have hdisj := disjoint_incompleteSupporters_of_capacity_two P.2 hne hne.symm
      have hsum :
          (incompleteSupporters P.1 x y ∪ incompleteSupporters P.1 y x).card ≤ Fintype.card N :=
        Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj] at hsum
      omega

theorem capacityTwoQuotaRule_antisymm [Fintype N] (q : ℕ) (hq : Fintype.card N < 2 * q)
    (P : {P // P ∈ boundedConsiderationProfiles N X 2}) :
    Std.Antisymm (capacityTwoQuotaRule q hq P).le := by
  classical
  refine ⟨fun y x hyx hxy => ?_⟩
  rcases hyx with rfl | hyxq
  · rfl
  · rcases hxy with rfl | hxyq
    · rfl
    · by_contra hne
      have hdisj := disjoint_incompleteSupporters_of_capacity_two P.2 hne (Ne.symm hne)
      have hsum :
          (incompleteSupporters P.1 x y ∪ incompleteSupporters P.1 y x).card ≤ Fintype.card N :=
        Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj] at hsum
      omega

theorem isIncompletePareto_capacityTwoQuotaRule [Fintype N] (q : ℕ)
    (hq : Fintype.card N < 2 * q) (hqle : q ≤ Fintype.card N) :
    IsIncompletePareto (capacityTwoQuotaRule (X := X) q hq) := by
  intro P x y hall
  rw [capacityTwoQuotaRule_lt_iff]
  have huniv : incompleteSupporters P.1 x y = Finset.univ :=
    Finset.eq_univ_of_forall fun i => mem_incompleteSupporters.2 (hall i)
  rw [huniv, Finset.card_univ]
  exact hqle

theorem isIncompleteIIA_capacityTwoQuotaRule [Fintype N] (q : ℕ) (hq : Fintype.card N < 2 * q) :
    IsIncompleteIIA (capacityTwoQuotaRule (X := X) q hq) := by
  intro P Q x y h
  have hsup : incompleteSupporters P.1 x y = incompleteSupporters Q.1 x y := by
    ext i
    simp only [mem_incompleteSupporters, Preference.lt]
    exact and_congr (h i).1 (not_congr (h i).2)
  simp [capacityTwoQuotaRule_le_iff, hsup]

theorem isIncompleteAnonymous_capacityTwoQuotaRule [Fintype N] (q : ℕ)
    (hq : Fintype.card N < 2 * q) :
    IsIncompleteAnonymous (capacityTwoQuotaRule (X := X) q hq) := by
  intro σ P hσ
  ext y x
  simp [capacityTwoQuotaRule_le_iff, card_incompleteSupporters_reindexAgents]

theorem isIncompleteNeutral_capacityTwoQuotaRule [Fintype N] (q : ℕ)
    (hq : Fintype.card N < 2 * q) :
    IsIncompleteNeutral (capacityTwoQuotaRule (X := X) q hq) := by
  intro τ P hτ x y
  simp [capacityTwoQuotaRule_le_iff, incompleteSupporters_comap, τ.symm.injective.eq_iff]

private theorem exists_opposite_boundedConsideration {k : ℕ} (hk : 2 ≤ k)
    {i j : N} (hij : i ≠ j) {x y : X} (hxy : x ≠ y) :
    ∃ P ∈ boundedConsiderationProfiles N X k, x ≺[P i] y ∧ y ≺[P j] x := by
  classical
  let P : IncompleteProfile N X := fun r =>
    if r = i then singlePairPreference x y else singlePairPreference y x
  have hP : P ∈ boundedConsiderationProfiles N X k := by
    intro r
    by_cases hr : r = i
    · simpa [P, hr] using singlePairPreference_mem_boundedConsideration (N := N) hk x y r
    · simpa [P, hr] using singlePairPreference_mem_boundedConsideration (N := N) hk y x r
  refine ⟨P, hP, ?_, ?_⟩
  · simpa [P] using singlePairPreference_lt hxy
  · simpa [P, hij.symm] using singlePairPreference_lt hxy.symm

theorem not_isIncompleteDictatorial_capacityTwoQuotaRule [Fintype N] [Nontrivial N] [Nontrivial X]
    (q : ℕ) (hq : Fintype.card N < 2 * q) :
    ¬ IsIncompleteDictatorial (capacityTwoQuotaRule (N := N) (X := X) q hq) :=
  (isIncompleteAnonymous_capacityTwoQuotaRule q hq).not_isIncompleteDictatorial
    (fun σ _ hP => reindexAgents_mem_boundedConsiderationProfiles hP σ)
    (exists_opposite_boundedConsideration le_rfl)

/-- **Simple majority on capacity-2 limited-consideration profiles**: `x` strictly beats `y`
socially whenever strictly more than half of all agents strictly prefer `x` to `y`. -/
noncomputable def capacityTwoMajorityRule [Fintype N] :
    IncompleteSocialWelfareFunction (boundedConsiderationProfiles N X 2) :=
  capacityTwoQuotaRule (Fintype.card N / 2 + 1) (by omega)

theorem capacityTwoMajorityRule_lt_iff [Fintype N]
    (P : {P // P ∈ boundedConsiderationProfiles N X 2}) (y x : X) :
    y ≺[capacityTwoMajorityRule P] x ↔
      Fintype.card N < 2 * (incompleteSupporters P.1 x y).card := by
  rw [capacityTwoMajorityRule, capacityTwoQuotaRule_lt_iff]
  omega

theorem isIncompletePareto_capacityTwoMajorityRule [Fintype N] [Nonempty N] :
    IsIncompletePareto (capacityTwoMajorityRule (N := N) (X := X)) := by
  have hpos : 0 < Fintype.card N := Fintype.card_pos
  exact isIncompletePareto_capacityTwoQuotaRule (Fintype.card N / 2 + 1) (by omega) (by omega)

theorem isIncompleteIIA_capacityTwoMajorityRule [Fintype N] :
    IsIncompleteIIA (capacityTwoMajorityRule (N := N) (X := X)) :=
  isIncompleteIIA_capacityTwoQuotaRule _ _

theorem isIncompleteAnonymous_capacityTwoMajorityRule [Fintype N] :
    IsIncompleteAnonymous (capacityTwoMajorityRule (N := N) (X := X)) :=
  isIncompleteAnonymous_capacityTwoQuotaRule _ _

theorem isIncompleteNeutral_capacityTwoMajorityRule [Fintype N] :
    IsIncompleteNeutral (capacityTwoMajorityRule (N := N) (X := X)) :=
  isIncompleteNeutral_capacityTwoQuotaRule _ _

theorem not_isIncompleteDictatorial_capacityTwoMajorityRule [Fintype N] [Nontrivial N]
    [Nontrivial X] :
    ¬ IsIncompleteDictatorial (capacityTwoMajorityRule (N := N) (X := X)) :=
  not_isIncompleteDictatorial_capacityTwoQuotaRule _ _

/-- **Possibility theorem with incomplete social output and majority allowing**: for any finite
electorate of at least two voters and any alternative set of at least two alternatives (including
three or more, or infinite `X`), simple majority defines a transitive, antisymmetric, anonymous,
neutral, Pareto, IIA, nondictatorial incomplete social welfare function on capacity-2
limited-consideration profiles. -/
theorem exists_majority_incompleteRule_capacityTwo [Fintype N] [Nontrivial N] [Nontrivial X] :
    ∃ F : IncompleteSocialWelfareFunction (boundedConsiderationProfiles N X 2),
      IsIncompleteAnonymous F ∧
      IsIncompleteNeutral F ∧
      IsIncompletePareto F ∧
      IsIncompleteIIA F ∧
      ¬ IsIncompleteDictatorial F ∧
      (∀ P x y, y ≺[F P] x ↔ Fintype.card N < 2 * (incompleteSupporters P.1 x y).card) :=
  ⟨capacityTwoMajorityRule,
    isIncompleteAnonymous_capacityTwoMajorityRule,
    isIncompleteNeutral_capacityTwoMajorityRule,
    isIncompletePareto_capacityTwoMajorityRule,
    isIncompleteIIA_capacityTwoMajorityRule,
    not_isIncompleteDictatorial_capacityTwoMajorityRule,
    fun P x y => capacityTwoMajorityRule_lt_iff P y x⟩

/-! ### Part 4: Cycle-freeness down to one-third quota and general-capacity unanimity -/

/-- The strict `q`-quota relation on incomplete profiles: at least `q` agents strictly prefer `x`
to `y`. -/
def quotaStrict [Fintype N] (P : IncompleteProfile N X) (q : ℕ) (y x : X) : Prop :=
  q ≤ (incompleteSupporters P x y).card

/-- At capacity `2`, if `|N| < 3 * q`, no directed three-step path `a → b → c → d` with distinct
`a, b, c` and `b ≠ d, c ≠ d` can clear the quota `q`. -/
theorem not_three_step_quotaStrict_of_capacity_two [Fintype N]
    {P : IncompleteProfile N X} (hP : P ∈ boundedConsiderationProfiles N X 2)
    {q : ℕ} (hq : Fintype.card N < 3 * q)
    {a b c d : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬ (quotaStrict P q a b ∧ quotaStrict P q b c ∧ quotaStrict P q c d) := by
  classical
  rintro ⟨habq, hbcq, hcdq⟩
  have h12 : Disjoint (incompleteSupporters P b a) (incompleteSupporters P c b) :=
    disjoint_incompleteSupporters_of_capacity_two hP hab hbc
  have h23 : Disjoint (incompleteSupporters P c b) (incompleteSupporters P d c) :=
    disjoint_incompleteSupporters_of_capacity_two hP hbc hcd
  have h13 : Disjoint (incompleteSupporters P b a) (incompleteSupporters P d c) := by
    refine Finset.disjoint_left.2 fun i hi1 hi3 => ?_
    have hab_lt : a ≺[P i] b := mem_incompleteSupporters.1 hi1
    have hcd_lt : c ≺[P i] d := mem_incompleteSupporters.1 hi3
    obtain ⟨C, hCcard, hCmem⟩ := hP i
    have habC := hCmem a b hab hab_lt.1
    have hcdC := hCmem c d hcd hcd_lt.1
    have hsub : ({a, b, c} : Finset X) ⊆ C := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact habC.1
      · exact habC.2
      · exact hcdC.1
    have h3 : ({a, b, c} : Finset X).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc]
      · simp [hab, hac]
    have hle := Finset.card_le_card hsub
    omega
  have h12_3 : Disjoint (incompleteSupporters P b a ∪ incompleteSupporters P c b)
      (incompleteSupporters P d c) :=
    Finset.disjoint_union_left.2 ⟨h13, h23⟩
  have hsum :
      ((incompleteSupporters P b a ∪ incompleteSupporters P c b) ∪
        incompleteSupporters P d c).card ≤ Fintype.card N :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint h12_3, Finset.card_union_of_disjoint h12] at hsum
  have : 3 * q ≤ Fintype.card N := by
    unfold quotaStrict at habq hbcq hcdq
    omega
  omega

/-- At capacity `2`, any quota strictly above `|N| / 3` eliminates Condorcet 3-cycles. -/
theorem not_three_cycle_quotaStrict_of_capacity_two [Fintype N]
    {P : IncompleteProfile N X} (hP : P ∈ boundedConsiderationProfiles N X 2)
    {q : ℕ} (hq : Fintype.card N < 3 * q)
    {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ¬ (quotaStrict P q a b ∧ quotaStrict P q b c ∧ quotaStrict P q c a) :=
  not_three_step_quotaStrict_of_capacity_two hP hq hab hbc hac hab.symm hac.symm

/-- At capacity `2`, any quota strictly above `|N| / 3` eliminates every simple directed cycle of
length `r ≥ 3`, independent of the number of alternatives. -/
theorem not_simple_cycle_quotaStrict_of_capacity_two [Fintype N]
    {P : IncompleteProfile N X} (hP : P ∈ boundedConsiderationProfiles N X 2)
    {q : ℕ} (hq : Fintype.card N < 3 * q)
    {r : ℕ} (hr : 3 ≤ r) (f : Fin r → X) (hf : Function.Injective f) :
    ¬ ∀ t : Fin r, quotaStrict P q (f t) (f ⟨(t.val + 1) % r, Nat.mod_lt _ (by omega)⟩) := by
  intro hcyc
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  let i2 : Fin r := ⟨2, by omega⟩
  let i3 : Fin r := ⟨3 % r, Nat.mod_lt _ (by omega)⟩
  have h01 : f i0 ≠ f i1 := fun h => by
    have := congrArg Fin.val (hf h); simp [i0, i1] at this
  have h12 : f i1 ≠ f i2 := fun h => by
    have := congrArg Fin.val (hf h); simp [i1, i2] at this
  have h02 : f i0 ≠ f i2 := fun h => by
    have := congrArg Fin.val (hf h); simp [i0, i2] at this
  have h13 : f i1 ≠ f i3 := fun h => by
    have hv : 1 = 3 % r := congrArg Fin.val (hf h)
    by_cases hr3 : r = 3
    · subst hr3; simp at hv
    · have : 3 % r = 3 := Nat.mod_eq_of_lt (by omega)
      omega
  have h23 : f i2 ≠ f i3 := fun h => by
    have hv : 2 = 3 % r := congrArg Fin.val (hf h)
    by_cases hr3 : r = 3
    · subst hr3; simp at hv
    · have : 3 % r = 3 := Nat.mod_eq_of_lt (by omega)
      omega
  have e0 : quotaStrict P q (f i0) (f i1) := by
    have h := hcyc i0
    have hidx : (⟨(i0.val + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = i1 := by
      ext; simp [i0, i1, Nat.mod_eq_of_lt (show 1 < r by omega)]
    rwa [hidx] at h
  have e1 : quotaStrict P q (f i1) (f i2) := by
    have h := hcyc i1
    have hidx : (⟨(i1.val + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = i2 := by
      ext; simp [i1, i2, Nat.mod_eq_of_lt (show 2 < r by omega)]
    rwa [hidx] at h
  have e2 : quotaStrict P q (f i2) (f i3) := by
    simpa [i2, i3] using hcyc i2
  exact not_three_step_quotaStrict_of_capacity_two hP hq h01 h12 h02 h13 h23 ⟨e0, e1, e2⟩

/-- Coalition unanimity (oligarchy) incomplete rule on any incomplete-preference domain `D`:
`y ≼ x` socially iff every agent in the coalition `O` has `y ≼ x`. -/
def oligarchyIncompleteRule (O : Set N) (D : Set (IncompleteProfile N X)) :
    IncompleteSocialWelfareFunction D := fun P =>
  { le := fun y x => ∀ i ∈ O, y ≼[P.1 i] x
    isPreorder :=
      { refl := fun _ _ _ => Preference.le_refl _ _
        trans := fun _ _ _ h₁ h₂ i hi => (P.1 i).le_trans (h₁ i hi) (h₂ i hi) } }

/-- Full unanimity (Pareto) incomplete rule on any incomplete-preference domain `D`. -/
abbrev unanimityIncompleteRule (D : Set (IncompleteProfile N X)) :
    IncompleteSocialWelfareFunction D :=
  oligarchyIncompleteRule Set.univ D

@[simp]
theorem oligarchyIncompleteRule_le_iff (O : Set N) (D : Set (IncompleteProfile N X))
    (P : {P // P ∈ D}) (y x : X) :
    y ≼[oligarchyIncompleteRule O D P] x ↔ ∀ i ∈ O, y ≼[P.1 i] x :=
  Iff.rfl

theorem isIncompletePareto_oligarchyIncompleteRule {O : Set N} (hO : O.Nonempty)
    (D : Set (IncompleteProfile N X)) :
    IsIncompletePareto (oligarchyIncompleteRule O D) := by
  intro P x y hall
  obtain ⟨i₀, hi₀⟩ := hO
  exact ⟨fun i _ => (hall i).1, fun hrev => (hall i₀).2 (hrev i₀ hi₀)⟩

theorem isIncompleteIIA_oligarchyIncompleteRule (O : Set N) (D : Set (IncompleteProfile N X)) :
    IsIncompleteIIA (oligarchyIncompleteRule O D) := by
  intro P Q x y h
  exact forall₂_congr fun i _ => (h i).1

theorem isIncompleteAnonymous_unanimityIncompleteRule (D : Set (IncompleteProfile N X)) :
    IsIncompleteAnonymous (unanimityIncompleteRule D) := by
  intro σ P hσ
  ext y x
  simp only [unanimityIncompleteRule, oligarchyIncompleteRule_le_iff, Set.mem_univ,
    forall_true_left, IncompleteProfile.reindexAgents_apply]
  exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩

theorem isIncompleteNeutral_unanimityIncompleteRule (D : Set (IncompleteProfile N X)) :
    IsIncompleteNeutral (unanimityIncompleteRule D) := by
  intro τ P hτ x y
  simp [unanimityIncompleteRule, oligarchyIncompleteRule_le_iff]

/-- For any capacity `k ≥ 2`, unanimity yields an anonymous, neutral, Pareto, IIA, nondictatorial
incomplete social welfare function on `boundedConsiderationProfiles N X k`. -/
theorem exists_unanimity_incompleteRule_boundedConsideration [Nonempty N] [Nontrivial N]
    [Nontrivial X] {k : ℕ} (hk : 2 ≤ k) :
    ∃ F : IncompleteSocialWelfareFunction (boundedConsiderationProfiles N X k),
      IsIncompleteAnonymous F ∧
      IsIncompleteNeutral F ∧
      IsIncompletePareto F ∧
      IsIncompleteIIA F ∧
      ¬ IsIncompleteDictatorial F :=
  ⟨unanimityIncompleteRule (boundedConsiderationProfiles N X k),
    isIncompleteAnonymous_unanimityIncompleteRule _,
    isIncompleteNeutral_unanimityIncompleteRule _,
    isIncompletePareto_oligarchyIncompleteRule Set.univ_nonempty _,
    isIncompleteIIA_oligarchyIncompleteRule _ _,
    (isIncompleteAnonymous_unanimityIncompleteRule _).not_isIncompleteDictatorial
      (fun σ _ hP => reindexAgents_mem_boundedConsiderationProfiles hP σ)
      (exists_opposite_boundedConsideration hk)⟩

end MathEconLib.SocialChoice
