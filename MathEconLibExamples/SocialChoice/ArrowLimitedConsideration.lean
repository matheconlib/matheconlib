/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.SocialChoice.ArrowLimitedConsideration

/-!
# Limited consideration in Arrow aggregation: worked examples

Concrete finite electorates and agendas illustrating the contrast between complete and incomplete
social output under limited consideration:

1. On `Fin 3` alternatives with exact capacity `2`, no complete, transitive social welfare
   function satisfies unanimous weak Pareto and IIA—not even with a single voter.
2. Under informed (active-voter) Pareto, even incomplete transitive social preferences fail:
   with `Fin 3` voters without IIA, and with `Fin 2` voters with IIA.
3. On `Fin 3` voters and `Fin 4` alternatives at capacity `2`, simple majority
   (`capacityTwoMajorityRule`) is a transitive, antisymmetric, anonymous, neutral, Pareto, IIA,
   nondictatorial incomplete social welfare function. At a concrete profile where two voters rank
   `0 ≺ 1` and one voter ranks `2 ≺ 3`, society strictly ranks `0 ≺ 1` while leaving `2` and `3`
   incomparable.
4. On `Fin 5` voters and `Fin 4` alternatives at capacity `2`, a two-voter quota (`40%`) already
   eliminates all simple directed cycles of length `3` or `4`.
-/

@[expose] public section

namespace MathEconLibExamples.SocialChoice.ArrowLimitedConsideration

open MathEconLib.Preferences MathEconLib.SocialChoice

/-- Even with a single voter on three alternatives and exact capacity `2`, no complete, transitive
social welfare function satisfies Pareto and IIA. -/
theorem no_complete_rule_one_voter_fin3 :
    ¬ ∃ F : {P // P ∈ exactCapacityLinearProfiles (Fin 1) (Fin 3) 2} → CompletePreference (Fin 3),
      IsIncompletePareto (ofCompleteRule F) ∧ IsIncompleteIIA (ofCompleteRule F) :=
  not_exists_completeRule_exactCapacityLinear (N := Fin 1) (X := Fin 3) (k := 2)
    le_rfl (by decide) (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- With three voters and three alternatives, no incomplete transitive rule satisfies informed
Pareto on capacity-2 consideration profiles, even without IIA. -/
theorem no_informed_pareto_fin3 (F : IncompleteSocialWelfareFunction
    (boundedConsiderationProfiles (Fin 3) (Fin 3) 2)) :
    ¬ IsInformedPareto F :=
  not_isInformedPareto_of_three_voters
    (exactCapacityLinearProfiles_subset_boundedConsiderationProfiles 2)
    (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
    (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) F

/-- With two voters and three alternatives, informed Pareto and IIA are jointly impossible even for
incomplete social output. -/
theorem no_informed_pareto_iia_fin2
    (F : IncompleteSocialWelfareFunction (boundedConsiderationProfiles (Fin 2) (Fin 3) 2))
    (hI : IsIncompleteIIA F) :
    ¬ IsInformedPareto F :=
  not_isInformedPareto_of_isIncompleteIIA
    (exactCapacityLinearProfiles_subset_boundedConsiderationProfiles 2)
    (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) hI

/-- Concrete capacity-2 profile of three voters over four alternatives: voters `0` and `1`
consider `{0, 1}` with `0 ≺ 1`; voter `2` considers `{2, 3}` with `2 ≺ 3`. -/
def sampleProfile : IncompleteProfile (Fin 3) (Fin 4) := fun i =>
  if i = 2 then singlePairPreference 2 3 else singlePairPreference 0 1

/-- Every voter in `sampleProfile` compares at most two alternatives. -/
theorem sampleProfile_mem_capacityTwo :
    sampleProfile ∈ boundedConsiderationProfiles (Fin 3) (Fin 4) 2 := by
  intro i
  by_cases hi : i = 2
  · refine ⟨{2, 3}, by decide, ?_⟩
    intro x y hxy hle
    simp only [sampleProfile, hi, ↓reduceIte, singlePairPreference_le_iff] at hle
    rcases hle with rfl | ⟨rfl, rfl⟩
    · exact (hxy rfl).elim
    · decide
  · refine ⟨{0, 1}, by decide, ?_⟩
    intro x y hxy hle
    simp only [sampleProfile, hi, ↓reduceIte, singlePairPreference_le_iff] at hle
    rcases hle with rfl | ⟨rfl, rfl⟩
    · exact (hxy rfl).elim
    · decide

/-- At `sampleProfile`, two of three voters strictly prefer `1` to `0`, so capacity-2 simple
majority ranks `0 ≺ 1`. -/
theorem sampleProfile_majority_zero_lt_one :
    (0 : Fin 4) ≺[capacityTwoMajorityRule ⟨sampleProfile, sampleProfile_mem_capacityTwo⟩] 1 := by
  rw [capacityTwoMajorityRule_lt_iff]
  have hsup : incompleteSupporters sampleProfile (1 : Fin 4) 0 = {0, 1} := by
    ext i
    simp only [mem_incompleteSupporters, Finset.mem_insert, Finset.mem_singleton]
    by_cases hi : i = 2
    · subst hi
      have hinc : Incomparable (singlePairPreference (2 : Fin 4) 3) 0 1 :=
        singlePairPreference_incomparable_of_ne (by decide) (Or.inl ⟨by decide, by decide⟩)
      simp only [sampleProfile, ↓reduceIte]
      exact ⟨fun h => (hinc.1 h.1).elim,
        fun h => by rcases h with h | h <;> exact absurd h (by decide)⟩
    · have h01 : i = 0 ∨ i = 1 := by omega
      simp only [sampleProfile, hi, ↓reduceIte]
      exact ⟨fun _ => h01, fun _ => singlePairPreference_lt (by decide)⟩
  rw [hsup]
  decide

/-- At `sampleProfile`, only one of three voters compares `{2, 3}`, so capacity-2 simple majority
leaves `2` and `3` incomparable. -/
theorem sampleProfile_majority_two_three_incomparable :
    Incomparable (capacityTwoMajorityRule ⟨sampleProfile, sampleProfile_mem_capacityTwo⟩)
      (2 : Fin 4) 3 := by
  have hsup23 : incompleteSupporters sampleProfile (3 : Fin 4) 2 = {2} := by
    ext i
    simp only [mem_incompleteSupporters, Finset.mem_singleton]
    by_cases hi : i = 2
    · subst hi
      simpa [sampleProfile] using singlePairPreference_lt (by decide : (2 : Fin 4) ≠ 3)
    · have hinc : Incomparable (singlePairPreference (0 : Fin 4) 1) 2 3 :=
        singlePairPreference_incomparable_of_ne (by decide) (Or.inl ⟨by decide, by decide⟩)
      simp only [sampleProfile, hi, ↓reduceIte]
      exact ⟨fun h => (hinc.1 h.1).elim, False.elim⟩
  have hsup32 : incompleteSupporters sampleProfile (2 : Fin 4) 3 = ∅ := by
    ext i
    simp only [mem_incompleteSupporters, Finset.notMem_empty, iff_false]
    by_cases hi : i = 2
    · subst hi
      simpa [sampleProfile] using
        (singlePairPreference (2 : Fin 4) 3).lt_asymm
          (singlePairPreference_lt (by decide : (2 : Fin 4) ≠ 3))
    · have hinc : Incomparable (singlePairPreference (0 : Fin 4) 1) 3 2 :=
        singlePairPreference_incomparable_of_ne (by decide) (Or.inl ⟨by decide, by decide⟩)
      simpa [sampleProfile, hi] using fun h => hinc.1 h.1
  constructor
  · intro hle
    simp only [capacityTwoMajorityRule, capacityTwoQuotaRule_le_iff, hsup23] at hle
    rcases hle with h | h <;> simp at h
  · intro hle
    simp only [capacityTwoMajorityRule, capacityTwoQuotaRule_le_iff, hsup32] at hle
    rcases hle with h | h <;> simp at h

/-- On `Fin 3` voters and `Fin 4` alternatives, capacity-2 simple majority satisfies anonymity,
neutrality, Pareto, IIA, and nondictatorship. -/
theorem capacityTwoMajority_axioms_fin3_fin4 :
    IsIncompleteAnonymous (capacityTwoMajorityRule (N := Fin 3) (X := Fin 4)) ∧
    IsIncompleteNeutral (capacityTwoMajorityRule (N := Fin 3) (X := Fin 4)) ∧
    IsIncompletePareto (capacityTwoMajorityRule (N := Fin 3) (X := Fin 4)) ∧
    IsIncompleteIIA (capacityTwoMajorityRule (N := Fin 3) (X := Fin 4)) ∧
    ¬ IsIncompleteDictatorial (capacityTwoMajorityRule (N := Fin 3) (X := Fin 4)) :=
  ⟨isIncompleteAnonymous_capacityTwoMajorityRule,
    isIncompleteNeutral_capacityTwoMajorityRule,
    isIncompletePareto_capacityTwoMajorityRule,
    isIncompleteIIA_capacityTwoMajorityRule,
    not_isIncompleteDictatorial_capacityTwoMajorityRule⟩

/-- On five voters with capacity `2`, even a two-voter quota (`40%`) rules out every directed
`4`-cycle over `Fin 4`. -/
theorem no_four_cycle_five_voters_quota_two
    (P : IncompleteProfile (Fin 5) (Fin 4))
    (hP : P ∈ boundedConsiderationProfiles (Fin 5) (Fin 4) 2) :
    ¬ ∀ t : Fin 4, quotaStrict P 2 t ⟨(t.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ :=
  not_simple_cycle_quotaStrict_of_capacity_two hP (q := 2) (by decide) (r := 4) (by decide)
    id Function.injective_id

/-- On eight voters with capacity `2` and quota `2`, the directed `4`-cycle over `Fin 4` is
realizable (`2 * 4 ≤ 8`), whereas on seven voters it is impossible (`2 * 4 > 7`). -/
theorem exists_four_cycle_eight_voters_quota_two :
    ∃ P ∈ boundedConsiderationProfiles (Fin 8) (Fin 4) 2,
      ∀ t : Fin 4, quotaStrict P 2 t ⟨(t.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ :=
  (exists_simple_cycle_quotaStrict_iff_of_capacity_two (N := Fin 8) (X := Fin 4) (q := 2)
    (by decide) (r := 4) (by decide) id Function.injective_id).2 (by decide)

/-- On four voters and three alternatives at capacity `2`, the reflexive `2`-quota relation (`50%`)
fails universal transitivity (`2 * 2 ≤ 4`), matching the sharp `|N| < 2 * q` threshold. -/
theorem not_forall_transitive_four_voters_quota_two :
    ¬ ∀ P ∈ boundedConsiderationProfiles (Fin 4) (Fin 3) 2,
        ∀ x y z : Fin 3,
          (x = y ∨ quotaStrict P 2 x y) →
          (y = z ∨ quotaStrict P 2 y z) →
          (x = z ∨ quotaStrict P 2 x z) := by
  rw [forall_transitive_quotaRefl_iff_of_capacity_two (N := Fin 4) (X := Fin 3) (q := 2)
    (by decide) (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)]
  decide

end MathEconLibExamples.SocialChoice.ArrowLimitedConsideration
