/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Preferences.Profile
import Mathlib.Tactic

/-!
# A minimal fixed-profile conflict between Pareto and individual rights

This is an independent formalization of the finite Arrow–Sen example (Econ100 #44).
It uses native preferences and profiles rather than a new social welfare carrier.
Two individual rights on stipulated pairs, together with strict unanimous Pareto,
force a three-alternative cycle. Every proper subset of those three obligations
can be implemented at the same profile by a complete tie-free social ranking.

This is the finite mechanism of Sen (1970), *The Impossibility of a Paretian
Liberal*, DOI 10.1086/259614. It is not an unrestricted-domain theorem about all
rights assignments or a new historical result. It does not require completeness
of the hypothetical social preference to obtain impossibility.
-/

@[expose] public section

namespace MathEconLibExamples.Choice.SenRights

open MathEconLib.Preferences

/-- Transitivity of strict native preference excludes a strict triangle. -/
theorem no_strict_triangle {X : Type*} (R : Preference X) (x y z : X)
    (hxy : R.lt x y) (hyz : R.lt y z) : ¬ R.lt z x :=
  R.lt_asymm (R.lt_trans hxy hyz)

/-- Ordinal utility values: voter 0 prefers 2 < 0 < 1; voter 1 prefers 1 < 2 < 0. -/
def utility (i : Fin 2) (x : Fin 3) : ℕ :=
  if i = 0 then
    if x = 0 then 1 else if x = 1 then 2 else 0
  else
    if x = 0 then 2 else if x = 1 then 0 else 1

/-- The two complete native individual rankings. -/
def profile : Profile (Fin 2) (fun _ ↦ Fin 3) := Profile.ofUtility utility

/-- The strict preference of an individual is exactly the comparison of its ordinal ranks. -/
theorem profile_lt_iff (i : Fin 2) (x y : Fin 3) :
    (profile i).toPreference.lt x y ↔ utility i x < utility i y :=
  (Profile.isRepresentedBy_ofUtility utility i).lt_iff_lt

/-- Both stipulated individual rankings are tie-free. -/
theorem profile_tie_free (i : Fin 2) (x y : Fin 3) (hxy : x ≠ y) :
    (profile i).toPreference.lt x y ∨ (profile i).toPreference.lt y x := by
  simp only [profile_lt_iff]
  fin_cases i <;> fin_cases x <;> fin_cases y
  all_goals first | exact (hxy rfl).elim | norm_num [utility]

/-- Strict Pareto at a fixed native profile, without requiring social completeness. -/
def StrictPareto (P : Profile (Fin 2) (fun _ ↦ Fin 3)) (R : Preference (Fin 3)) : Prop :=
  ∀ x y, (∀ i, (P i).toPreference.lt x y) → R.lt x y

/-- A specified individual decides both orientations of one pair at the fixed profile. -/
def PairRight (P : Profile (Fin 2) (fun _ ↦ Fin 3)) (R : Preference (Fin 3))
    (i : Fin 2) (x y : Fin 3) : Prop :=
  ((P i).toPreference.lt x y → R.lt x y) ∧
    ((P i).toPreference.lt y x → R.lt y x)

/-- Exact unanimous strict comparisons in the displayed profile. -/
theorem unanimous_iff (x y : Fin 3) :
    (∀ i, (profile i).toPreference.lt x y) ↔ x = 2 ∧ y = 0 := by
  fin_cases x <;> fin_cases y <;> norm_num [profile_lt_iff, utility, Fin.forall_fin_two]

/-- The two rights antecedents and the unanimous edge all hold at this profile. -/
theorem obligations_active :
    (profile 0).toPreference.lt 0 1 ∧
    (profile 1).toPreference.lt 1 2 ∧
    (∀ i, (profile i).toPreference.lt 2 0) := by
  refine ⟨?_, ?_, (unanimous_iff 2 0).mpr ⟨rfl, rfl⟩⟩
  · norm_num [profile_lt_iff, utility]
  · norm_num [profile_lt_iff, utility]

/-- Pareto imposes exactly one strict social edge at this profile. -/
theorem pareto_iff (R : Preference (Fin 3)) :
    StrictPareto profile R ↔ R.lt 2 0 := by
  constructor
  · intro h
    exact h 2 0 obligations_active.2.2
  · intro h x y hy
    obtain ⟨rfl, rfl⟩ := (unanimous_iff x y).mp hy
    exact h

/-- The first pair-right imposes exactly its active strict direction. -/
theorem right_zero_iff (R : Preference (Fin 3)) :
    PairRight profile R 0 0 1 ↔ R.lt 0 1 := by
  constructor
  · intro h
    exact h.1 obligations_active.1
  · intro h
    refine ⟨fun _ ↦ h, fun hrev ↦ ?_⟩
    exact ((profile 0).toPreference.lt_asymm obligations_active.1 hrev).elim

/-- The second pair-right imposes exactly its active strict direction. -/
theorem right_one_iff (R : Preference (Fin 3)) :
    PairRight profile R 1 1 2 ↔ R.lt 1 2 := by
  constructor
  · intro h
    exact h.1 obligations_active.2.1
  · intro h
    refine ⟨fun _ ↦ h, fun hrev ↦ ?_⟩
    exact ((profile 1).toPreference.lt_asymm obligations_active.2.1 hrev).elim

/-- No transitive social preference satisfies all three obligations. -/
theorem incompatible (R : Preference (Fin 3)) :
    ¬ (StrictPareto profile R ∧ PairRight profile R 0 0 1 ∧ PairRight profile R 1 1 2) := by
  intro h
  exact no_strict_triangle R 0 1 2
    ((right_zero_iff R).mp h.2.1) ((right_one_iff R).mp h.2.2) ((pareto_iff R).mp h.1)

/-- Social ranking 0 < 1 < 2, used when Pareto is dropped. -/
def increasing : CompletePreference (Fin 3) := CompletePreference.ofUtility (fun x ↦ x.val)

/-- The increasing social ranking is tie-free, like the two individual rankings. -/
theorem increasing_tie_free (x y : Fin 3) (hxy : x ≠ y) :
    increasing.toPreference.lt x y ∨ increasing.toPreference.lt y x := by
  have h : x.val ≠ y.val := fun he ↦ hxy (Fin.ext he)
  simpa only [increasing, CompletePreference.toPreference_ofUtility,
    Preference.ofUtility_lt_iff] using lt_or_gt_of_ne h

/-- Keeping only the two pair-rights permits a tie-free complete ranking and violates Pareto. -/
theorem drop_pareto :
    ¬ StrictPareto profile increasing.toPreference ∧
    PairRight profile increasing.toPreference 0 0 1 ∧
    PairRight profile increasing.toPreference 1 1 2 := by
  rw [pareto_iff, right_zero_iff, right_one_iff]
  norm_num [increasing]

/-- Keeping Pareto and the second right permits voter 1's ranking, but not the first right. -/
theorem drop_zero_right :
    StrictPareto profile (profile 1).toPreference ∧
    ¬ PairRight profile (profile 1).toPreference 0 0 1 ∧
    PairRight profile (profile 1).toPreference 1 1 2 := by
  rw [pareto_iff, right_zero_iff, right_one_iff]
  norm_num [profile_lt_iff, utility]

/-- Keeping Pareto and the first right permits voter 0's ranking, but not the second right. -/
theorem drop_one_right :
    StrictPareto profile (profile 0).toPreference ∧
    PairRight profile (profile 0).toPreference 0 0 1 ∧
    ¬ PairRight profile (profile 0).toPreference 1 1 2 := by
  rw [pareto_iff, right_zero_iff, right_one_iff]
  norm_num [profile_lt_iff, utility]

/-- Exact feasible subsets of the three fixed requirements, even with a complete tie-free output. -/
theorem selected_requirements_iff (p r₀ r₁ : Prop) :
    (∃ R : CompletePreference (Fin 3),
      (∀ x y, x ≠ y → R.toPreference.lt x y ∨ R.toPreference.lt y x) ∧
      (p → StrictPareto profile R.toPreference) ∧
      (r₀ → PairRight profile R.toPreference 0 0 1) ∧
      (r₁ → PairRight profile R.toPreference 1 1 2)) ↔ ¬ (p ∧ r₀ ∧ r₁) := by
  constructor
  · rintro ⟨R, _, hp, h₀, h₁⟩ ⟨hP, h0, h1⟩
    exact incompatible R.toPreference ⟨hp hP, h₀ h0, h₁ h1⟩
  · intro h
    by_cases hp : p
    · by_cases h₀ : r₀
      · have h₁ : ¬ r₁ := fun hr ↦ h ⟨hp, h₀, hr⟩
        exact ⟨profile 0, profile_tie_free 0, fun _ ↦ drop_one_right.1,
          fun _ ↦ drop_one_right.2.1, fun hr ↦ (h₁ hr).elim⟩
      · exact ⟨profile 1, profile_tie_free 1, fun _ ↦ drop_zero_right.1,
          fun hr ↦ (h₀ hr).elim, fun _ ↦ drop_zero_right.2.2⟩
    · exact ⟨increasing, increasing_tie_free, fun hP ↦ (hp hP).elim,
        fun _ ↦ drop_pareto.2.1, fun _ ↦ drop_pareto.2.2⟩

end MathEconLibExamples.Choice.SenRights
