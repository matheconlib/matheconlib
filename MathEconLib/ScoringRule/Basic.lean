/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Filter.Extr

/-!
# Scoring rules on measurable outcome spaces

The true law governs the outcome for every report. Propriety requires integrability for every
admissible belief–report pair; the totalized Bochner integral alone does not ensure finite scores.

## References

Tilmann Gneiting and Adrian E. Raftery, *Strictly Proper Scoring Rules, Prediction, and
Estimation*, JASA 102 (2007), §2. <https://doi.org/10.1198/016214506000001437>
-/

@[expose] public noncomputable section

open MeasureTheory

namespace MathEconLib

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real-valued reward for an admissible report and a realized outcome. -/
abbrev ScoringRule (D : Set (ProbabilityMeasure Ω)) := D → Ω → ℝ

namespace ScoringRule

variable {D E : Set (ProbabilityMeasure Ω)} (S : ScoringRule D)

/-- Expected reward for report `Q` when the outcome has law `P`.
This uses the totalized real Bochner integral. As a finite expectation it requires `S Q`
to be integrable under `P`. -/
def expectedScore (P Q : D) : ℝ :=
  ∫ y, S Q y ∂(P.val : Measure Ω)

/-- Expected reward from reporting the true law. -/
def truthfulScore (P : D) : ℝ := S.expectedScore P P

/-- The truthful expected score minus the reported expected score, both under `P`.
Both integrals are totalized; a finite comparison requires the truthful row `S P` and
the reported row `S Q` to be integrable under `P`. Propriety implies nonnegativity. -/
def regret (P Q : D) : ℝ := S.truthfulScore P - S.expectedScore P Q

/-- Every admissible report's reward is integrable under every admissible true law. -/
def HasIntegrableScores : Prop :=
  ∀ P Q : D, Integrable (S Q) (P.val : Measure Ω)

/-- Truthful reporting maximizes expected reward, and all score comparisons are integrable. -/
structure IsProper : Prop where
  /-- Every score comparison has an integrable reward. -/
  integrable : S.HasIntegrableScores
  /-- Truthful reporting is optimal for each admissible belief. -/
  isMaxOn : ∀ P : D, IsMaxOn (S.expectedScore P) Set.univ P

/-- Truthful reporting uniquely maximizes expected reward. -/
structure IsStrictlyProper : Prop extends IsProper S where
  /-- Every distinct admissible report gives strictly less expected reward. -/
  strict : ∀ P Q : D, Q ≠ P → S.expectedScore P Q < S.truthfulScore P

/-- Propriety is all-pairs integrability together with pointwise truthful optimality. -/
theorem isProper_iff :
    S.IsProper ↔ S.HasIntegrableScores ∧
      ∀ P Q : D, S.expectedScore P Q ≤ S.truthfulScore P := by
  constructor
  · exact fun h ↦ ⟨h.integrable, fun P Q ↦ (isMaxOn_univ_iff.mp (h.isMaxOn P)) Q⟩
  · exact fun ⟨hi, ho⟩ ↦ ⟨hi, fun P ↦ isMaxOn_univ_iff.mpr (ho P)⟩

/-- Strict comparisons and integrability suffice for strict propriety. -/
theorem isStrictlyProper_iff :
    S.IsStrictlyProper ↔ S.HasIntegrableScores ∧
      ∀ P Q : D, Q ≠ P → S.expectedScore P Q < S.truthfulScore P := by
  refine ⟨fun h ↦ ⟨h.toIsProper.integrable, h.strict⟩, ?_⟩
  rintro ⟨hi, hs⟩
  refine ⟨(S.isProper_iff).2 ⟨hi, ?_⟩, hs⟩
  intro P Q
  by_cases h : Q = P
  · subst Q
    exact le_rfl
  · exact (hs P Q h).le

/-- A proper score is at least as good in expectation at the truthful report. -/
theorem IsProper.expectedScore_le {S : ScoringRule D} (h : S.IsProper) (P Q : D) :
    S.expectedScore P Q ≤ S.truthfulScore P :=
  (S.isProper_iff.mp h).2 P Q

/-- A strictly proper score gives strictly less expected reward to a distinct report. -/
theorem IsStrictlyProper.expectedScore_lt {S : ScoringRule D} (h : S.IsStrictlyProper)
    (P Q : D) (hQP : Q ≠ P) : S.expectedScore P Q < S.truthfulScore P :=
  h.strict P Q hQP

/-- There is no regret from reporting truthfully. -/
@[simp] theorem regret_self (P : D) : S.regret P P = 0 := sub_self _

/-- Expected regret is nonnegative for a proper rule. -/
theorem IsProper.regret_nonneg {S : ScoringRule D} (h : S.IsProper) (P Q : D) :
    0 ≤ S.regret P Q := sub_nonneg.mpr (h.expectedScore_le P Q)

/-- A strictly proper score has zero regret only at the truthful report. -/
theorem IsStrictlyProper.regret_eq_zero_iff {S : ScoringRule D} (h : S.IsStrictlyProper)
    (P Q : D) : S.regret P Q = 0 ↔ Q = P := by
  refine ⟨fun hz ↦ ?_, fun he ↦ he ▸ S.regret_self P⟩
  by_contra hn
  exact (ne_of_gt (sub_pos.mpr (h.strict P Q hn))) hz

/-- Restrict admissible beliefs and reports to a smaller domain. -/
def restrict (h : E ⊆ D) : ScoringRule E := fun Q y ↦ S (Set.inclusion h Q) y

/-- Restriction uses the same law and the same report in the ambient domain. -/
@[simp] theorem expectedScore_restrict (h : E ⊆ D) (P Q : E) :
    (S.restrict h).expectedScore P Q = S.expectedScore (Set.inclusion h P) (Set.inclusion h Q) :=
  rfl

/-- Restriction preserves propriety. -/
theorem IsProper.restrict {S : ScoringRule D} (hS : S.IsProper) (h : E ⊆ D) :
    (S.restrict h).IsProper :=
  ((S.restrict h).isProper_iff).2
    ⟨fun P Q ↦ hS.integrable (Set.inclusion h P) (Set.inclusion h Q),
      fun P Q ↦ hS.expectedScore_le (Set.inclusion h P) (Set.inclusion h Q)⟩

/-- Restriction preserves strict propriety because domain inclusion is injective. -/
theorem IsStrictlyProper.restrict {S : ScoringRule D} (hS : S.IsStrictlyProper) (h : E ⊆ D) :
    (S.restrict h).IsStrictlyProper :=
  ⟨hS.toIsProper.restrict h, fun P Q hn ↦
    hS.strict (Set.inclusion h P) (Set.inclusion h Q)
      (fun he ↦ hn (Set.inclusion_injective h he))⟩

end ScoringRule

end MathEconLib
