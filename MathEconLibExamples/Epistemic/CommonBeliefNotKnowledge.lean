/-
Copyright (c) 2026 Ruiz Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ruiz Chen
-/
module

public import MathEconLib.Epistemic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases

/-!
# Common `1`-belief is weaker than common knowledge

Three states `0, 1, 2` with prior weights `1, 0, 1`. The first agent's information partition is
`{{0, 1}, {2}}` and the second agent's is `{{0}, {1, 2}}`. Every part of either partition has
positive prior mass. Take `E = {0}`.

At the state `0` both agents are certain of `E`, and the posterior profile `(1, 1)` is common
`1`-belief there, with witness `{0}`. It is not common knowledge: the common-knowledge cell of
`0` is the whole space, since the state `1` links the two partitions, and at the state `2` the
first agent's posterior of `E` is `0`. The null state `1` is invisible to belief and visible to
knowledge.
-/

@[expose] public section

open MeasureTheory Setoid MathEconLib.Epistemic
open scoped ENNReal

namespace MathEconLib.Epistemic.CommonBeliefNotKnowledgeExample

/-- The prior: weight `1` on the states `0` and `2`, weight `0` on the state `1`. -/
noncomputable def prior : Measure (Fin 3) := Measure.dirac 0 + Measure.dirac 2

/-- The first agent cannot tell the states `0` and `1` apart. -/
noncomputable abbrev P₁ : Partitions (Fin 3) :=
  Partition.orderIso _ (ker fun i : Fin 3 ↦ i.val / 2)

/-- The second agent cannot tell the states `1` and `2` apart. -/
noncomputable abbrev P₂ : Partitions (Fin 3) :=
  Partition.orderIso _ (ker fun i : Fin 3 ↦ (i.val + 1) / 2)

/-- The event that the state is `0`. -/
abbrev E : Set (Fin 3) := {0}

/-- Every information cell of the first agent has positive prior mass. -/
theorem prior_partOf₁_pos (ω : Fin 3) : 0 < prior (P₁.partOf ω) := by
  rw [Partitions.partOf_orderIso]
  fin_cases ω <;> simp [prior, ker_def]

/-- Every information cell of the second agent has positive prior mass. -/
theorem prior_partOf₂_pos (ω : Fin 3) : 0 < prior (P₂.partOf ω) := by
  rw [Partitions.partOf_orderIso]
  fin_cases ω <;> simp [prior, ker_def]

/-- At the state `0`, the first agent is certain of `E`. -/
theorem posterior₁_zero : posterior P₁ prior E 0 = 1 := by
  rw [posterior, Partitions.partOf_orderIso]
  simp [prior, ker_def]

/-- At the state `0`, the second agent is certain of `E`. -/
theorem posterior₂_zero : posterior P₂ prior E 0 = 1 := by
  rw [posterior, Partitions.partOf_orderIso]
  simp [prior, ker_def]

/-- At the state `2`, the first agent's posterior of `E` is `0`. -/
theorem posterior₁_two : posterior P₁ prior E 2 = 0 := by
  rw [posterior, Partitions.partOf_orderIso]
  simp [prior, ker_def]

/-- The posterior profile `(1, 1)` is common `1`-belief at the state `0`. -/
theorem posteriorProfile_commonBelief :
    IsCommonBeliefAt ![P₁, P₂] prior 1
      {ω | ∀ i, posterior (![P₁, P₂] i) prior E ω = 1} 0 := by
  have h : ∀ i, posterior (![P₁, P₂] i) prior E 0 = 1 := fun i ↦ by
    fin_cases i
    · exact posterior₁_zero
    · exact posterior₂_zero
  refine ⟨E, rfl, fun i ω hω ↦ ?_, fun i ω hω ↦ ?_⟩
  · obtain rfl : ω = 0 := hω
    exact (h i).ge
  · obtain rfl : ω = 0 := hω
    exact (h i).ge.trans (posterior_mono fun ω' hω' ↦ by
      obtain rfl : ω' = 0 := hω'
      exact h)

/-- The common-knowledge cell of the state `0` contains the state `2`. -/
theorem two_mem_partOf_sup_zero : (2 : Fin 3) ∈ (P₁ ⊔ P₂).partOf 0 := by
  have h₁ : (1 : Fin 3) ∈ (P₁ ⊔ P₂).partOf 0 :=
    Partitions.partOf_mono le_sup_left 0 (by rw [Partitions.partOf_orderIso]; simp [ker_def])
  have h₂ : (2 : Fin 3) ∈ (P₁ ⊔ P₂).partOf 1 :=
    Partitions.partOf_mono le_sup_right 1 (by rw [Partitions.partOf_orderIso]; simp [ker_def])
  rwa [Partitions.mem_partOf_iff_partOf_eq_partOf.1 h₁] at h₂

/-- The posterior profile `(1, 1)` is not common knowledge at the state `0`. -/
theorem posteriorProfile_not_commonKnowledge :
    ¬(P₁ ⊔ P₂).partOf 0 ⊆
      {ω | posterior P₁ prior E ω = 1 ∧ posterior P₂ prior E ω = 1} := fun h ↦ by
  have := (h two_mem_partOf_sup_zero).1
  rw [posterior₁_two] at this
  exact zero_ne_one this

end MathEconLib.Epistemic.CommonBeliefNotKnowledgeExample
