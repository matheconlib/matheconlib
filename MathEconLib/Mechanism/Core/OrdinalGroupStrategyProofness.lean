/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism.Core.CoalitionalDeviation

/-!
# Ordinal group strategy-proofness

An assignment rule maps reports to a profile of assignments. Each agent compares her assignments
under her preorder at the reference profile. The same report domain governs the reference and
alternative profiles, including when admissibility couples reports.

Strong group strategy-proofness implies weak group strategy-proofness, which rules out a strict
gain from a singleton deviation. The singleton condition has an equivalent single-update form.
-/

@[expose] public section

namespace MathEconLib.Mechanism

variable {I : Type*} {R : I → Type*} {A : I → Type*}
variable (D : Set (Profile R)) (assignment : Profile R → Profile A)
  (preference : Profile R → (i : I) → Preorder (A i))

/-- No admissible deviation makes every member of a nonempty coalition strictly better off.
Each member uses her preorder at the reference profile. -/
def WeakGroupStrategyProofOn : Prop :=
  ∀ P P' T, T.Nonempty → IsCoalitionalDeviationOn D T P P' →
    ¬ ∀ i ∈ T, (preference P i).lt (assignment P i) (assignment P' i)

/-- No admissible deviation makes everyone in the coalition weakly better off and someone
strictly better off. Each member uses her preorder at the reference profile. -/
def StrongGroupStrategyProofOn : Prop :=
  ∀ P P' T, IsCoalitionalDeviationOn D T P P' →
    ¬ ((∀ i ∈ T, (preference P i).le (assignment P i) (assignment P' i)) ∧
      ∃ i ∈ T, (preference P i).lt (assignment P i) (assignment P' i))

/-- An agent cannot strictly improve her assignment at an admissible profile by changing only her
own report to another admissible one. She uses her preorder at the reference profile. -/
def SingletonStrategyProofOn : Prop :=
  ∀ P P' i, IsCoalitionalDeviationOn D {i} P P' →
    ¬ (preference P i).lt (assignment P i) (assignment P' i)

variable {D assignment preference}

/-- Unanimous strict gains in a nonempty coalition give a weak gain for everyone and a strict
gain for at least one member. -/
theorem StrongGroupStrategyProofOn.weakGroupStrategyProofOn
    (h : StrongGroupStrategyProofOn D assignment preference) :
    WeakGroupStrategyProofOn D assignment preference := by
  rintro P P' T ⟨i, hi⟩ hdev hgain
  exact h P P' T hdev
    ⟨fun j hj ↦ @le_of_lt _ (preference P j) _ _ (hgain j hj), i, hi, hgain i hi⟩

/-- A strict gain for a single agent is a unanimous strict gain for the singleton coalition. -/
theorem WeakGroupStrategyProofOn.singletonStrategyProofOn
    (h : WeakGroupStrategyProofOn D assignment preference) :
    SingletonStrategyProofOn D assignment preference := by
  intro P P' i hdev hgain
  apply h P P' {i} (Set.singleton_nonempty i) hdev
  intro j hj
  obtain rfl := Set.mem_singleton_iff.mp hj
  exact hgain

/-- A unilateral deviation can be expressed by updating a single report, with both profiles in
the domain. -/
theorem singletonStrategyProofOn_iff_update [DecidableEq I] :
    SingletonStrategyProofOn D assignment preference ↔
      ∀ P ∈ D, ∀ i (r : R i), Function.update P i r ∈ D →
        ¬ (preference P i).lt (assignment P i) (assignment (Function.update P i r) i) := by
  constructor
  · intro h P hP i r hr
    exact h P (Function.update P i r) i
      (isCoalitionalDeviationOn_singleton_iff.mpr ⟨hP, hr, by simp⟩)
  · intro h P P' i hdev
    obtain ⟨hP, hP', heq⟩ := isCoalitionalDeviationOn_singleton_iff.mp hdev
    rw [heq] at hP' ⊢
    exact h P hP i (P' i) hP'

end MathEconLib.Mechanism
