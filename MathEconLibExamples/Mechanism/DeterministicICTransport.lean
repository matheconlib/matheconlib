/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism.Core.DeterministicIC
public import Mathlib.Tactic.FinCases

/-!
# Matching incentives and report coverage

Two agents have one type each, choose L or R, and both strictly prefer matching actions. Both are
prescribed L. This is ex-post IC but not DSIC, despite own-type-dependent comparisons: prescribed
indirect actions omit R. The private-values converse therefore retains direct truthful reporting
on the full product domain.

Restricting only the second agent's report map to L makes the induced mechanism DSIC, although
the first agent's map remains surjective. This pins the opponents' action coverage needed for
DSIC reflection. A separate direct own-type comparison on the same outcome rule supplies positive
applications of the qualified converse and surjective relabeling. Comparisons keep true types
fixed; transfers are zero data and no participation claim is made.
-/

@[expose] public section

namespace MathEconLib.Examples.Mechanism.DeterministicICTransport

open MathEconLib.Mechanism

inductive Action where
  | L | R
  deriving DecidableEq

instance : Fintype Action where
  elems := {.L, .R}
  complete a := match a with
    | .L => by simp
    | .R => by simp

/-- The allocation records both chosen actions. -/
def mechanism : MathEconLib.Mechanism (Fin 2) (fun _ ↦ Action) (Fin 2 → Action) where
  outcome := id
  transfer _ _ := 0

def matching (a : Fin 2 → Action) : Prop := a 0 = a 1

/-- Matching is strictly better than mismatch, independently of the singleton true types. -/
def comparison (_ : Fin 2) (_ : Fin 2 → Unit)
    (c d : (Fin 2 → Action) × (Fin 2 → ℝ)) : Prop := matching c.1 → matching d.1

def prescribed (_ : Fin 2) (_ : Unit) : Action := .L

def mismatch (i : Fin 2) : Action := if i = 0 then .L else .R

theorem strictly_prefers_matching (i : Fin 2) (θ : Fin 2 → Unit) :
    comparison i θ (mismatch, fun _ ↦ 0) ((fun _ ↦ .L), fun _ ↦ 0) ∧
      ¬comparison i θ ((fun _ ↦ .L), fun _ ↦ 0) (mismatch, fun _ ↦ 0) := by
  simp [comparison, matching, mismatch]

theorem comparison_private :
    ∀ i θ θ', θ i = θ' i → ∀ c d, comparison i θ c d ↔ comparison i θ' c d :=
  fun _ _ _ _ _ _ ↦ Iff.rfl

/-- At intended LL, no unilateral deviation is preferred to matching. -/
theorem matching_isExPostICWith : mechanism.IsExPostICWith comparison prescribed := by
  simp [Mechanism.isExPostICWith_iff, comparison, matching, mechanism, prescribed]

/-- If the opponent reports R, deviating to R beats the prescribed L. -/
theorem matching_not_isDSICWith : ¬mechanism.IsDSICWith comparison prescribed := by
  intro h
  have hbad := (Mechanism.isDSICWith_iff _ _ _).mp h (fun _ ↦ ()) 0 (fun _ ↦ .R)
  simp [comparison, matching, mechanism, prescribed] at hbad

/-- Agent zero retains both actions, while agent one's report always maps to L. -/
def restrictReport (i : Fin 2) (a : Action) : Action := if i = 0 then a else .L

theorem restrictReport_first_surjective : Function.Surjective (restrictReport 0) :=
  fun a ↦ ⟨a, rfl⟩

theorem restrictReport_second_not_surjective : ¬Function.Surjective (restrictReport 1) := by
  decide

theorem restrictReport_prescribed :
    ∀ i t, restrictReport i (prescribed i t) = prescribed i t := by
  simp [restrictReport, prescribed]

/-- Forward ex-post transport permits a report restriction without surjectivity. -/
theorem restricted_isExPostICWith :
    (mechanism.comap restrictReport).IsExPostICWith comparison prescribed :=
  matching_isExPostICWith.comap restrictReport restrictReport_prescribed

/-- Restricting the opponent can remove the profitable deviation contexts. -/
theorem restricted_isDSICWith :
    (mechanism.comap restrictReport).IsDSICWith comparison prescribed := by
  rw [Mechanism.isDSICWith_iff]
  intro θ i a
  fin_cases i <;>
    simp [Mechanism.outcome_comap, comparison, matching, mechanism, restrictReport, prescribed]

/-- Private values alone do not make the indirect prescribed LL strategies dominant. -/
theorem indirect_boundary :
    mechanism.IsExPostICWith comparison prescribed ∧ ¬mechanism.IsDSICWith comparison prescribed :=
  ⟨matching_isExPostICWith, matching_not_isDSICWith⟩

/-- A surjective own report map is insufficient when an opponent's map omits actions. -/
theorem opponents_coverage_boundary :
    Function.Surjective (restrictReport 0) ∧
      (mechanism.comap restrictReport).IsDSICWith comparison prescribed ∧
        ¬mechanism.IsDSICWith comparison prescribed :=
  ⟨restrictReport_first_surjective, restricted_isDSICWith, matching_not_isDSICWith⟩

/-- Direct types now describe the agent's desired own action, rather than a singleton type. -/
def ownComparison (i : Fin 2) (θ : Fin 2 → Action)
    (c d : (Fin 2 → Action) × (Fin 2 → ℝ)) : Prop := c.1 i = θ i → d.1 i = θ i

theorem ownComparison_private (i : Fin 2) (θ θ' : Fin 2 → Action) (hi : θ i = θ' i)
    (c d : (Fin 2 → Action) × (Fin 2 → ℝ)) :
    ownComparison i θ c d ↔ ownComparison i θ' c d := by
  simp only [ownComparison, hi]

theorem own_isExPostICWith : mechanism.IsExPostICWith ownComparison (fun _ ↦ id) := by
  simp [Mechanism.isExPostICWith_iff, ownComparison, mechanism]

/-- The named private-values converse applies to this direct truthful full-domain client. -/
theorem own_isDSICWith : mechanism.IsDSICWith ownComparison (fun _ ↦ id) :=
  (mechanism.isExPostICWith_iff_isDSICWith_of_privateValues
    ownComparison ownComparison_private).mp own_isExPostICWith

def flip : Action → Action
  | .L => .R
  | .R => .L

/-- A genuinely player-specific relabeling: flip agent zero's labels and retain agent one's. -/
def reportMap (i : Fin 2) (a : Action) : Action := if i = 0 then flip a else a

theorem reportMap_involutive : ∀ i, Function.Involutive (reportMap i) := by
  change ∀ i a, reportMap i (reportMap i a) = a
  decide

theorem reportMap_surjective (i : Fin 2) : Function.Surjective (reportMap i) :=
  fun a ↦ ⟨reportMap i a, reportMap_involutive i a⟩

/-- Forward DSIC transport changes the intended action together with the report labels. -/
theorem relabeled_own_isDSICWith :
    (mechanism.comap reportMap).IsDSICWith ownComparison reportMap :=
  own_isDSICWith.comap reportMap reportMap_involutive

/-- The named reflection theorem recovers the original client under surjective report maps. -/
theorem relabeled_own_iff :
    (mechanism.comap reportMap).IsDSICWith ownComparison reportMap ↔
      mechanism.IsDSICWith ownComparison (fun _ ↦ id) :=
  mechanism.isDSICWith_comap_iff ownComparison reportMap reportMap_surjective
    (fun _ ↦ id) reportMap reportMap_involutive

/-- The same nontrivial relabeling transports intended ex-post play for singleton types. -/
theorem relabeled_matching_isExPostICWith :
    (mechanism.comap reportMap).IsExPostICWith comparison (fun i _ ↦ reportMap i .L) :=
  matching_isExPostICWith.comap reportMap (fun i _ ↦ reportMap_involutive i .L)

end MathEconLib.Examples.Mechanism.DeterministicICTransport
