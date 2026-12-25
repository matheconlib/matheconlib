/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLibExamples.Econometrics.BinaryEncouragement

/-!
# Compatibility pins for binary encouragement with one-sided noncompliance

Compile-time checks of the public statements of
`MathEconLibExamples.Econometrics.BinaryEncouragement`. Each pin fixes a declaration's type, so an
accidental change to a hypothesis or conclusion fails the build. The last section applies the
theorems to a table that no law produces. This module belongs to `MathEconLibTest`.
-/

-- This module contains only `example`s and private declarations.
set_option linter.privateModule false

open MathEconLib.CausalInference (PotentialResponse)
open MathEconLib.Identification MathEconLib.Probability
open MathEconLib.Examples.Econometrics.BinaryEncouragement

namespace EconometricsCompatibility

example (z : Bool) (t : ResponseType) :
    recorded z t =
      (receipt t z,
        PotentialResponse.comp (fun d r ↦ outcome r d) (fun arm r ↦ receipt r arm) z t) :=
  rfl

-- A fixed instrument selects one arm of the schedules before any law is specified.
example (z : Bool) (t : ResponseType) :
    let D : PotentialResponse Bool ResponseType Bool := fun arm r ↦ receipt r arm
    let Y : PotentialResponse Bool ResponseType Bool := fun d r ↦ outcome r d
    let Z : ResponseType → Bool := fun _ ↦ z
    recorded z t =
      (PotentialResponse.select D Z t,
        PotentialResponse.select Y (PotentialResponse.select D Z) t) := by
  intro D Y Z
  exact congrArg (Prod.mk (receipt t z)) (congrFun (PotentialResponse.select_comp Y D Z) t)

/-! ### Identification with one-sided noncompliance -/

example {P : FinDist ResponseType} (hP : ∀ y, arms P false (true, y) = 0) {t : ResponseType}
    (ht : receipt t false = true) : P t = 0 :=
  eq_zero_of_receipt hP ht

example {p : Bool → FinDist (Bool × Bool)} (hp : ∀ y, p false (true, y) = 0) :
    identifiedSet Set.univ arms (fun P ↦ (ate P, treatableShare P)) p =
      {x | (∀ y, p true (false, y) ≤ p false (false, y)) ∧
        x.2 ∈ Set.Icc 0 (p true (false, false) + p true (false, true)) ∧
        x.1 = p true (true, true) - p false (false, true) + x.2} :=
  identifiedSet_ate_treatableShare hp

example {p : Bool → FinDist (Bool × Bool)} (hp : ∀ y, p false (true, y) = 0)
    (hc : ∀ y, p true (false, y) ≤ p false (false, y)) :
    identifiedSet Set.univ arms ate p =
      Set.Icc (p true (true, true) - p false (false, true))
        (p true (true, true) - p false (false, true) +
          (p true (false, false) + p true (false, true))) :=
  identifiedSet_ate hp hc

example {P : FinDist ResponseType} (hP : ∀ y, arms P false (true, y) = 0) :
    complierShare P = arms P true (true, true) + arms P true (true, false) :=
  complierShare_eq hP

example {P : FinDist ResponseType} (hP : ∀ y, arms P false (true, y) = 0)
    (hpos : 0 < arms P true (true, true) + arms P true (true, false)) :
    late P = (arms P true (true, true) + arms P true (false, true) - arms P false (false, true)) /
      (arms P true (true, true) + arms P true (true, false)) :=
  late_eq hP hpos

example {p : Bool → FinDist (Bool × Bool)} (hp : ∀ y, p false (true, y) = 0)
    (hc : ∀ y, p true (false, y) ≤ p false (false, y))
    (hpos : 0 < p true (true, true) + p true (true, false)) :
    identifiedSet Set.univ arms (fun P ↦ (late P, ate P)) p =
      {(p true (true, true) + p true (false, true) - p false (false, true)) /
          (p true (true, true) + p true (true, false))} ×ˢ
        Set.Icc (p true (true, true) - p false (false, true))
          (p true (true, true) - p false (false, true) +
            (p true (false, false) + p true (false, true))) :=
  identifiedSet_late_ate hp hc hpos

/-! ### The experiment with a positive effect -/

example :
    identifiedSet Set.univ arms (fun P ↦ (ate P, treatableShare P)) trial =
      {x | x.1 = 1 / 2 + x.2 ∧ x.2 ∈ Set.Icc 0 (1 / 2)} :=
  trial_joint

example :
    identifiedSet Set.univ arms (fun P ↦ (late P, ate P)) trial = {1} ×ˢ Set.Icc (1 / 2) 1 :=
  trial_late_ate

example :
    identifiedSet Set.univ arms (fun P ↦ (alwaysTakerShare P, ate P)) trial =
      {0} ×ˢ Set.Icc (1 / 2) 1 :=
  trial_alwaysTakerShare_ate

/-! ### The experiment without compliers -/

example {r : FinDist Bool} {P : FinDist ResponseType} (hP : arms P = untreated r) :
    complierShare P = 0 :=
  untreated_complierShare hP

example (r : FinDist Bool) :
    identifiedSet Set.univ arms ate (untreated r) = Set.Icc (-r true) (1 - r true) :=
  untreated_ate r

/-! ### The experiment with perfect compliance -/

example (r₀ r₁ : FinDist Bool) :
    identifiedSet Set.univ arms ate (compliant r₀ r₁) = {r₁ true - r₀ true} :=
  compliant_ate r₀ r₁

/-! ### The impossible experiment -/

example {Target : Type*} (T : FinDist ResponseType → Target) :
    identifiedSet Set.univ arms T impossible = ∅ :=
  impossible_identifiedSet T

/-! ### An impossible experiment with a positive first stage -/

/-- Nobody in the control arm has treatment or a positive outcome. Everybody in the encouraged arm
has a positive outcome, and half are treated. -/
private noncomputable def incompatible : Bool → FinDist (Bool × Bool)
  | false => FinDist.pure (false, false)
  | true => ⟨fun x ↦ if x.2 then 1 / 2 else 0, fun x ↦ by positivity, by
      norm_num [Fintype.sum_prod_type]⟩

private theorem incompatible_control (x : Bool × Bool) :
    incompatible false x = if (false, false) = x then 1 else 0 := FinDist.pure_apply _ x

private theorem incompatible_encouraged (x : Bool × Bool) :
    incompatible true x = if x.2 then 1 / 2 else 0 := rfl

private theorem incompatible_joint :
    identifiedSet Set.univ arms (fun P ↦ (ate P, treatableShare P)) incompatible = ∅ := by
  rw [identifiedSet_ate_treatableShare (by simp [incompatible_control])]
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  have h := hx.1 true
  norm_num [incompatible_encouraged, incompatible_control] at h

example : 0 < incompatible true (true, true) + incompatible true (true, false) := by
  norm_num [incompatible_encouraged]

example : identifiedSet Set.univ arms (fun P ↦ (late P, ate P)) incompatible = ∅ :=
  identifiedSet_eq_empty_iff.mpr (identifiedSet_eq_empty_iff.mp incompatible_joint)

end EconometricsCompatibility
