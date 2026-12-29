/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-!
# Exact residualization regression

The observation is (3,5), controls affect only the first coordinate and
the signal design is the identity. With a nonnegative first signal
coordinate, precisely the nonnegative values are observationally possible
for that coordinate. The second coordinate is point identified; deleting
both coordinates would destroy this information.
-/

set_option linter.privateModule false

open MathEconLib.Identification

namespace MathEconLibTest.ResidualIdentification

private abbrev Y := ℚ × ℚ
private def C : ℚ →ₗ[ℚ] Y := LinearMap.inl ℚ ℚ ℚ
private def X : Y →ₗ[ℚ] Y := LinearMap.id
private def R : Y →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ
private def M : Set Y := {b | 0 ≤ b.1}
private def p : Y := (3, 5)

private theorem ker_exact : R.ker = C.range := LinearMap.ker_snd _ _ _

/-- The first-coordinate target has an exact nontrivial half-line identified set. -/
theorem first_coordinate_set :
    identifiedSet {z : ℚ × Y | z.2 ∈ M} (C.coprod X) (Prod.fst ∘ Prod.snd) p =
      Set.Ici (0 : ℚ) := by
  rw [identifiedSet_coprod_eq_residual C X R ker_exact M Prod.fst p]
  ext v
  simp only [mem_identifiedSet, Set.mem_Ici]
  constructor
  · rintro ⟨b, hb, _, hv⟩
    exact hv ▸ hb
  · intro hv
    exact ⟨(v, 5), hv, rfl, rfl⟩

/-- The original observation has a readout annihilating the control and
identifying the second signal coordinate. -/
theorem second_coordinate_identified :
    IsPointIdentified Set.univ (C.coprod X) (R.comp (LinearMap.snd ℚ ℚ Y)) p := by
  apply (isPointIdentified_coprod_iff_control_annihilator C X R p
    ⟨(3, (0, 5)), by
      change ((3 : ℚ) + 0, (0 : ℚ) + 5) = (3, 5)
      norm_num⟩).mpr
  refine ⟨R, LinearMap.ext ?_, LinearMap.ext ?_⟩
  · intro a
    rfl
  · intro b
    rfl

/-- Merely annihilating the controls is insufficient: the zero readout
also removes the identified second coordinate. -/
theorem overpruned_residual_fails :
    identifiedSet {z : ℚ × Y | z.2 ∈ (Set.univ : Set Y)}
      (C.coprod X) (Prod.snd ∘ Prod.snd) p ≠
      identifiedSet Set.univ ((0 : Y →ₗ[ℚ] ℚ).comp X) Prod.snd 0 := by
  intro he
  have hr : (0 : ℚ) ∈
      identifiedSet Set.univ ((0 : Y →ₗ[ℚ] ℚ).comp X) Prod.snd 0 :=
    mem_identifiedSet.mpr ⟨(0, 0), Set.mem_univ _, rfl, rfl⟩
  rw [← he] at hr
  obtain ⟨⟨a, b⟩, _, hobs, hval⟩ := mem_identifiedSet.mp hr
  have h := congrArg Prod.snd hobs
  change 0 + b.2 = 5 at h
  change b.2 = 0 at hval
  norm_num [hval] at h

end MathEconLibTest.ResidualIdentification

#print axioms MathEconLib.Identification.identifiedSet_coprod_eq_residual
#print axioms MathEconLib.Identification.identifiedSet_coprod_eq_residual_iff
#print axioms MathEconLib.Identification.identifiedSet_coprod_eq_quotient
#print axioms MathEconLib.Identification.isPointIdentified_coprod_iff_control_annihilator
#print axioms MathEconLibTest.ResidualIdentification.first_coordinate_set
#print axioms MathEconLibTest.ResidualIdentification.second_coordinate_identified
#print axioms MathEconLibTest.ResidualIdentification.overpruned_residual_fails
