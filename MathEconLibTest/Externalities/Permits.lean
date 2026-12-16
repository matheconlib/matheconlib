/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import MathEconLib

/-! Pins of the permit statements through the umbrella import. -/

open MathEconLib.Externalities.SupportingPrice

namespace MathEconLibTest.Externalities.Permits

variable {I : Type*} {A : I → Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

example [Fintype I] {P : Problem I A E} {L : E →ₗ[ℝ] ℝ} {b lam : ℝ} {a : (i : I) → A i}
    (h : P.IsPermitEquilibrium L b lam a) : P.IsPriceResponse (lam • L) a :=
  h.isPriceResponse

example [Fintype I] {P : Problem I A E} {L : E →ₗ[ℝ] ℝ} {tau : ℝ} {a : (i : I) → A i}
    (h : P.IsPriceResponse (tau • L) a) (htau : 0 ≤ tau) :
    P.IsPermitEquilibrium L (L (P.aggregate a)) tau a :=
  h.isPermitEquilibrium_at_aggregate htau

example [Fintype I] {P : Problem I A E} {L : E →ₗ[ℝ] ℝ} {b lam : ℝ} {a : (i : I) → A i} :
    P.IsPermitEquilibrium L b lam a ↔ P.IsPriceResponse (lam • L) a ∧ 0 ≤ lam ∧
      L (P.aggregate a) ≤ b ∧ (lam = 0 ∨ L (P.aggregate a) = b) :=
  Problem.isPermitEquilibrium_iff

example [Fintype I] {P : Problem I A E} {L : E →ₗ[ℝ] ℝ} {b lam : ℝ} {a : (i : I) → A i}
    (h : P.IsPermitEquilibrium L b lam a) : a ∈ P.capFeasibleProfiles L b :=
  h.mem_capFeasibleProfiles

example [Fintype I] {P : Problem I A E} {L : E →ₗ[ℝ] ℝ} {b lam : ℝ} {a : (i : I) → A i}
    (h : P.IsPermitEquilibrium L b lam a) :
    IsMaxOn P.totalBenefit (P.capFeasibleProfiles L b) a :=
  h.isMaxOn_totalBenefit

example [Fintype I] {P : Problem I A E} {L : E →ₗ[ℝ] ℝ} {b lam : ℝ} {a : (i : I) → A i}
    (h : P.IsPermitEquilibrium L b lam a) (hD : ∀ z z', P.damage z = P.damage z') :
    a ∈ P.capWelfareMaximizers L b :=
  h.mem_capWelfareMaximizers_of_damage_const hD

#print axioms Problem.IsPermitEquilibrium.isMaxOn_totalBenefit
#print axioms Problem.IsPermitEquilibrium.mem_capWelfareMaximizers_of_damage_const

end MathEconLibTest.Externalities.Permits
