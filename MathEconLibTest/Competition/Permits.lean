/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import MathEconLib

/-! Pins of the permit statements through the umbrella import. -/

open MathEconLib.Competition.SupportingPrice

namespace MathEconLibTest.Competition.Permits

variable {I : Type*} {A : I → Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

example [Fintype I] {P : Problem I A E} {L : E →ₗ[ℝ] ℝ} {b lam : ℝ} {a : (i : I) → A i}
    (h : P.IsPermitEquilibrium L b lam a) : P.IsPriceResponse (lam • L) a :=
  h.isPriceResponse

example [Fintype I] {P : Problem I A E} {L : E →ₗ[ℝ] ℝ} {tau : ℝ} {a : (i : I) → A i}
    (h : P.IsPriceResponse (tau • L) a) (htau : 0 ≤ tau) :
    P.IsPermitEquilibrium L (L (P.aggregate a)) tau a :=
  Problem.isPermitEquilibrium_of_isPriceResponse h htau

example [Fintype I] {P : Problem I A E} {L : E →ₗ[ℝ] ℝ} {b lam : ℝ} {a : (i : I) → A i}
    (h : P.IsPermitEquilibrium L b lam a) (hD : ∀ z z', P.damage z = P.damage z') :
    a ∈ P.capWelfareMaximizers L b :=
  h.mem_capWelfareMaximizers_of_damage_const hD

#print axioms Problem.IsPermitEquilibrium.mem_capWelfareMaximizers_of_damage_const

end MathEconLibTest.Competition.Permits
