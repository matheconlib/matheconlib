/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import MathEconLib

/-! Pins of the cap statements through the umbrella import. -/

open MathEconLib.Externalities.SupportingPrice

namespace MathEconLibTest.Externalities.Cap

variable {I : Type*} {A : I → Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

example [Fintype I] {P : Problem I A E} {L : E →ₗ[ℝ] ℝ} {b : ℝ} {a : (i : I) → A i} :
    a ∈ P.capFeasibleProfiles L b ↔ a ∈ P.feasibleProfiles ∧ L (P.aggregate a) ≤ b :=
  Problem.mem_capFeasibleProfiles_iff

example [Fintype I] {P : Problem I A E} {L : E →ₗ[ℝ] ℝ} {b : ℝ} {a : (i : I) → A i} :
    a ∈ P.capWelfareMaximizers L b ↔
      a ∈ P.capFeasibleProfiles L b ∧ IsMaxOn P.welfare (P.capFeasibleProfiles L b) a :=
  Problem.mem_capWelfareMaximizers_iff

example [Fintype I] {P : Problem I A E} {p : E →ₗ[ℝ] ℝ} {a a' : (i : I) → A i}
    (h : P.IsPriceResponse p a) (ha' : a' ∈ P.feasibleProfiles)
    (hs : P.damage (P.aggregate a) + p (P.aggregate a' - P.aggregate a) ≤
      P.damage (P.aggregate a')) :
    P.welfare a' ≤ P.welfare a :=
  Problem.welfare_le_of_isPriceResponse h ha' hs

example [Fintype I] {P : Problem I A E} {p L : E →ₗ[ℝ] ℝ} {b lam : ℝ} {a : (i : I) → A i}
    {S : Set E} (h : P.IsPriceResponse (p + lam • L) a) (hcap : L (P.aggregate a) ≤ b)
    (hlam : 0 ≤ lam) (hcs : lam * (L (P.aggregate a) - b) = 0)
    (hS : Set.MapsTo P.aggregate (P.capFeasibleProfiles L b) S)
    (hs : SupportsOn S P.damage p (P.aggregate a)) :
    a ∈ P.capWelfareMaximizers L b :=
  Problem.mem_capWelfareMaximizers_of_isPriceResponse h hcap hlam hcs hS hs

#print axioms Problem.mem_capWelfareMaximizers_of_isPriceResponse

end MathEconLibTest.Externalities.Cap
