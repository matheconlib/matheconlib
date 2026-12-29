/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import MathEconLib

/-! Pins of the finitely-many-caps statements through the umbrella import. -/

open MathEconLib.Externalities.SupportingPrice

namespace MathEconLibTest.Externalities.JointCaps

variable {I : Type*} {A : I → Type*} {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Type*}

example [Fintype I] {P : Problem I A E} {L : K → E →ₗ[ℝ] ℝ} {b : K → ℝ} {a : (i : I) → A i} :
    a ∈ P.jointlyFeasibleProfiles L b ↔ a ∈ P.feasibleProfiles ∧ ∀ k, L k (P.aggregate a) ≤ b k :=
  Problem.mem_jointlyFeasibleProfiles_iff

example [Fintype I] {P : Problem I A E} {L : K → E →ₗ[ℝ] ℝ} {b : K → ℝ} {a : (i : I) → A i} :
    a ∈ P.jointWelfareMaximizers L b ↔
      a ∈ P.jointlyFeasibleProfiles L b ∧ IsMaxOn P.welfare (P.jointlyFeasibleProfiles L b) a :=
  Problem.mem_jointWelfareMaximizers_iff

example [Fintype I] [Fintype K] {P : Problem I A E} {p : E →ₗ[ℝ] ℝ} {L : K → E →ₗ[ℝ] ℝ}
    {b lam : K → ℝ} {a : (i : I) → A i} {S : Set E}
    (h : P.IsPriceResponse (p + ∑ k, lam k • L k) a) (hcap : ∀ k, L k (P.aggregate a) ≤ b k)
    (hlam : ∀ k, 0 ≤ lam k) (hcs : ∀ k, lam k * (L k (P.aggregate a) - b k) = 0)
    (hS : Set.MapsTo P.aggregate (P.jointlyFeasibleProfiles L b) S)
    (hs : SupportsOn S P.damage p (P.aggregate a)) :
    a ∈ P.jointWelfareMaximizers L b :=
  Problem.mem_jointWelfareMaximizers_of_isPriceResponse h hcap hlam hcs hS hs

example [Fintype I] {P : Problem I A E} (L : E →ₗ[ℝ] ℝ) (b : ℝ) :
    P.jointlyFeasibleProfiles (fun _ : Unit ↦ L) (fun _ ↦ b) = P.capFeasibleProfiles L b :=
  Problem.jointlyFeasibleProfiles_unit L b

#print axioms Problem.mem_jointWelfareMaximizers_of_isPriceResponse

end MathEconLibTest.Externalities.JointCaps
