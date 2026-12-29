/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
import MathEconLib

/-! Pins of the supporting-price statements through the umbrella import. -/

open MathEconLib.Externalities.SupportingPrice

namespace MathEconLibTest.Externalities.SupportingPrice

variable {I : Type*} {A : I → Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

example {P : Problem I A E} {p : E →ₗ[ℝ] ℝ} {a : (i : I) → A i} :
    P.IsPriceResponse p a ↔ ∀ i, a i ∈ P.feasible i ∧
      IsMaxOn (fun x ↦ P.benefit i x - p (P.contribution i x)) (P.feasible i) (a i) :=
  Problem.isPriceResponse_iff

example [Fintype I] {P : Problem I A E} {a : (i : I) → A i} :
    a ∈ P.welfareMaximizers ↔ a ∈ P.feasibleProfiles ∧ IsMaxOn P.welfare P.feasibleProfiles a :=
  Problem.mem_welfareMaximizers_iff

example {S : Set E} {D : E → ℝ} {p : E →ₗ[ℝ] ℝ} {z : E} :
    SupportsOn S D p z ↔ ∀ z' ∈ S, D z + p (z' - z) ≤ D z' :=
  Iff.rfl

example {P : Problem I A E} {p : E →ₗ[ℝ] ℝ} {a : (i : I) → A i} (h : P.IsPriceResponse p a) :
    a ∈ P.feasibleProfiles :=
  h.mem_feasible

example {P : Problem I A E} {p : E →ₗ[ℝ] ℝ} {a : (i : I) → A i} (h : P.IsPriceResponse p a)
    (i : I) :
    IsMaxOn (fun x ↦ P.benefit i x - p (P.contribution i x)) (P.feasible i) (a i) :=
  h.isMaxOn i

example [Fintype I] {P : Problem I A E} {p : E →ₗ[ℝ] ℝ} {a : (i : I) → A i} {S : Set E}
    (h : P.IsPriceResponse p a) (hS : ∀ a' ∈ P.feasibleProfiles, P.aggregate a' ∈ S)
    (hs : SupportsOn S P.damage p (P.aggregate a)) :
    a ∈ P.welfareMaximizers :=
  Problem.mem_welfareMaximizers_of_isPriceResponse h hS hs

#print axioms Problem.mem_welfareMaximizers_of_isPriceResponse

end MathEconLibTest.Externalities.SupportingPrice
