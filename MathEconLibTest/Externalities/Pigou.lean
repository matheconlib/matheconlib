/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib

/-! Pins of the Pigou statements through the umbrella import. -/

public section

open Set MathEconLib.Externalities.Pigou

namespace MathEconLibTest.Externalities.Pigou

/-! ## Interface -/

example {I : Type*} {P : Problem I} {τ : ℝ} {e : I → ℝ} :
    P.IsTaxResponse τ e ↔
      ∀ i, 0 ≤ e i ∧ IsMaxOn (fun x ↦ P.benefit i x - τ * x) (Ici 0) (e i) :=
  Problem.isTaxResponse_iff

example {I : Type*} [Fintype I] {P : Problem I} {e : I → ℝ} :
    e ∈ P.welfareMaximizers ↔
      e ∈ feasibleProfiles I ∧ IsMaxOn P.welfare (feasibleProfiles I) e :=
  Problem.mem_welfareMaximizers_iff

example {I : Type*} {P : Problem I} {τ S : ℝ} :
    P.SupportsDamageAt τ S ↔ ∀ T, 0 ≤ T → P.damage S + τ * (T - S) ≤ P.damage T :=
  Problem.supportsDamageAt_iff

example {I : Type*} {P : Problem I} {τ : ℝ} {e : I → ℝ} (h : P.IsTaxResponse τ e) :
    e ∈ feasibleProfiles I :=
  h.mem_feasible

example {I : Type*} {P : Problem I} {τ : ℝ} {e : I → ℝ} (h : P.IsTaxResponse τ e) (i : I) :
    IsMaxOn (fun x ↦ P.benefit i x - τ * x) (Ici 0) (e i) :=
  h.isMaxOn i

/-! ## Main statements -/

example {I : Type*} [Fintype I] {P : Problem I} {τ : ℝ} {e : I → ℝ}
    (h : P.IsTaxResponse τ e) (hs : P.SupportsDamageAt τ (∑ i, e i)) :
    e ∈ P.welfareMaximizers :=
  Problem.mem_welfareMaximizers_of_isTaxResponse h hs

example {I : Type*} {P : Problem I} {τ S : ℝ} (hD : ConvexOn ℝ (Ici 0) P.damage)
    (hS : 0 ≤ S) (hd : HasDerivWithinAt P.damage τ (Ici 0) S) : P.SupportsDamageAt τ S :=
  Problem.supportsDamageAt_of_hasDerivWithinAt hD hS hd

example {I : Type*} [Fintype I] {P : Problem I} {e : I → ℝ}
    (hD : ConvexOn ℝ (Ici 0) P.damage)
    (hd : DifferentiableWithinAt ℝ P.damage (Ici 0) (∑ i, e i))
    (h : P.IsTaxResponse (derivWithin P.damage (Ici 0) (∑ i, e i)) e) :
    e ∈ P.welfareMaximizers :=
  Problem.mem_welfareMaximizers_of_pigou hD hd h

theorem isTaxResponse_of_mem_welfareMaximizers_pin {I : Type*} [Fintype I] {P : Problem I}
    {τ : ℝ} {e : I → ℝ} (hB : ∀ i, ConcaveOn ℝ (Ici 0) (P.benefit i))
    (hd : HasDerivWithinAt P.damage τ (Ici 0) (∑ i, e i)) (he : e ∈ P.welfareMaximizers) :
    P.IsTaxResponse τ e :=
  Problem.isTaxResponse_of_mem_welfareMaximizers hB hd he

theorem isTaxResponse_derivWithin_iff_pin {I : Type*} [Fintype I] {P : Problem I} {e : I → ℝ}
    (hB : ∀ i, ConcaveOn ℝ (Ici 0) (P.benefit i)) (hD : ConvexOn ℝ (Ici 0) P.damage)
    (hd : DifferentiableWithinAt ℝ P.damage (Ici 0) (∑ i, e i)) :
    P.IsTaxResponse (derivWithin P.damage (Ici 0) (∑ i, e i)) e ↔ e ∈ P.welfareMaximizers :=
  Problem.isTaxResponse_derivWithin_iff hB hD hd

#print axioms Problem.mem_welfareMaximizers_of_pigou
#print axioms Problem.isTaxResponse_of_mem_welfareMaximizers

end MathEconLibTest.Externalities.Pigou

end
