/-
Copyright (c) 2027 Victor Xiao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor Xiao
-/
module

import MathEconLib

/-!
# Pricing on the support of a finite law
-/

open MathEconLib.Probability

variable {Ω : Type*} [Fintype Ω] (d : FinDist Ω)

example (a : d.support) : d.supportLaw.pmf a = d.pmf a := d.supportLaw_pmf a

example (a : d.support) : 0 < d.supportLaw.pmf a := d.supportLaw_pos a

example [DecidableEq Ω] : d.supportLaw.map Subtype.val = d := d.map_supportLaw

example {V : Type*} [AddCommMonoid V] [Module ℝ V] (f : Ω → V) :
    d.supportLaw.expect (fun a ↦ f a) = d.expect f := d.expect_supportLaw f

/-- A discount factor prices the restricted claim at the same price. -/
example (m X : Ω → ℝ) :
    d.supportLaw.expect (fun a ↦ m a * X a) = d.expect (fun a ↦ m a * X a) :=
  d.expect_supportLaw (fun a ↦ m a * X a)

/-- A free claim paying only in the null state gives a pointwise gain on the original
space. Its restriction vanishes, even though both expectations agree. -/
example :
    let p := FinDist.pure false
    let X : Bool → ℝ := fun b ↦ if b then 1 else 0
    (∀ b, 0 ≤ X b) ∧ (∃ b, 0 < X b) ∧ p.expect X = 0 ∧
      p.supportLaw.expect (fun b ↦ X b) = 0 ∧ (∀ b : p.support, X b = 0) := by
  intro p X
  have hz : p.expect X = 0 := by
    rw [FinDist.expect_pure]
    rfl
  refine ⟨?_, ⟨true, zero_lt_one⟩, hz, (p.expect_supportLaw X).trans hz, ?_⟩
  · intro b
    cases b <;> simp [X]
  · rintro ⟨b, hb⟩
    have h := (Finset.mem_filter.mp hb).2
    cases b
    · rfl
    · rw [FinDist.pure_pmf_of_ne (by decide)] at h
      exact (lt_irrefl _ h).elim
