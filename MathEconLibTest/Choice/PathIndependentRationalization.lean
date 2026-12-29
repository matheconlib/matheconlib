/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

import MathEconLib

/-! # Attained bundle optima through the public import -/

set_option linter.privateModule false

open MathEconLib.Choice MathEconLib.Choice.ChoiceFunction

example {α : Type*} {C : ChoiceFunction α} (h : C.PathIndependent) :
    ∃ L : LinearOrder (Set α), ofSetLinearOrder L = C ∧
      ∀ Y, HasBundleOptimum L (Function.Embedding.refl (Set α)) Y :=
  h.exists_ofSetLinearOrder_attained

-- Accept everything on ℕ: both the menu and the chosen bundle are infinite.
example : ∃ L : LinearOrder (Set ℕ),
    ofSetLinearOrder L Set.univ = Set.univ ∧
      HasBundleOptimum L (Function.Embedding.refl (Set ℕ)) Set.univ := by
  let C : ChoiceFunction ℕ := ⟨fun Y ↦ Y, fun _ ↦ subset_rfl⟩
  have hC : C.PathIndependent := fun _ _ ↦ rfl
  obtain ⟨L, hL, hopt⟩ := hC.exists_ofSetLinearOrder_attained
  exact ⟨L, by rw [hL]; rfl, hopt Set.univ⟩
