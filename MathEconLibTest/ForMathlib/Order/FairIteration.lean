/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module
public import MathEconLib

/-! Adoption deadline and missing-fairness regression tests. -/

@[expose] public section

namespace MathEconLibTest

/-- A two-firm adoption network: the first firm is seeded, the second
adopts once the first is active. Adoption is irreversible. -/
def pairAdoption : Set Bool →o Set Bool where
  toFun A := A ∪ {true} ∪ {b | b = false ∧ true ∈ A}
  monotone' := by
    intro A B h b hb
    rcases hb with (ha | hseed) | ⟨he,hfirst⟩
    · exact Or.inl (Or.inl (h ha))
    · exact Or.inl (Or.inr hseed)
    · exact Or.inr ⟨he,h hfirst⟩

theorem pairAdoption_lfp : pairAdoption.lfp = Set.univ := by
  have ht : true ∈ pairAdoption.lfp := by
    rw [←pairAdoption.map_lfp]
    exact Or.inl (Or.inr rfl)
  have hf : false ∈ pairAdoption.lfp := by
    rw [←pairAdoption.map_lfp]
    exact Or.inr ⟨rfl,ht⟩
  ext b
  cases b <;> simp [ht,hf]

/-- If every enabled adoption is completed within d steps, both firms
are active by the end of two such delays. -/
theorem pairAdoption_by_two_delays (x : ℕ → Set Bool) (d : ℕ)
    (hstart : x 0 = ∅) (hmono : Monotone x)
    (hstep : ∀ n, x (n + 1) ⊆ pairAdoption (x n))
    (hdelay : ∀ n, pairAdoption (x n) ⊆ x (n + d)) :
    x (2*d) = Set.univ := by
  have h := pairAdoption.eq_lfp_of_bounded_delay_set
    (fun _ _ ha => Or.inl (Or.inl ha)) x d hstart hmono hstep hdelay
    (n := 2*d) (by simp)
  rw [pairAdoption_lfp] at h
  exact h

/-- Dropping progress allows a sound, growing, forever-idle trace. -/
example : ∀ _n : ℕ, (∅ : Set Bool) ⊆ pairAdoption ∅ := fun _ => Set.empty_subset _

example : ¬ (∀ n : ℕ, ∃ m ≥ n, pairAdoption ∅ ⊆ (∅ : Set Bool)) := by
  intro h
  obtain ⟨_,_,hinc⟩ := h 0
  exact hinc (show true ∈ pairAdoption ∅ from Or.inl (Or.inr rfl))

#print axioms OrderHom.trace_le_lfp_of_step_le
#print axioms OrderHom.eventually_eq_lfp_of_fair_trace
#print axioms OrderHom.iterate_bot_le_trace_of_delay
#print axioms OrderHom.eq_lfp_of_bounded_delay_set
#print axioms pairAdoption_lfp
#print axioms pairAdoption_by_two_delays

end MathEconLibTest
