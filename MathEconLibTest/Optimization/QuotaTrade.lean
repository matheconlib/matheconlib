/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# QuotaTrade public API and application
-/

public section

open MathEconLib.Optimization.QuotaTrade

namespace MathEconLibTest.Optimization.QuotaTrade

variable {Ω : Type*} {ask bid : Ω → ℝ} {a b d : ℝ}

example (ha : IsLUB (Set.range ask) a) (hb : IsGLB (Set.range bid) b) (p s : ℝ) :
    (∀ w, ask w ≤ p + s ∧ p ≤ bid w) ↔ a - s ≤ p ∧ p ≤ b :=
  fixedPrice_iff ha hb p s

example (hd : IsLUB (Set.range (fun w ↦ ask w - bid w)) d) (s : ℝ) :
    (∃ p : Ω → ℝ, ∀ w, ask w ≤ p w + s ∧ p w ≤ bid w) ↔ d ≤ s :=
  contingentPrice_iff hd s

example (ha : IsLUB (Set.range ask) a) (hb : IsGLB (Set.range bid) b)
    (hd : IsLUB (Set.range (fun w ↦ ask w - bid w)) d) :
    max 0 d ≤ max 0 (a - b) :=
  contingentSupport_le_fixed ha hb hd

private def quoteLot (w : Bool) : ℝ := if w then 3 else 1

/- Both parties agree in each state. Fixing the price costs two. -/
example :
    IsLeast {s : ℝ | 0 ≤ s ∧ ∃ p : ℝ, ∀ w, quoteLot w ≤ p + s ∧ p ≤ quoteLot w} 2 ∧
    IsLeast {s : ℝ | 0 ≤ s ∧ ∃ p : Bool → ℝ,
      ∀ w, quoteLot w ≤ p w + s ∧ p w ≤ quoteLot w} 0 := by
  have ha : IsGreatest (Set.range quoteLot) 3 := by
    refine ⟨⟨true, rfl⟩, ?_⟩
    rintro _ ⟨w, rfl⟩
    cases w <;> norm_num [quoteLot]
  have hb : IsLeast (Set.range quoteLot) 1 := by
    refine ⟨⟨false, rfl⟩, ?_⟩
    rintro _ ⟨w, rfl⟩
    cases w <;> norm_num [quoteLot]
  have hd : IsGreatest (Set.range (fun w ↦ quoteLot w - quoteLot w)) 0 := by
    refine ⟨⟨true, sub_self _⟩, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact le_of_eq (sub_self _)
  have h := least_fixedSupport ha.isLUB hb.isGLB
  rw [show max (0 : ℝ) (3 - 1) = 2 by norm_num] at h
  exact ⟨h, by simpa only [max_self] using
    (least_contingentSupport (ask := quoteLot) (bid := quoteLot) hd.isLUB)⟩

end MathEconLibTest.Optimization.QuotaTrade
