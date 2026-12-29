/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.GameTheory.Approachability.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Public approachability interface and matching pennies -/

open MathEconLib.GameTheory.Approachability MathEconLib.Probability

variable {A B E : Type*} [Fintype A] [Fintype B] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {g : A → B → E} {S : Set E}

example : IsResponsive g S ↔
    ∀ q : FinDist B, ∃ p : FinDist A, p.expect (fun a ↦ q.expect (g a)) ∈ S := Iff.rfl

example (σ : LearnerStrategy A B) (b : ℕ → B) (t : ℕ) :
    σ.play b t = σ (List.ofFn fun i : Fin t ↦ b i) := rfl

-- No Nonempty A instance is supplied.
example [CompleteSpace E] [Nonempty B] (h : IsResponsive g S)
    (hc : IsClosed S) (hv : Convex ℝ S) {z : E} (hz : z ∈ S)
    {R : ℝ} (hr : ∀ a b, ‖g a b - z‖ ≤ R) :
    ∃ σ : LearnerStrategy A B, ∀ (b : ℕ → B) (T : ℕ), 0 < T →
      Metric.infDist (average (fun t ↦ (σ.play b t).expect (g · (b t))) T) S ≤
        2 * R / Real.sqrt T :=
  h.exists_infDist_average_le hc hv hz hr

example {x π : ℕ → E} {K : ℝ}
    (hm : ∀ t, π t ∈ S) (hb : ∀ t, ‖x t - π t‖ ≤ K)
    (hp : ∀ t, 0 < t → ‖average x t - π t‖ = Metric.infDist (average x t) S)
    (hi : ∀ t, 0 < t → inner ℝ (average x t - π t) (x t - π t) ≤ 0)
    {T : ℕ} (ht : 0 < T) :
    Metric.infDist (average x T) S ≤ K / Real.sqrt T :=
  infDist_average_le_div_sqrt hm hb hp hi ht

example (f : Empty → Unit → ℝ) (C : Set ℝ) : ¬ IsResponsive f C := by
  intro h
  obtain ⟨p, _⟩ := h FinDist.uniform
  simpa using p.sum_one

namespace MathEconLibTest.Approachability

public section

def pennies (a b : Bool) : ℝ := if a = b then 1 else -1

private lemma fair (q : FinDist Bool) :
    FinDist.uniform.expect (fun a ↦ q.expect (pennies a)) = 0 := by
  simp [FinDist.expect_eq_sum, pennies]
  ring

example : ∃ σ : LearnerStrategy Bool Bool, ∀ (b : ℕ → Bool) (T : ℕ), 0 < T →
    ‖average (fun t ↦ (σ.play b t).expect (pennies · (b t))) T‖ ≤ 2 / Real.sqrt T := by
  have h : IsResponsive pennies {0} := fun q ↦ ⟨FinDist.uniform, fair q⟩
  simpa only [Metric.infDist_singleton, dist_zero_right, mul_one] using
    h.exists_infDist_average_le isClosed_singleton (convex_singleton _)
      (Set.mem_singleton 0) (R := 1) (by intro a b; unfold pennies; split <;> norm_num)

example : ¬ IsResponsive pennies {1} := by
  intro h
  obtain ⟨p, hp⟩ := h FinDist.uniform
  have he (a : Bool) : FinDist.uniform.expect (pennies a) = 0 := by
    cases a <;> norm_num [FinDist.expect_eq_sum, Fintype.sum_bool, pennies]
  simp only [he, FinDist.expect_const, Set.mem_singleton_iff] at hp
  exact zero_ne_one hp

end

end MathEconLibTest.Approachability
