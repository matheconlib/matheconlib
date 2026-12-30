/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

import MathEconLib.GameTheory.Approachability.Sampled
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Sampled approachability through the public import -/

noncomputable section

open MathEconLib.GameTheory.Approachability MathEconLib.Probability FinDist

namespace MathEconLibTest.GameTheory.SampledApproachability

open Classical in
example {A B E : Type*} [Fintype A] [Fintype B] [Nonempty B] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : A → B → E} {S : Set E}
    (hr : IsResponsive g S) (hc : IsClosed S) (hv : Convex ℝ S) {z : E} (hz : z ∈ S)
    {R : ℝ} (hR : ∀ a b, ‖g a b - z‖ ≤ R) :
    ∃ σ : LearnerStrategy A B, ∀ (b : AdaptiveOpponent A B) (T : ℕ), 0 < T →
      let d := History.law (samplingKernel σ b) T
      (d.expect (fun h ↦ Metric.infDist (sampledAverage g b T h) S) ≤ 3 * R / Real.sqrt T) ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          1 - δ ≤ d.probEvent {h |
            Metric.infDist (sampledAverage g b T h) S ≤ (2 + 1 / Real.sqrt δ) * R / Real.sqrt T} :=
  hr.exists_sampledAverage_bounds hc hv hz hR

/-- Matching pays the learner one, while a mismatch pays minus one. -/
public def pennies (a b : Bool) : ℝ := if a = b then 1 else -1

private def fair : LearnerStrategy Bool Bool := fun _ ↦ FinDist.uniform

-- After a fixed first move, match the previous draw.
private def adaptive : AdaptiveOpponent Bool Bool
  | 0, _ => false
  | _ + 1, h => h.2

example (a : Bool) : opponentHistory adaptive 1 (PUnit.unit, a) = [false] := rfl

example (a a' : Bool) : opponentHistory adaptive 2 ((PUnit.unit, a), a') = [false, a] := rfl

example :
    (History.law (samplingKernel fair adaptive) 0).expect
      (fun h ↦ sampledAverage pennies adaptive 0 h) = 0 := by
  change (FinDist.pure PUnit.unit).expect _ = _
  rw [FinDist.expect_pure]
  simp [sampledAverage, History.cumulative]

example : sampledAverage pennies adaptive 0 PUnit.unit = 0 := by
  simp [sampledAverage, History.cumulative]

example (a : Bool) :
    sampledAverage pennies adaptive 1 (PUnit.unit, a) = pennies a false := by
  simp [sampledAverage, History.cumulative, adaptive]

example (a a' : Bool) :
    sampledAverage pennies adaptive 2 ((PUnit.unit, a), a') =
      ((2 : ℝ)⁻¹ • (pennies a false + pennies a' a)) := by
  norm_num [sampledAverage, History.cumulative, adaptive]

private theorem fair_payoff (b : Bool) :
    (FinDist.uniform : FinDist Bool).expect (pennies · b) = 0 := by
  cases b <;> norm_num [FinDist.expect_eq_sum, Fintype.sum_bool, pennies, smul_eq_mul]

example (a : Bool) :
    (samplingKernel fair adaptive 1 (PUnit.unit, a)).expect
      (samplingError pennies fair adaptive 1 (PUnit.unit, a)) = 0 :=
  expect_samplingError _ _ _ _ _

example (a : Bool) :
    (History.law (samplingKernel fair adaptive) 1) (PUnit.unit, a) = 1 / 2 := by
  change (FinDist.pure (α := PUnit) PUnit.unit) PUnit.unit * (FinDist.uniform : FinDist Bool) a = _
  norm_num

private theorem responsive_pennies : IsResponsive pennies ({0} : Set ℝ) := by
  intro q
  refine ⟨FinDist.uniform, ?_⟩
  simp only [Set.mem_singleton_iff, FinDist.expect_eq_sum, Fintype.sum_bool, pennies]
  norm_num [smul_eq_mul]
  ring

example : ∃ σ : LearnerStrategy Bool Bool,
    (History.law (samplingKernel σ adaptive) 1).expect
      (fun h ↦ ‖sampledAverage pennies adaptive 1 h‖) ≤ 3 := by
  obtain ⟨σ, hσ⟩ := responsive_pennies.exists_sampledAverage_bounds isClosed_singleton
    (convex_singleton _) (Set.mem_singleton 0) (R := 1) (by
      intro a b
      cases a <;> cases b <;> norm_num [pennies])
  refine ⟨σ, ?_⟩
  simpa [Metric.infDist_singleton, dist_zero_right] using (hσ adaptive 1 (by decide)).1

open Classical in
-- Radius zero also gives the tail conclusion with threshold zero.
example : ∃ σ : LearnerStrategy Bool Bool, ∀ T : ℕ, 0 < T →
    (1 : ℝ) / 2 ≤ (History.law (samplingKernel σ adaptive) T).probEvent
      {h | Metric.infDist (sampledAverage (fun _ _ ↦ (0 : ℝ)) adaptive T h) {0} ≤ 0} := by
  have h : IsResponsive (fun (_ _ : Bool) ↦ (0 : ℝ)) {0} := by
    intro q
    exact ⟨FinDist.uniform, by simp [FinDist.expect_const]⟩
  obtain ⟨σ, hσ⟩ := h.exists_sampledAverage_bounds isClosed_singleton
    (convex_singleton _) (Set.mem_singleton 0) (R := 0) (by simp)
  exact ⟨σ, fun T hT ↦ by
    have hb := (hσ adaptive T hT).2 (1 / 2) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 = 1 - 1 / 2 by norm_num]
    simpa only [mul_zero, zero_div] using hb⟩

-- Each post-draw rule that matches the current draw has realized payoff +1.
-- The counterfactual mean is zero for every fixed opponent action.
example (a : Bool) : pennies a a = 1 ∧
    (FinDist.uniform : FinDist Bool).expect (pennies · a) = 0 :=
  ⟨by simp [pennies], fair_payoff a⟩

example (a : ℕ → Bool) {T : ℕ} (hT : 0 < T) :
    average (fun t ↦ pennies (a t) (a t)) T = 1 := by
  simp [average, pennies, smul_eq_mul, Nat.ne_of_gt hT]

-- Such a response cannot be expressed as a function of the empty prefix.
example : ¬ ∃ b : AdaptiveOpponent Bool Bool, ∀ a, pennies a (b 0 PUnit.unit) = 1 := by
  rintro ⟨b, hb⟩
  have ht := hb true
  have hf := hb false
  cases e : b 0 PUnit.unit
  · norm_num [pennies, e] at ht
  · norm_num [pennies, e] at hf

end MathEconLibTest.GameTheory.SampledApproachability
