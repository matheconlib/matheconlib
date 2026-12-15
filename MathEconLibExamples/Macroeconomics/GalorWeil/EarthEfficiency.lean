/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthClearing
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Positive but declining material requirements permit unbounded services

The material requirement per service is m/A, with m positive. Thus it is
positive at every finite date, while its product with knowledge is constant.
Activity stays constant and knowledge grows geometrically. This is a sufficient
efficiency path, conditional on the stipulated inverse-knowledge requirement.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth

def efficientKnowledge (m a S g A₀ : ℝ) (t : ℕ) : ℝ :=
  A₀ * (1 + g * (a * activity 1 m a S)) ^ t

theorem efficientKnowledge_initial (m a S g A₀ : ℝ) :
    efficientKnowledge m a S g A₀ 0 = A₀ := by simp [efficientKnowledge]

theorem activity_inverse_floor {A : ℝ} (hA : A ≠ 0) (m a S : ℝ) :
    activity A (m / A) a S = activity 1 m a S := by
  simp [activity, div_mul_cancel₀ m hA]

theorem efficientKnowledge_pos {m a S g A₀ : ℝ}
    (hA : 0 < A₀) (hm : 0 < m) (hS : 0 < S) (ha : 0 < a) (hg : 0 < g)
    (t : ℕ) : 0 < efficientKnowledge m a S g A₀ t := by
  have hz := activity_pos (a := a) (by norm_num : (0 : ℝ) < 1) hm.le hS
  unfold efficientKnowledge
  positivity

theorem efficient_floor_pos {m a S g A₀ : ℝ}
    (hA : 0 < A₀) (hm : 0 < m) (hS : 0 < S) (ha : 0 < a) (hg : 0 < g)
    (t : ℕ) : 0 < m / efficientKnowledge m a S g A₀ t :=
  div_pos hm (efficientKnowledge_pos hA hm hS ha hg t)

theorem efficient_floor_invariant {m a S g A₀ : ℝ}
    (hA : 0 < A₀) (hm : 0 < m) (hS : 0 < S) (ha : 0 < a) (hg : 0 < g)
    (t : ℕ) :
    (m / efficientKnowledge m a S g A₀ t) * efficientKnowledge m a S g A₀ t = m :=
  div_mul_cancel₀ m (ne_of_gt (efficientKnowledge_pos hA hm hS ha hg t))

theorem efficient_activity_constant {m a S g A₀ : ℝ}
    (hA : 0 < A₀) (hm : 0 < m) (hS : 0 < S) (ha : 0 < a) (hg : 0 < g)
    (t : ℕ) :
    activity (efficientKnowledge m a S g A₀ t)
      (m / efficientKnowledge m a S g A₀ t) a S = activity 1 m a S :=
  activity_inverse_floor (ne_of_gt (efficientKnowledge_pos hA hm hS ha hg t)) m a S

theorem efficientKnowledge_succ {m a S g A₀ : ℝ}
    (hA : 0 < A₀) (hm : 0 < m) (hS : 0 < S) (ha : 0 < a) (hg : 0 < g)
    (t : ℕ) :
    efficientKnowledge m a S g A₀ (t + 1) =
      nextKnowledge (m / efficientKnowledge m a S g A₀ t) a S g
        (efficientKnowledge m a S g A₀ t) := by
  rw [nextKnowledge, efficient_activity_constant hA hm hS ha hg t]
  simp only [efficientKnowledge, pow_succ]
  ring

/-- Fixed population can attain every finite service target under this path. -/
theorem efficient_services_per_person_unbounded {m a S g A₀ N : ℝ}
    (hA : 0 < A₀) (hm : 0 < m) (hS : 0 < S) (ha : 0 < a)
    (hg : 0 < g) (hN : 0 < N) :
    ∀ y : ℝ, ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      y < services (efficientKnowledge m a S g A₀ t)
        (m / efficientKnowledge m a S g A₀ t) a S / N := by
  let z := activity 1 m a S
  let q := 1 + g * (a * z)
  let c := A₀ * weight a * z / N
  have hz : 0 < z := activity_pos (by norm_num) hm.le hS
  have hw := weight_pos a
  have hc : 0 < c := by dsimp [c]; positivity
  have hq : 1 < q := by
    have hp := mul_pos hg (mul_pos ha hz)
    dsimp [q]
    linarith
  intro y
  obtain ⟨t₀, ht₀⟩ := pow_unbounded_of_one_lt (y / c) hq
  refine ⟨t₀, ?_⟩
  intro t ht
  have hp : y / c < q ^ t :=
    lt_of_lt_of_le ht₀ (pow_le_pow_right₀ hq.le ht)
  have hform : services (efficientKnowledge m a S g A₀ t)
      (m / efficientKnowledge m a S g A₀ t) a S / N = c * q ^ t := by
    rw [services, efficient_activity_constant hA hm hS ha hg t]
    dsimp [efficientKnowledge, c, q, z]
    ring
  rw [hform]
  simpa [mul_comm] using (div_lt_iff₀ hc).mp hp

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth
end
