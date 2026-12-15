/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthClearing
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A physical floor separates unbounded services from bounded services

Population and the residual renewable flow are fixed. Knowledge grows through
the innovation sector's privately chosen activity. With no irreducible resource
use per service, activity is constant and knowledge grows geometrically. With a
positive irreducible use, resource clearing bounds services at every date.
The result concerns quality-adjusted services, not a utility representation.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth

theorem knowledge_initial (μ a S g A₀ : ℝ) : knowledge μ a S g A₀ 0 = A₀ := rfl

theorem knowledge_succ (μ a S g A₀ : ℝ) (t : ℕ) :
    knowledge μ a S g A₀ (t + 1) = nextKnowledge μ a S g (knowledge μ a S g A₀ t) :=
  Function.iterate_succ_apply' _ _ _

theorem knowledge_pos {μ a S g A₀ : ℝ}
    (hA : 0 < A₀) (hμ : 0 ≤ μ) (hS : 0 < S) (ha : 0 < a) (hg : 0 < g)
    (t : ℕ) : 0 < knowledge μ a S g A₀ t := by
  induction t with
  | zero => exact hA
  | succ t ih =>
    rw [knowledge_succ]
    unfold nextKnowledge
    have hz := activity_pos (a := a) ih hμ hS
    exact mul_pos ih (by positivity)

theorem activity_zero_floor (A a S : ℝ) :
    activity A 0 a S = Real.sqrt (2 * S / weight a) := by
  simp [activity]

theorem knowledge_geometric (a S g A₀ : ℝ) (t : ℕ) :
    knowledge 0 a S g A₀ t =
      A₀ * (1 + g * (a * Real.sqrt (2 * S / weight a))) ^ t := by
  induction t with
  | zero => simp [knowledge_initial]
  | succ t ih =>
    rw [knowledge_succ, nextKnowledge, ih, activity_zero_floor, pow_succ]
    ring

theorem services_physical_bound {A μ a S : ℝ}
    (hA : 0 < A) (hμ : 0 ≤ μ) (hS : 0 < S) :
    μ * services A μ a S ≤ S := by
  have hw := weight_pos a
  have hclear := activity_clears (a := a) hA hμ hS
  have hsplit :
      S = weight a * (activity A μ a S) ^ 2 / 2 + μ * services A μ a S := by
    calc
      S = useAt A μ a (activity A μ a S) := hclear.symm
      _ = weight a * (activity A μ a S) ^ 2 / 2 + μ * services A μ a S := by
        unfold useAt services
        ring
  have hcost : 0 ≤ weight a * (activity A μ a S) ^ 2 / 2 := by positivity
  linarith

/-- At fixed positive population, services eventually exceed every real target
exactly when the irreducible resource requirement per service is zero. -/
theorem services_per_person_unbounded_iff {μ a S g A₀ N : ℝ}
    (hA : 0 < A₀) (hμ : 0 ≤ μ) (hS : 0 < S) (ha : 0 < a)
    (hg : 0 < g) (hN : 0 < N) :
    (∀ y : ℝ, ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      y < services (knowledge μ a S g A₀ t) μ a S / N) ↔ μ = 0 := by
  constructor
  · intro hunbounded
    by_contra hne
    have hμpos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hne)
    obtain ⟨t₀, ht₀⟩ := hunbounded (S / (μ * N))
    have hh := ht₀ t₀ le_rfl
    have hb := services_physical_bound
      (knowledge_pos hA hμ hS ha hg t₀) hμ hS (a := a)
    have hcap : services (knowledge μ a S g A₀ t₀) μ a S / N ≤ S / (μ * N) := by
      apply (div_le_iff₀ hN).mpr
      have hbound : services (knowledge μ a S g A₀ t₀) μ a S ≤ S / μ := by
        apply (le_div_iff₀ hμpos).mpr
        simpa [mul_comm] using hb
      calc
        _ ≤ S / μ := hbound
        _ = S / (μ * N) * N := by field_simp
    exact (not_lt_of_ge hcap) hh
  · intro hzero
    subst μ
    let z := Real.sqrt (2 * S / weight a)
    let q := 1 + g * (a * z)
    let c := A₀ * weight a * z / N
    have hz : 0 < z := by
      have hp := activity_pos (a := a) hA (show (0 : ℝ) ≤ 0 by norm_num) hS
      simpa [activity_zero_floor, z] using hp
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
    have hform : services (knowledge 0 a S g A₀ t) 0 a S / N = c * q ^ t := by
      rw [services, activity_zero_floor, knowledge_geometric]
      dsimp [c, q, z]
      ring
    rw [hform]
    simpa [mul_comm] using (div_lt_iff₀ hc).mp hp

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth
end
