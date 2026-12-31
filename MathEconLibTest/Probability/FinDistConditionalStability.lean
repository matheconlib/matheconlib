/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalStability
import Mathlib.Tactic

/-! Sharp finite conditioning examples and the null-event boundary. -/

@[expose] public noncomputable section

set_option autoImplicit false

open BigOperators MathEconLib.Probability

namespace MathEconLibTest.Probability

/-- First two points form the rare event in these examples. -/
def rareEvent : Set (Fin 3) := {i | i ≠ 2}

instance : DecidablePred (· ∈ rareEvent) := fun i =>
  inferInstanceAs (Decidable (i ≠ 2))

/-- Weights on three points, with the last point carrying the remainder. -/
noncomputable def threeLaw (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u + v ≤ 1) : FinDist (Fin 3) :=
  ⟨fun i => if i = 0 then u else if i = 1 then v else 1 - u - v,
    by
      intro i
      fin_cases i
      · exact hu
      · exact hv
      · change 0 ≤ 1 - u - v
        linarith, by
      rw [Fin.sum_univ_three]
      change u + v + (1 - u - v) = 1
      ring⟩

theorem threeLaw_event (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v ≤ 1) :
    (threeLaw u v hu hv h).probEvent rareEvent = u + v := by
  rw [FinDist.probEvent_eq_sum_ite, Fin.sum_univ_three]
  change u + v + 0 = u + v
  ring

/-- Opposite rare outcomes attain the larger-denominator bound even when
the two event probabilities differ. Taking the same arbitrarily small
positive mass in both laws gives posterior TV one and prior TV that mass. -/
theorem rare_event_sharp (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hvu : v ≤ u) (hu1 : u ≤ 1) :
    let p := threeLaw u 0 hu.le (by norm_num) (by linarith)
    let q := threeLaw 0 v (by norm_num) hv.le (by linarith)
    ∃ (hp : 0 < p.probEvent rareEvent) (hq : 0 < q.probEvent rareEvent),
      p.probEvent rareEvent = u ∧ q.probEvent rareEvent = v ∧ p.tv q = u ∧
      (p.conditionalOn rareEvent hp).tv (q.conditionalOn rareEvent hq) = 1 := by
  let p := threeLaw u 0 hu.le (by norm_num) (by linarith)
  let q := threeLaw 0 v (by norm_num) hv.le (by linarith)
  change ∃ (hp : 0 < p.probEvent rareEvent) (hq : 0 < q.probEvent rareEvent),
      p.probEvent rareEvent = u ∧ q.probEvent rareEvent = v ∧ p.tv q = u ∧
      (p.conditionalOn rareEvent hp).tv (q.conditionalOn rareEvent hq) = 1
  have hpE : p.probEvent rareEvent = u := by
    simp only [p, threeLaw_event, add_zero]
  have hqE : q.probEvent rareEvent = v := by
    simp only [q, threeLaw_event, zero_add]
  have hp : 0 < p.probEvent rareEvent := by rw [hpE]; exact hu
  have hq : 0 < q.probEvent rareEvent := by rw [hqE]; exact hv
  refine ⟨hp, hq, hpE, hqE, ?_, ?_⟩
  · rw [FinDist.tv, Fin.sum_univ_three]
    change (|u - 0| + |0 - v| + |1 - u - 0 - (1 - 0 - v)|) / 2 = u
    rw [abs_of_nonneg (by linarith : 0 ≤ u - 0),
      abs_of_nonpos (by linarith : 0 - v ≤ 0),
      abs_of_nonpos (by linarith : 1 - u - 0 - (1 - 0 - v) ≤ 0)]
    ring
  · have hp0 : (p.conditionalOn rareEvent hp).pmf 0 = 1 := by
      change (p.conditionalOn rareEvent hp) 0 = 1
      rw [p.conditionalOn_apply, p.condProb_eq_of_pos rareEvent (by decide) hp, hpE]
      change u / u = 1
      exact div_self hu.ne'
    have hq1 : (q.conditionalOn rareEvent hq).pmf 1 = 1 := by
      change (q.conditionalOn rareEvent hq) 1 = 1
      rw [q.conditionalOn_apply, q.condProb_eq_of_pos rareEvent (by decide) hq, hqE]
      change v / v = 1
      exact div_self hv.ne'
    rw [FinDist.eq_pure_of_pmf_eq_one hp0, FinDist.eq_pure_of_pmf_eq_one hq1]
    norm_num [FinDist.tv, FinDist.pure_pmf, Fin.sum_univ_three]

/-- An unconditional modulus tending to zero cannot control arbitrary
positive-event conditioning uniformly, even on three outcomes. -/
theorem rare_event_no_uniform_linear (C : ℝ) (hC : 0 ≤ C) :
    ∃ (p q : FinDist (Fin 3)) (hp : 0 < p.probEvent rareEvent)
      (hq : 0 < q.probEvent rareEvent),
      C * p.tv q < (p.conditionalOn rareEvent hp).tv (q.conditionalOn rareEvent hq) := by
  let t := 1 / (C + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    exact (div_le_iff₀ (by positivity : 0 < C + 1)).mpr (by linarith)
  obtain ⟨hp, hq, _, _, htv, hcond⟩ := rare_event_sharp t t ht ht le_rfl ht1
  refine ⟨_, _, hp, hq, ?_⟩
  rw [htv, hcond]
  dsimp [t]
  rw [← mul_div_assoc, mul_one]
  exact (div_lt_iff₀ (by positivity : 0 < C + 1)).mpr (by linarith)

/-- Nontrivial equality strictly below the unit cap, at equal event mass
one half. Both priors keep positive mass on both conditional outcomes. -/
theorem partial_overlap_sharp :
    let p := threeLaw (1/4) (1/4) (by norm_num) (by norm_num) (by norm_num)
    let q := threeLaw (1/8) (3/8) (by norm_num) (by norm_num) (by norm_num)
    ∃ (hp : 0 < p.probEvent rareEvent) (hq : 0 < q.probEvent rareEvent),
      p.tv q = 1/8 ∧ (p.conditionalOn rareEvent hp).tv (q.conditionalOn rareEvent hq) = 1/4 := by
  let p := threeLaw (1/4) (1/4) (by norm_num) (by norm_num) (by norm_num)
  let q := threeLaw (1/8) (3/8) (by norm_num) (by norm_num) (by norm_num)
  change ∃ (hp : 0 < p.probEvent rareEvent) (hq : 0 < q.probEvent rareEvent),
      p.tv q = 1/8 ∧ (p.conditionalOn rareEvent hp).tv (q.conditionalOn rareEvent hq) = 1/4
  have hpE : p.probEvent rareEvent = 1/2 := by norm_num [p, threeLaw_event]
  have hqE : q.probEvent rareEvent = 1/2 := by norm_num [q, threeLaw_event]
  have hp : 0 < p.probEvent rareEvent := by rw [hpE]; norm_num
  have hq : 0 < q.probEvent rareEvent := by rw [hqE]; norm_num
  refine ⟨hp,hq,?_,?_⟩
  · rw [FinDist.tv, Fin.sum_univ_three]
    change (|(1:ℝ)/4-1/8| + |(1:ℝ)/4-3/8| +
      |1-1/4-1/4-(1-1/8-3/8)|) / 2 = 1/8
    norm_num
  · rw [FinDist.tv, Fin.sum_univ_three]
    simp only [FinDist.pmf_eq_coe, FinDist.conditionalOn_apply]
    rw [p.condProb_eq_of_pos rareEvent (by decide : (0 : Fin 3) ∈ rareEvent) hp,
      p.condProb_eq_of_pos rareEvent (by decide : (1 : Fin 3) ∈ rareEvent) hp,
      q.condProb_eq_of_pos rareEvent (by decide : (0 : Fin 3) ∈ rareEvent) hq,
      q.condProb_eq_of_pos rareEvent (by decide : (1 : Fin 3) ∈ rareEvent) hq,
      p.condProb_eq_zero_of_notMem rareEvent (by decide : (2 : Fin 3) ∉ rareEvent),
      q.condProb_eq_zero_of_notMem rareEvent (by decide : (2 : Fin 3) ∉ rareEvent),
      hpE,hqE]
    change (|((1:ℝ)/4)/(1/2)-(1/8)/(1/2)| + |((1:ℝ)/4)/(1/2)-(3/8)/(1/2)| + |(0:ℝ)-0|) / 2 = 1/4
    norm_num

/-- A null event under one law is genuinely unsupported. The existing
totalized conditional returns that prior rather than a posterior on A. -/
theorem null_event_boundary :
    let p := threeLaw 0 0 (by norm_num) (by norm_num) (by norm_num)
    p.probEvent rareEvent = 0 ∧ p.conditionalOnOrSelf rareEvent = p := by
  let p := threeLaw 0 0 (by norm_num) (by norm_num) (by norm_num)
  change p.probEvent rareEvent = 0 ∧ p.conditionalOnOrSelf rareEvent = p
  have hz : p.probEvent rareEvent = 0 := by simp [p,threeLaw_event]
  exact ⟨hz,p.conditionalOnOrSelf_eq_self_of_zero rareEvent hz⟩

end MathEconLibTest.Probability
