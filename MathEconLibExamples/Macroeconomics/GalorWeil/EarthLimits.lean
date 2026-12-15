/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EcologicalEscape
public import MathEconLibExamples.Macroeconomics.GalorWeil.Regeneration
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite stocks and a positive material floor

An unbounded population cannot keep a normalized renewable stock positive when
each person requires a fixed positive amount of material. Population is an
arbitrary supplied path: this result imposes no demographic closure.

For `Experiment.cleanPath`, population is a counterfactual demand schedule under
a newly imposed material floor. Its original ecological theorem remains valid
for its original pressure rule; the stock constructed here is a different path.
The nonrenewable result concerns a uniformly positive leakage floor, not merely
strictly positive leakage at each date (which can be summable).
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth

/-- Stock plus one period's renewal cannot exceed carrying capacity. The upper
bound alone only requires `r ≤ 1`. -/
theorem supply_le_one {r R : ℝ} (hr1 : r ≤ 1) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    R + renewal r R ≤ 1 := by
  have hrR : r * R ≤ 1 := (mul_le_mul_of_nonneg_right hr1 hR0).trans (by simpa using hR1)
  have hprod := mul_nonneg (sub_nonneg.mpr hR1) (sub_nonneg.mpr hrR)
  dsimp [renewal]
  nlinarith

theorem stockPath_le_one {r R₀ : ℝ} {D : ℕ → ℝ}
    (hr1 : r ≤ 1) (hR₀ : 0 ≤ R₀) (hR₀1 : R₀ ≤ 1) (hD : ∀ t, 0 ≤ D t)
    (t : ℕ) : stockPath r R₀ D t ≤ 1 := by
  induction t with
  | zero => exact hR₀1
  | succ t ih =>
    have hs := supply_le_one hr1 (stockPath_nonneg hR₀ t) ih
    change max 0 (stockPath r R₀ D t + renewal r (stockPath r R₀ D t) - D t) ≤ 1
    exact max_le (by norm_num) (by linarith [hD t])

/-- One date above the per-person carrying-capacity threshold suffices. Failure
is at the successor date because pressure is applied at the parent date. -/
theorem stock_zero_after_population_threshold {r R₀ b : ℝ} {D L : ℕ → ℝ}
    (hr1 : r ≤ 1) (hR₀ : 0 ≤ R₀) (hR₀1 : R₀ ≤ 1) (hD : ∀ t, 0 ≤ D t)
    (hb : 0 < b) (hfloor : ∀ t, b * L t ≤ D t)
    (t : ℕ) (hL : 1 / b < L t) : stockPath r R₀ D (t + 1) = 0 := by
  have hs := supply_le_one hr1 (stockPath_nonneg hR₀ t)
    (stockPath_le_one hr1 hR₀ hR₀1 hD t)
  have hload : 1 < b * L t := by
    have := (div_lt_iff₀ hb).mp hL
    simpa only [mul_comm] using this
  change max 0 (stockPath r R₀ D t + renewal r (stockPath r R₀ D t) - D t) = 0
  exact max_eq_left (by linarith [hfloor t])

/-- The quantifiers express convergence of population to positive infinity.
Even the weaker condition of exceeding this one threshold would suffice. -/
theorem finite_failure_of_unbounded_population {r R₀ b : ℝ} {D L : ℕ → ℝ}
    (_hr : 0 ≤ r) (hr1 : r ≤ 1) (hR₀ : 0 < R₀) (hR₀1 : R₀ ≤ 1)
    (hD : ∀ t, 0 ≤ D t) (hb : 0 < b) (hfloor : ∀ t, b * L t ≤ D t)
    (hL : ∀ M : ℝ, ∃ T : ℕ, ∀ t, T ≤ t → M < L t) :
    ∃ t : ℕ, stockPath r R₀ D t = 0 := by
  obtain ⟨T, hT⟩ := hL (1 / b)
  exact ⟨T + 1, stock_zero_after_population_threshold hr1 hR₀.le hR₀1 hD hb hfloor T
    (hT T le_rfl)⟩

/-- A linear lower bound is enough; no exponential-limit theorem is needed. -/
theorem clean_population_lower (t : ℕ) :
    (Experiment.cleanPath 0).s.L + (t : ℝ) * ((Experiment.cleanPath 0).s.L / 8) ≤
      (Experiment.cleanPath t).s.L := by
  have hL0 : 0 < (Experiment.cleanPath 0).s.L := (Experiment.clean_all 0).2.1.2.2.2.1
  induction t with
  | zero => simp
  | succ t ih =>
    have hg := Experiment.clean_growing t
    have hn : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
    rw [Nat.cast_succ]
    nlinarith

theorem clean_population_tends_to_infinity :
    ∀ M : ℝ, ∃ T : ℕ, ∀ t, T ≤ t → M < (Experiment.cleanPath t).s.L := by
  intro M
  have hL0 : 0 < (Experiment.cleanPath 0).s.L := (Experiment.clean_all 0).2.1.2.2.2.1
  have hstep : 0 < (Experiment.cleanPath 0).s.L / 8 := div_pos hL0 (by norm_num)
  obtain ⟨T, hT⟩ := exists_nat_gt (M / ((Experiment.cleanPath 0).s.L / 8))
  refine ⟨T, fun t ht => ?_⟩
  have hmul := (div_lt_iff₀ hstep).mp hT
  have hcast : (T : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have hmono := mul_le_mul_of_nonneg_right hcast hstep.le
  linarith [clean_population_lower t]

/-- Imposing a positive per-person floor on the original clean population
schedule exhausts a newly defined stock path. This is not the original stock. -/
theorem clean_demand_finite_failure {r R₀ b : ℝ} {D : ℕ → ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hR₀ : 0 < R₀) (hR₀1 : R₀ ≤ 1)
    (hD : ∀ t, 0 ≤ D t) (hb : 0 < b)
    (hfloor : ∀ t, b * (Experiment.cleanPath t).s.L ≤ D t) :
    ∃ t : ℕ, stockPath r R₀ D t = 0 :=
  finite_failure_of_unbounded_population hr hr1 hR₀ hR₀1 hD hb hfloor
    clean_population_tends_to_infinity

/-- Persistent leakage bounded below by one positive constant eventually
exceeds any finite nonrenewable budget. Time zero can be any chosen start date. -/
theorem finite_budget_exceeded {S ε : ℝ} {leakage : ℕ → ℝ}
    (hε : 0 < ε) (hleak : ∀ t, ε ≤ leakage t) :
    ∃ N : ℕ, S < ∑ t ∈ Finset.range N, leakage t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (S / ε)
  refine ⟨N, lt_of_lt_of_le ((div_lt_iff₀ hε).mp hN) ?_⟩
  calc
    (N : ℝ) * ε = ∑ _t ∈ Finset.range N, ε := by simp
    _ ≤ ∑ t ∈ Finset.range N, leakage t := Finset.sum_le_sum (fun t _ => hleak t)

theorem no_bounded_cumulative_positive_leakage {S ε : ℝ} {leakage : ℕ → ℝ}
    (hε : 0 < ε) (hleak : ∀ t, ε ≤ leakage t)
    (hbudget : ∀ N : ℕ, (∑ t ∈ Finset.range N, leakage t) ≤ S) : False := by
  obtain ⟨N, hN⟩ := finite_budget_exceeded (S := S) hε hleak
  exact (not_lt_of_ge (hbudget N)) hN

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth
end
