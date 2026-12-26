/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! # Exact eventual sign of a finite exponential sum -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Topology

namespace MathEconLib.Examples.Econometrics.QuantalPricing.Merger

private theorem tier_scaled_tendsto (s : Finset ℝ) (c : ℝ → ℝ) (r : ℝ)
    (hr : r ∈ s) (hzero : ∀ q ∈ s, r < q → c q = 0) :
    Tendsto (fun t : ℝ => ∑ q ∈ s, c q * Real.exp (t * (q - r)))
      atTop (𝓝 (c r)) := by
  classical
  have hterm : ∀ q ∈ s, Tendsto (fun t : ℝ => c q * Real.exp (t * (q - r)))
      atTop (𝓝 (if q = r then c r else 0)) := by
    intro q hq
    rcases lt_trichotomy q r with hlt | heq | hgt
    · simpa [ne_of_lt hlt] using
        (Real.tendsto_exp_atBot.comp
          ((tendsto_mul_const_atBot_of_neg (sub_neg.mpr hlt)).2 tendsto_id)).const_mul (c q)
    · subst q
      simp
    · simp only [hzero q hq hgt, zero_mul, ne_of_gt hgt, ite_false]
      exact tendsto_const_nhds
  simpa [hr] using tendsto_finsetSum s hterm

private theorem tier_scale_identity (s : Finset ℝ) (c : ℝ → ℝ) (r t : ℝ) :
    (∑ q ∈ s, c q * Real.exp (t * (q - r))) =
      (∑ q ∈ s, c q * Real.exp (t * q)) * Real.exp (-(t * r)) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- For distinct real levels, eventual positivity is exactly positivity at the highest
level whose coefficient is nonzero. Zero coefficients at all levels are allowed. -/
theorem eventually_tierSum_pos_iff (s : Finset ℝ) (c : ℝ → ℝ) :
    (∀ᶠ t : ℝ in atTop, 0 < ∑ q ∈ s, c q * Real.exp (t * q)) ↔
      ∃ r ∈ s, 0 < c r ∧ ∀ q ∈ s, r < q → c q = 0 := by
  classical
  constructor
  · intro hpos
    have hs : (s.filter (fun q => c q ≠ 0)).Nonempty := by
      by_contra hn
      have hz : ∀ q ∈ s, c q = 0 := by
        intro q hq
        by_contra hne
        exact hn ⟨q, Finset.mem_filter.mpr ⟨hq, hne⟩⟩
      have hfalse : ∀ᶠ t : ℝ in atTop, False := hpos.mono fun t ht => by
        have heq : (∑ q ∈ s, c q * Real.exp (t * q)) = 0 :=
          Finset.sum_eq_zero (fun q hq => by rw [hz q hq, zero_mul])
        exact (lt_irrefl 0) (heq ▸ ht)
      exact hfalse.exists.elim (fun _ h => h)
    let r := (s.filter (fun q => c q ≠ 0)).max' hs
    have hr := Finset.mem_filter.mp (Finset.max'_mem _ hs)
    have hzero : ∀ q ∈ s, r < q → c q = 0 := by
      intro q hq hgt
      by_contra hne
      have hle : q ≤ r := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hq, hne⟩)
      exact (not_lt_of_ge hle) hgt
    refine ⟨r, hr.1, ?_, hzero⟩
    have hnonneg : 0 ≤ c r := ge_of_tendsto (tier_scaled_tendsto s c r hr.1 hzero)
      (hpos.mono fun t ht => by
        rw [tier_scale_identity]
        exact (mul_pos ht (Real.exp_pos _)).le)
    exact lt_of_le_of_ne hnonneg (Ne.symm hr.2)
  · rintro ⟨r, hr, hc, hz⟩
    apply ((tier_scaled_tendsto s c r hr hz).eventually_const_lt hc).mono
    intro t ht
    rw [tier_scale_identity] at ht
    exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp ht

/-- The signed coefficient collected over every action with the same profit. -/
def profitTierCoefficient {A : Type*} [Fintype A] (π d : A → ℝ) (r : ℝ) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => π a = r), d a

private theorem coefficient_zero_outside {A : Type*} [Fintype A]
    (π d : A → ℝ) {r : ℝ} (hr : r ∉ Finset.univ.image π) :
    profitTierCoefficient π d r = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro a ha
  exact False.elim (hr (Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
    (Finset.mem_filter.mp ha).2⟩))

/-- Regrouping keeps cancellations between actions with identical profits. -/
theorem exponentialSum_eq_tierSum {A : Type*} [Fintype A]
    (π d : A → ℝ) (t : ℝ) :
    (∑ a, d a * Real.exp (t * π a)) =
      ∑ r ∈ Finset.univ.image π, profitTierCoefficient π d r * Real.exp (t * r) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.image π) (g := π) (fun a ha => Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    (fun a => d a * Real.exp (t * π a))]
  apply Finset.sum_congr rfl
  intro r hr
  rw [profitTierCoefficient, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

/-- Exact eventual strict positivity, with no separation or distinct-profit assumption.
The relevant level is the highest level with a nonzero *total* signed coefficient. -/
theorem eventually_exponentialSum_pos_iff {A : Type*} [Fintype A]
    (π d : A → ℝ) :
    (∀ᶠ t : ℝ in atTop, 0 < ∑ a, d a * Real.exp (t * π a)) ↔
      ∃ r : ℝ, 0 < profitTierCoefficient π d r ∧
        ∀ q : ℝ, r < q → profitTierCoefficient π d q = 0 := by
  classical
  simp_rw [exponentialSum_eq_tierSum]
  rw [eventually_tierSum_pos_iff]
  constructor
  · rintro ⟨r, hr, hc, hz⟩
    refine ⟨r, hc, fun q hq => ?_⟩
    by_cases hmem : q ∈ Finset.univ.image π
    · exact hz q hmem hq
    · exact coefficient_zero_outside π d hmem
  · rintro ⟨r, hc, hz⟩
    refine ⟨r, ?_, hc, fun q _ hq => hz q hq⟩
    by_contra hr
    rw [coefficient_zero_outside π d hr] at hc
    exact lt_irrefl 0 hc

end MathEconLib.Examples.Econometrics.QuantalPricing.Merger
