/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Attained finite tail thresholds

For a tail mass in `(0,1]`, a capped law attains the Rockafellar–Uryasev
threshold bound at an observed loss. Fractional mass on the threshold atom
handles ties and null states. No new distribution or CVaR carrier is introduced:
the result identifies a greatest capped expectation and a least threshold
expression. A local threshold bound eliminates the temporary dependency on
`BayesianTailRestart` (upstream PR #2034); its public inequality can replace
this local step once that module is available. No second public API is added.

Reference: R. T. Rockafellar and S. Uryasev, *Conditional value-at-risk for
general loss distributions* (2002), DOI 10.1016/S0378-4266(02)00271-6.
-/

@[expose] public noncomputable section

open BigOperators Finset

namespace MathEconLib.Probability.FinDist

variable {S : Type*} [Fintype S]

/-- Prior mass strictly above a threshold. -/
private def above (p : FinDist S) (x : S → ℝ) (t : ℝ) : ℝ :=
  ∑ i, if t < x i then p.pmf i else 0

/-- Prior mass exactly at the threshold. -/
private def atom (p : FinDist S) (x : S → ℝ) (t : ℝ) : ℝ :=
  ∑ i, if x i = t then p.pmf i else 0

/-- Prior mass weakly above a threshold. -/
private def weakAbove (p : FinDist S) (x : S → ℝ) (t : ℝ) : ℝ :=
  ∑ i, if t ≤ x i then p.pmf i else 0

private theorem weakAbove_eq (p : FinDist S) (x : S → ℝ) (t : ℝ) :
    weakAbove p x t = above p x t + atom p x t := by
  unfold weakAbove above atom
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (x i) t with h | h | h
  · simp [h.not_ge, h.not_gt, h.ne]
  · simp [h]
  · simp [h.le, h, h.ne']

/-- An observed threshold whose strict upper mass is below the requested tail
mass and whose weak upper mass is at least that mass. The threshold carries
positive mass, even when some listed losses are null states. -/
private theorem exists_cut (p : FinDist S) (x : S → ℝ) (τ : ℝ)
    (hτ : 0 < τ) (hu : τ ≤ 1) :
    ∃ i : S, above p x (x i) < τ ∧ τ ≤ weakAbove p x (x i) := by
  classical
  obtain ⟨a, _⟩ := p.exists_pmf_pos
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image univ x ⟨a, mem_univ a⟩
  have hmin : weakAbove p x (x m) = 1 := by
    unfold weakAbove
    rw [← p.sum_one]
    apply Finset.sum_congr rfl
    intro j hj
    exact ite_eq_left (hm j hj)
  let candidates := univ.filter (fun i ↦ τ ≤ weakAbove p x (x i))
  have hn : candidates.Nonempty :=
    ⟨m, mem_filter.mpr ⟨mem_univ _, by rw [hmin]; exact hu⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image candidates x hn
  have hge := (mem_filter.mp hi).2
  refine ⟨i, ?_, hge⟩
  by_contra! ha
  let larger := univ.filter (fun j ↦ x i < x j)
  have hlarge : larger.Nonempty := by
    by_contra hn'
    have hz : above p x (x i) = 0 := by
      unfold above
      apply Finset.sum_eq_zero
      intro j _
      apply ite_eq_right
      intro h
      exact hn' ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    linarith
  obtain ⟨j, hj, hleast⟩ := Finset.exists_min_image larger x hlarge
  have hij := (mem_filter.mp hj).2
  have he : weakAbove p x (x j) = above p x (x i) := by
    unfold weakAbove above
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : x i < x k
    · rw [ite_eq_left hk, ite_eq_left (hleast k (mem_filter.mpr ⟨mem_univ _, hk⟩))]
    · rw [ite_eq_right hk, ite_eq_right (not_le.mpr (lt_of_le_of_lt (le_of_not_gt hk) hij))]
  have hj' : j ∈ candidates := mem_filter.mpr ⟨mem_univ _, by rw [he]; exact ha⟩
  exact (not_lt_of_ge (hmax j hj')) hij

private def density (x : S → ℝ) (t a : ℝ) (i : S) : ℝ :=
  if t < x i then 1 else if x i = t then a else 0

omit [Fintype S] in
private theorem density_bounds (x : S → ℝ) (t a : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1)
    (i : S) : 0 ≤ density x t a i ∧ density x t a i ≤ 1 := by
  unfold density
  split_ifs <;> constructor <;> linarith

private theorem density_sum (p : FinDist S) (x : S → ℝ) (t a : ℝ) :
    (∑ i, p.pmf i * density x t a i) = above p x t + a * atom p x t := by
  unfold above atom
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (x i) t with h | h | h
  · simp [density, h.not_gt, h.ne]
  · simp [density, h, mul_comm]
  · simp [density, h, h.ne']

/-- The exact upper-tail capped-law maximum equals the exact minimum threshold
envelope. Both are attained, including at ties, with no full-support premise.
The quantile atom may be split fractionally. -/
theorem tail_threshold_attained (p : FinDist S) (x : S → ℝ) (τ : ℝ)
    (hτ : 0 < τ) (hu : τ ≤ 1) :
    ∃ (i : S) (q : FinDist S),
      0 < p.expect (fun j ↦ if x j = x i then (1 : ℝ) else 0) ∧
      (∀ j, τ * q.pmf j ≤ p.pmf j) ∧
      q.expect x = x i + p.expect (fun j ↦ max 0 (x j - x i)) / τ ∧
      (∀ r : FinDist S, (∀ j, τ * r.pmf j ≤ p.pmf j) → r.expect x ≤ q.expect x) ∧
      ∀ t : ℝ, q.expect x ≤ t + p.expect (fun j ↦ max 0 (x j - t)) / τ := by
  classical
  obtain ⟨i, hlt, hge⟩ := exists_cut p x τ hτ hu
  let t := x i
  change above p x t < τ at hlt
  change τ ≤ weakAbove p x t at hge
  rw [weakAbove_eq] at hge
  have hatom : 0 < atom p x t := by linarith
  let a := (τ - above p x t) / atom p x t
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hlt.le) hatom.le
  have hau : a ≤ 1 := by
    unfold a
    apply (div_le_iff₀ hatom).2
    linarith
  have hs : (∑ j, p.pmf j * density x t a j) = τ := by
    rw [density_sum]
    unfold a
    rw [div_mul_cancel₀ _ hatom.ne']
    ring
  let q : FinDist S := ⟨fun j ↦ p.pmf j * density x t a j / τ, by
    constructor
    · intro j
      exact div_nonneg (mul_nonneg (p.nonneg j) (density_bounds x t a ha hau j).1) hτ.le
    · rw [← Finset.sum_div, hs, div_self hτ.ne']⟩
  have hq (j : S) : τ * q.pmf j = p.pmf j * density x t a j := by
    change τ * (p.pmf j * density x t a j / τ) = _
    field_simp [hτ.ne']
  have hc (j : S) : τ * q.pmf j ≤ p.pmf j := by
    rw [hq]
    exact mul_le_of_le_one_right (p.nonneg j) (density_bounds x t a ha hau j).2
  have he : τ * q.expect (fun j ↦ x j - t) = p.expect (fun j ↦ max 0 (x j - t)) := by
    simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, hq]
    rcases lt_trichotomy (x j) t with h | h | h
    · simp [density, h.not_gt, h.ne, max_eq_left (sub_nonpos.mpr h.le)]
    · simp [density, h]
    · simp [density, h, max_eq_right (sub_nonneg.mpr h.le)]
  rw [expect_sub, expect_const] at he
  have he' : q.expect x - t = p.expect (fun j ↦ max 0 (x j - t)) / τ :=
    (eq_div_iff hτ.ne').2 (by rw [mul_comm]; exact he)
  have eq : q.expect x = t + p.expect (fun j ↦ max 0 (x j - t)) / τ := by linarith
  have hmass : p.expect (fun j ↦ if x j = x i then (1 : ℝ) else 0) = atom p x t := by
    simp only [expect_eq_sum, smul_eq_mul, atom, t]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  have hpos : 0 < p.expect (fun j ↦ if x j = x i then (1 : ℝ) else 0) := by
    rw [hmass]
    exact hatom
  -- The threshold estimate is local to the attainment proof. No public duplicate
  -- of the pending Bayesian-tail certificate is needed.
  have envelope (r : FinDist S) (hr : ∀ j, τ * r.pmf j ≤ p.pmf j) (z : ℝ) :
      r.expect x ≤ z + p.expect (fun j ↦ max 0 (x j - z)) / τ := by
    have hb : τ * r.expect (fun j ↦ x j - z) ≤
        p.expect (fun j ↦ max 0 (x j - z)) := by
      simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_assoc]
      by_cases hj : 0 ≤ x j - z
      · rw [max_eq_right hj]
        exact mul_le_mul_of_nonneg_right (hr j) hj
      · rw [max_eq_left (le_of_not_ge hj), mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hτ.le (r.nonneg j))
          (le_of_not_ge hj)
    rw [expect_sub, expect_const] at hb
    have hh : r.expect x - z ≤ p.expect (fun j ↦ max 0 (x j - z)) / τ :=
      (le_div_iff₀ hτ).2 (by rw [mul_comm]; exact hb)
    linarith
  refine ⟨i, q, hpos, hc, eq, ?_, ?_⟩
  · intro r hr
    rw [eq]
    exact envelope r hr t
  · intro z
    exact envelope q hc z


end MathEconLib.Probability.FinDist
