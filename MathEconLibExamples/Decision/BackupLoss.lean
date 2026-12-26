/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Lorenz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Backup care when missed shifts differ in value

Loss is zero whenever primary care works. Backup availability can be correlated
with shift value. The sharp endpoints use the generalized Lorenz curve already
formalized in FinDist.Lorenz. A fractional cutoff splits the mass of a state
between available and unavailable outcomes, including when the state is an atom.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability

namespace MathEconLibExamples.Decision.BackupLoss

variable {α : Type*} [Fintype α] (d : FinDist α) (X : α → ℝ)

/-- State marginal and total probability that backup is usable. -/
def Available (a : ℝ) (j : FinDist (α × Bool)) : Prop :=
  (∀ i, j (i, true) + j (i, false) = d.pmf i) ∧ ∑ i, j (i, true) = a

/-- A risk-neutral household values the loss avoided in available states. -/
def savings (j : FinDist (α × Bool)) : ℝ :=
  j.expect (fun z ↦ if z.2 then X z.1 else 0)

private theorem savings_eq (j : FinDist (α × Bool)) :
    savings X j = ∑ i, j (i, true) * X i := by
  simp only [savings, FinDist.expect, Fintype.sum_prod_type, Fintype.sum_bool,
    FinDist.pmf_eq_coe, Bool.false_eq_true, ite_false, ite_true, smul_eq_mul, mul_zero, add_zero]

private theorem split_iff (a y : ℝ) :
    (∃ j, Available d a j ∧ savings X j = y) ↔
      ∃ w ∈ d.partialWeights a, ∑ i, w i * X i = y := by
  constructor
  · rintro ⟨j, ⟨hm, ha⟩, rfl⟩
    refine ⟨fun i ↦ j (i, true), ⟨fun i ↦ j.nonneg _, fun i ↦ ?_, ha⟩, (savings_eq X j).symm⟩
    exact (le_add_of_nonneg_right (show 0 ≤ j (i, false) from j.nonneg _)).trans_eq (hm i)
  · rintro ⟨w, ⟨hn, hd, hw⟩, rfl⟩
    let mass : α × Bool → ℝ := fun z ↦ if z.2 then w z.1 else d.pmf z.1 - w z.1
    have nonneg : ∀ z, 0 ≤ mass z := by
      rintro ⟨i, b⟩
      cases b
      · exact sub_nonneg.mpr (hd i)
      · exact hn i
    have total : ∑ z, mass z = 1 := by
      rw [Fintype.sum_prod_type, ← d.sum_one]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_bool]
      simp [mass]
    let j : FinDist (α × Bool) := ⟨mass, nonneg, total⟩
    refine ⟨j, ⟨fun i ↦ ?_, hw⟩, ?_⟩
    · change w i + (d.pmf i - w i) = d.pmf i
      ring
    · rw [savings_eq]
      rfl

private theorem complement {a : ℝ} {w : α → ℝ} (hw : w ∈ d.partialWeights a) :
    (fun i ↦ d.pmf i - w i) ∈ d.partialWeights (1 - a) ∧
    ∑ i, (d.pmf i - w i) * X i = d.expect X - ∑ i, w i * X i := by
  obtain ⟨hn, hd, hs⟩ := hw
  refine ⟨⟨fun i ↦ sub_nonneg.mpr (hd i), fun i ↦ sub_le_self _ (hn i), ?_⟩, ?_⟩
  · rw [Finset.sum_sub_distrib, d.sum_one, hs]
  · simp only [sub_mul, Finset.sum_sub_distrib, FinDist.expect, smul_eq_mul]

private theorem interpolate {a y : ℝ} {u v : α → ℝ}
    (hu : u ∈ d.partialWeights a) (hv : v ∈ d.partialWeights a)
    (hl : ∑ i, u i * X i ≤ y) (hr : y ≤ ∑ i, v i * X i) :
    ∃ w ∈ d.partialWeights a, ∑ i, w i * X i = y := by
  rcases hl.eq_or_lt with e | e
  · exact ⟨u, hu, e⟩
  let l := ∑ i, u i * X i
  let r := ∑ i, v i * X i
  have hp : 0 < r - l := sub_pos.mpr (e.trans_le hr)
  let t := (y - l) / (r - l)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hp.le
  have hs : 0 ≤ 1 - t := by
    apply sub_nonneg.mpr
    apply (div_le_one hp).mpr
    linarith only [show y ≤ r from hr]
  have he : t * (r - l) = y - l := div_mul_cancel₀ _ hp.ne'
  obtain ⟨hu₀, hu₁, hu₂⟩ := hu
  obtain ⟨hv₀, hv₁, hv₂⟩ := hv
  refine ⟨fun i ↦ (1 - t) * u i + t * v i, ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩, ?_⟩
  · exact add_nonneg (mul_nonneg hs (hu₀ i)) (mul_nonneg ht (hv₀ i))
  · calc
      _ ≤ (1 - t) * d.pmf i + t * d.pmf i :=
        add_le_add (mul_le_mul_of_nonneg_left (hu₁ i) hs)
          (mul_le_mul_of_nonneg_left (hv₁ i) ht)
      _ = d.pmf i := by ring
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu₂, hv₂]
    ring
  · simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (1 - t) * l + t * r = y
    linarith only [he]

/-- Full identified set, allowing arbitrary dependence and even signed payoffs. -/
theorem exists_available_law_iff {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    (∃ j, Available d a j ∧ savings X j = y) ↔
      y ∈ Set.Icc (d.bottomMass X a) (d.expect X - d.bottomMass X (1 - a)) := by
  rw [split_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hc, he⟩ := complement d X hw
    exact ⟨d.bottomMass_le X hw, by linarith only [he, d.bottomMass_le X hc]⟩
  · rintro ⟨hl, hr⟩
    obtain ⟨u, hu, eu⟩ := d.exists_mem_partialWeights_bottomMass_eq X ha
    have hc : 1 - a ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩
    obtain ⟨v, hv, ev⟩ := d.exists_mem_partialWeights_bottomMass_eq X hc
    obtain ⟨hw, ew⟩ := complement d X hv
    rw [sub_sub_cancel] at hw
    exact interpolate d X hu hw (eu.ge.trans hl) (by linarith only [hr, ew, ev])

end MathEconLibExamples.Decision.BackupLoss
