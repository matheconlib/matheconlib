/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefFeedback
public import MathEconLibExamples.Macroeconomics.LeontiefValuation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capital rationing for indivisible input upgrades

The bill reduction is willingness to pay. A menu can be ranked by savings
per dollar, but maximizing net savings uses absolute surplus and includes
the option of retaining the incumbent. Fees consume the same capital budget
in which they are priced. All options are evaluated against one baseline.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix

variable {I R : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
  {i j : I} {h : ℝ}

/-- Each resource saves the same scale factor times the embodied requirements of i. -/
theorem cut_resources (ha : ∀ k l, 0 ≤ A k l) (hp : Productive A)
    (hh : 0 ≤ h) (hc : h ≤ A i j) (B : Matrix R I ℝ) (d : I → ℝ) :
    (B * (1 - A)⁻¹) *ᵥ d - (B * (1 - (A - single i j h))⁻¹) *ᵥ d =
      (h * ((1 - A)⁻¹ *ᵥ d) j / (1 + h * (1 - A)⁻¹ j i)) •
        (B *ᵥ ((1 - A)⁻¹).col i) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub, cut_output ha hp hh hc, mulVec_smul]

variable [Fintype R]

/-- Compute willingness to pay using only the baseline inverse and prices. -/
theorem cut_price (ha : ∀ k l, 0 ≤ A k l) (hp : Productive A)
    (hh : 0 ≤ h) (hc : h ≤ A i j) (B : Matrix R I ℝ) (p : R → ℝ) (d : I → ℝ) :
    savingValue A (A - single i j h) B p d =
      h * ((1 - A)⁻¹ *ᵥ d) j / (1 + h * (1 - A)⁻¹ j i) *
        ∑ r, p r * (B *ᵥ ((1 - A)⁻¹).col i) r := by
  obtain ⟨ht, hl⟩ := cut_feasible ha hh hc
  have hv := ((inverse_iff ht).mp (productive_of_reduction hp hl)).1
  rw [← bill_change ((inverse_iff ha).mp hp).1 hv, bill, bill, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← mul_sub, ← Pi.sub_apply, cut_resources ha hp hh hc, Pi.smul_apply, smul_eq_mul]
  ring

/-- At the quoted price the buyer is indifferent, with a strict gain exactly below it. -/
theorem cut_break_even (ha : ∀ k l, 0 ≤ A k l) (hp : Productive A)
    (hh : 0 ≤ h) (hc : h ≤ A i j) (B : Matrix R I ℝ) (p : R → ℝ) (d : I → ℝ) (F : ℝ) :
    let v := h * ((1 - A)⁻¹ *ᵥ d) j / (1 + h * (1 - A)⁻¹ j i) *
      ∑ r, p r * (B *ᵥ ((1 - A)⁻¹).col i) r
    (bill (A - single i j h) B p d + F < bill A B p d ↔ F < v) ∧
    (bill (A - single i j h) B p d + F = bill A B p d ↔ F = v) := by
  obtain ⟨ht, hl⟩ := cut_feasible ha hh hc
  have hv := ((inverse_iff ht).mp (productive_of_reduction hp hl)).1
  dsimp only
  rw [← cut_price ha hp hh hc]
  exact investment ((inverse_iff ha).mp hp).1 hv B p d F

variable {K : Type*}

/-- Division-free ranking of all affordable positive-fee offers, including ties. -/
theorem best_ratio_iff (v f : K → ℝ) (C : ℝ) (k : K) (hf : ∀ l, 0 < f l) :
    (f k ≤ C ∧ ∀ l, f l ≤ C → v l / f l ≤ v k / f k) ↔
      f k ≤ C ∧ ∀ l, f l ≤ C → v l * f k ≤ v k * f l := by
  simp only [div_le_div_iff₀ (hf _) (hf _)]

/-- The best affordable single offer or the outside option attains the maximum.
Zero-cost upgrades are permitted. -/
theorem best_surplus [Finite K] (v f : K → ℝ) (C : ℝ) :
    ∃ s : ℝ, (s = 0 ∨ ∃ k, f k ≤ C ∧ s = v k - f k) ∧
      0 ≤ s ∧ ∀ k, f k ≤ C → v k - f k ≤ s := by
  classical
  let := Fintype.ofFinite K
  let S := insert (0 : ℝ) ((Finset.univ.filter fun k ↦ f k ≤ C).image fun k ↦ v k - f k)
  have hz : 0 ∈ S := Finset.mem_insert_self _ _
  obtain ⟨s, hs, hm⟩ := Finset.exists_max_image S id ⟨0, hz⟩
  refine ⟨s, ?_, hm 0 hz, fun k hk ↦ hm _ ?_⟩
  · simpa [S, eq_comm] using hs
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)

/-- When the chosen fee exhausts capital, its gross saving must also compensate
for every cheaper rival's unspent capital. The incumbent costs no fee. -/
theorem binding_iff (v f : K → ℝ) {C : ℝ} {k : K} (hk : f k = C) :
    (0 ≤ v k - f k ∧ ∀ l, f l ≤ C → v l - f l ≤ v k - f k) ↔
      C ≤ v k ∧ ∀ l, f l ≤ C → v l + (C - f l) ≤ v k := by
  rw [hk, sub_nonneg]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by
    constructor <;> intro h <;> linarith

/-- Every nonempty affordable menu has a highest return per dollar. -/
theorem best_ratio [Finite K] (v f : K → ℝ) (C : ℝ) (hf : ∀ l, 0 < f l)
    (hne : ∃ k, f k ≤ C) :
    ∃ k, f k ≤ C ∧ ∀ l, f l ≤ C → v l * f k ≤ v k * f l := by
  classical
  let := Fintype.ofFinite K
  obtain ⟨a, ha⟩ := hne
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image (Finset.univ.filter fun k ↦ f k ≤ C)
    (fun k ↦ v k / f k) ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  exact ⟨k, (best_ratio_iff v f C k hf).mp ⟨(Finset.mem_filter.mp hk).2,
    fun l hl ↦ hm l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)⟩⟩

/-- Minimizing all-in expenditure over the incumbent and affordable alternatives
is equivalent to clearing break-even and maximizing net resource savings.
Only affordable alternatives require inverse certificates. -/
theorem upgrade_iff (hu : IsUnit (1 - A)) (T : K → Matrix I I ℝ)
    (B : Matrix R I ℝ) (p : R → ℝ) (d : I → ℝ) (f : K → ℝ) (C : ℝ)
    (ht : ∀ l, f l ≤ C → IsUnit (1 - T l)) (k : K) :
    (f k ≤ C ∧ bill (T k) B p d + f k ≤ bill A B p d ∧
      ∀ l, f l ≤ C → bill (T k) B p d + f k ≤ bill (T l) B p d + f l) ↔
    (f k ≤ C ∧ f k ≤ savingValue A (T k) B p d ∧
      ∀ l, f l ≤ C → savingValue A (T l) B p d - f l ≤ savingValue A (T k) B p d - f k) := by
  apply and_congr_right
  intro hk
  rw [← bill_change hu (ht k hk)]
  apply and_congr
  · constructor <;> intro e <;> linarith
  · apply forall_congr'
    intro l
    apply imp_congr_right
    intro hl
    rw [← bill_change hu (ht l hl)]
    constructor <;> intro e <;> linarith

end MathEconLibExamples.Leontief
