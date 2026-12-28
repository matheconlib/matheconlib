/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Least-cost habitat offsets

A site i supplies g i verified units of a single habitat class per unit restored,
at cost c i. Restoration is divisible and uncapped. A common nonnegative price p
supports the sites if each cost covers the value of its verified gain. A productive
site with equality can deliver the whole target at that price.

The decomposition separates paying for gains beyond the target from choosing sites
whose cost exceeds the value of their gains. A zero price can make overdelivery free.
No equivalence between different habitat classes is assumed.
-/

public section

namespace MathEconLib.Optimization.HabitatOffset

variable {ι : Type*} [Fintype ι] {g c x : ι → ℝ} {p t : ℝ}

/-- Excess spending equals the value of overdelivery plus each site's excess unit
cost times the quantity restored there. This accounting identity needs no sign assumptions. -/
theorem excess_eq (g c x : ι → ℝ) (p t : ℝ) :
    (∑ i, c i * x i) - p * t =
      p * ((∑ i, g i * x i) - t) + ∑ i, (c i - p * g i) * x i := by
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- A supporting price bounds the cost of every portfolio meeting the target. -/
theorem cost_lower_bound (hp : 0 ≤ p) (hc : ∀ i, p * g i ≤ c i)
    (hx : ∀ i, 0 ≤ x i) (ht : t ≤ ∑ i, g i * x i) :
    p * t ≤ ∑ i, c i * x i := by
  calc
    _ ≤ p * ∑ i, g i * x i := mul_le_mul_of_nonneg_left ht hp
    _ = ∑ i, p * g i * x i := by simp only [Finset.mul_sum, mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) (hx i)

/-- Exact cost recovery requires zero priced oversupply and tight unit cost on
every used site. No uniqueness or strict positivity of the supporting price is needed. -/
theorem cost_eq_iff (hp : 0 ≤ p) (hc : ∀ i, p * g i ≤ c i)
    (hx : ∀ i, 0 ≤ x i) (ht : t ≤ ∑ i, g i * x i) :
    (∑ i, c i * x i) = p * t ↔
      p * ((∑ i, g i * x i) - t) = 0 ∧ ∀ i, 0 < x i → c i = p * g i := by
  have hn (i : ι) : 0 ≤ (c i - p * g i) * x i :=
    mul_nonneg (sub_nonneg.mpr (hc i)) (hx i)
  have hs : 0 ≤ ∑ i, (c i - p * g i) * x i := Finset.sum_nonneg fun i _ ↦ hn i
  have ho := mul_nonneg hp (sub_nonneg.mpr ht)
  rw [← sub_eq_zero, excess_eq g c x p t]
  constructor
  · intro h
    refine ⟨by linarith, ?_⟩
    intro i hi
    have hle : (c i - p * g i) * x i ≤ ∑ j, (c j - p * g j) * x j :=
      Finset.single_le_sum (f := fun j ↦ (c j - p * g j) * x j)
        (fun j _ ↦ hn j) (Finset.mem_univ i)
    have he : (c i - p * g i) * x i = 0 := le_antisymm (by linarith) (hn i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hi.ne')
  · rintro ⟨h, huse⟩
    rw [h, zero_add]
    apply Finset.sum_eq_zero
    intro i _
    rcases (hx i).eq_or_lt with he | hi
    · rw [← he, mul_zero]
    · rw [huse i hi, sub_self, zero_mul]

/-- A tight productive site attains the lower bound for every nonnegative target.
The witness restores exactly the required amount at that site alone. -/
theorem least_cost (hp : 0 ≤ p) (hc : ∀ i, p * g i ≤ c i)
    {j : ι} (hj : 0 < g j) (he : c j = p * g j) (ht : 0 ≤ t) :
    IsLeast ((fun x : ι → ℝ ↦ ∑ i, c i * x i) ''
      {x | (∀ i, 0 ≤ x i) ∧ t ≤ ∑ i, g i * x i}) (p * t) := by
  classical
  let y : ι → ℝ := fun i ↦ if i = j then t / g j else 0
  have hy (i : ι) : 0 ≤ y i := by
    unfold y
    split
    · exact div_nonneg ht hj.le
    · exact le_rfl
  have sum_y (f : ι → ℝ) : (∑ i, f i * y i) = f j * (t / g j) := by
    rw [Finset.sum_eq_single j]
    · simp [y]
    · intro i _ hij
      simp [y, hij]
    · simp
  have hg : (∑ i, g i * y i) = t := by
    rw [sum_y, mul_div_cancel₀ _ hj.ne']
  refine ⟨⟨y, ⟨hy, hg.ge⟩, ?_⟩, ?_⟩
  · change (∑ i, c i * y i) = p * t
    rw [sum_y, he, mul_assoc, mul_div_cancel₀ _ hj.ne']
  · rintro _ ⟨z, ⟨hz, htz⟩, rfl⟩
    exact cost_lower_bound hp hc hz htz

end MathEconLib.Optimization.HabitatOffset
