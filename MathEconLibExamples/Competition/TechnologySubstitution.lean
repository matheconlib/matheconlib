/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.ScarcityWages
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Labor-saving technology and the minimum efficient menu

One unit of output can be bought externally for one, or produced in any
pool i at zero other cost using t units of that pool's labor. An improvement
in AI productivity reduces t > 0. Pools are perfect substitutes in output,
but have separate, potentially unequal, labor endowments.

A profile records the external share at none and actual labor use at some i.
The disjoint input coordinates identify which technologies are active.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SparseIndustry.Substitution

open Set

variable {I : Type} [DecidableEq I] [Fintype I] {t : ℝ} {b : I → ℝ} {x : Profile I}

def recipe (t : ℝ) (j : Option I) : Profile I := axis j (j.elim 1 (fun _ ↦ t))

def menu (I : Type) [DecidableEq I] (t : ℝ) : Set (Profile I) :=
  range (recipe (I := I) t)

/-- Output shares determine each labor coordinate separately. -/
theorem mix_apply (t : ℝ) (w : Option I → ℝ) (j : Option I) :
    (∑ i, w i • recipe t i) j = w j * j.elim 1 (fun _ ↦ t) := by
  simp [Finset.sum_apply, recipe, axis]

private theorem balance_recipe (ht : 0 < t) (j : Option I) :
    priced (fun _ : I ↦ t⁻¹) (recipe t j) = 1 := by
  cases j <;> simp [priced, recipe, axis, ht.ne']

/-- The accounting identity holds on the whole convex hull. -/
theorem balance (ht : 0 < t) (hx : x ∈ convexHull ℝ (menu I t)) :
    0 ≤ x ∧ x none + t⁻¹ * ∑ i, x (some i) = 1 := by
  obtain ⟨J, inst, z, w, hz, _, hp, hw, hm⟩ := eq_pos_convex_span_of_mem_convexHull hx
  constructor
  · rw [← hm]
    intro j
    rw [Finset.sum_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    obtain ⟨k, hk⟩ := hz (mem_range_self i)
    rw [← hk, Pi.smul_apply, smul_eq_mul]
    apply mul_nonneg (hp i).le
    cases k <;> simp [recipe, axis, ht.le]
  · have he (i : J) : priced (fun _ : I ↦ t⁻¹) (z i) = 1 := by
      obtain ⟨k, hk⟩ := hz (mem_range_self i)
      rw [← hk, balance_recipe ht]
    rw [Finset.mul_sum]
    change priced (fun _ : I ↦ t⁻¹) x = 1
    rw [← hm, map_sum]
    simp only [map_smul, smul_eq_mul, he, mul_one, hw]

private theorem implement (ht : 0 < t) (hn : 0 ≤ x)
    (he : x none + t⁻¹ * ∑ i, x (some i) = 1) : x ∈ convexHull ℝ (menu I t) := by
  let w : Option I → ℝ := fun j ↦ j.elim (x none) (fun i ↦ t⁻¹ * x (some i))
  have hw : ∑ j, w j = 1 := by
    rw [Fintype.sum_option]
    simpa [w, ← Finset.mul_sum] using he
  have hp : ∀ j, 0 ≤ w j := by
    rintro (_ | i)
    · exact hn none
    · exact mul_nonneg (inv_nonneg.mpr ht.le) (hn (some i))
  have hm : ∑ j, w j • recipe t j = x := by
    ext j
    rw [mix_apply]
    cases j <;> simp [w, mul_comm, mul_left_comm, mul_assoc, ht.ne']
  rw [← hm]
  exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hp j) hw
    fun j _ ↦ subset_convexHull ℝ _ (mem_range_self j)

/-- If the internal pools cannot cover output, all of them are exhausted. -/
theorem scarce (ht : 0 < t) (hb : ∀ i, 0 < b i) (h : ∑ i, b i ≤ t) :
    ∃ x, Optimal (menu I t) b x ∧ x none = 1 - t⁻¹ * ∑ i, b i ∧
      ∀ i, x (some i) = b i := by
  let x : Profile I := fun j ↦ j.elim (1 - t⁻¹ * ∑ i, b i) b
  have hn : 0 ≤ x := by
    rintro (_ | i)
    · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)).trans_eq
        (inv_mul_cancel₀ ht.ne'))
    · exact (hb i).le
  refine ⟨x, ⟨⟨implement ht hn (sub_add_cancel _ _), fun _ ↦ le_rfl⟩, ?_⟩, rfl, fun _ ↦ rfl⟩
  intro y hy
  have hl : ∑ i, y (some i) ≤ ∑ i, b i := Finset.sum_le_sum fun i _ ↦ hy.2 i
  change 1 - t⁻¹ * ∑ i, b i ≤ y none
  linarith [(balance ht hy.1).2, mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr ht.le)]

/-- Allocate production proportionally to capacities on any covering subset. -/
theorem cover (ht : 0 < t) (hb : ∀ i, 0 < b i) (s : Finset I) (h : t ≤ ∑ i ∈ s, b i) :
    ∃ x, Optimal (menu I t) b x ∧ x none = 0 ∧
      ∀ i, x (some i) = if i ∈ s then t / (∑ j ∈ s, b j) * b i else 0 := by
  let r := t / ∑ i ∈ s, b i
  have hd := ht.trans_le h
  have hr : 0 < r := div_pos ht hd
  have hr' : r ≤ 1 := (div_le_one hd).mpr h
  let x : Profile I := fun j ↦ j.elim 0 (fun i ↦ if i ∈ s then r * b i else 0)
  have hn : 0 ≤ x := by
    rintro (_ | i)
    · exact le_rfl
    · change 0 ≤ if i ∈ s then r * b i else 0
      split
      · exact (mul_pos hr (hb i)).le
      · exact le_rfl
  have he : ∑ i, x (some i) = t := by
    simp only [x, Option.elim_some, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.mul_sum]
    exact div_mul_cancel₀ _ hd.ne'
  refine ⟨x, ⟨⟨implement ht hn ?_, ?_⟩, fun y hy ↦ (balance ht hy.1).1 none⟩,
    rfl, fun _ ↦ rfl⟩
  · rw [he, inv_mul_cancel₀ ht.ne']
    exact zero_add _
  · intro i
    change (if i ∈ s then r * b i else 0) ≤ b i
    split
    · exact mul_le_of_le_one_left (hb i).le hr'
    · exact (hb i).le

/-- Exact minimum external cost at any optimal profile. -/
theorem cost (ht : 0 < t) (hb : ∀ i, 0 < b i) (hx : Optimal (menu I t) b x) :
    x none = max 0 (1 - t⁻¹ * ∑ i, b i) := by
  rcases le_total (∑ i, b i) t with h | h
  · obtain ⟨y, hy, he, _⟩ := scarce ht hb h
    rw [← he, max_eq_right (show 0 ≤ y none from (balance ht hy.1.1).1 none)]
    exact le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1)
  · obtain ⟨y, hy, he, _⟩ := cover ht hb Finset.univ h
    have hl := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)
    rw [inv_mul_cancel₀ ht.ne'] at hl
    rw [max_eq_left (sub_nonpos.mpr hl), ← he]
    exact le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1)

end MathEconLibExamples.SparseIndustry.Substitution
