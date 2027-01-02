/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.ScarcityWages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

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
    cases k <;> simp only [recipe, axis, Option.elim_none, Option.elim_some] <;>
      split <;> positivity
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
    cases j
    · exact mul_one (x none)
    · simp only [w, Option.elim_some]
      rw [mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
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

omit [Fintype I] in
/-- Allocate production proportionally to capacities on any covering subset. -/
theorem cover [Finite I] (ht : 0 < t) (hb : ∀ i, 0 < b i) (s : Finset I) (h : t ≤ ∑ i ∈ s, b i) :
    ∃ x, Optimal (menu I t) b x ∧ x none = 0 ∧
      ∀ i, x (some i) = if i ∈ s then t / (∑ j ∈ s, b j) * b i else 0 := by
  let := Fintype.ofFinite I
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

/-- Labor pools used by a profile. -/
def pools (x : Profile I) : Finset I := Finset.univ.filter fun i ↦ 0 < x (some i)

/-- Count the active internal recipes and, when used, the external recipe. -/
def count (x : Profile I) : ℕ := (pools x).card + if 0 < x none then 1 else 0

/-- For any shares, each recipe is active exactly when its corresponding
coordinate is positive. This makes the count intrinsic to the profile. -/
theorem active_iff (ht : 0 < t) (w : Option I → ℝ) (j : Option I) :
    0 < (∑ i, w i • recipe t i) j ↔ 0 < w j := by
  rw [mix_apply]
  cases j
  · simp
  · exact mul_pos_iff_of_pos_right ht

theorem binding (ht : 0 < t) (hb : ∀ i, 0 < b i) (hx : Optimal (menu I t) b x)
    (h : ∑ i, b i ≤ t) : ∀ i, x (some i) = b i := by
  obtain ⟨y, hy, he, _⟩ := scarce ht hb h
  have hc := hx.2 y hy.1
  rw [he] at hc
  intro i
  refine le_antisymm (hx.1.2 i) (le_of_not_gt fun hi ↦ ?_)
  have hl := Finset.sum_lt_sum (s := Finset.univ) (fun j _ ↦ hx.1.2 j)
    ⟨i, Finset.mem_univ i, hi⟩
  linarith [(balance ht hx.1.1).2, mul_lt_mul_of_pos_left hl (inv_pos.mpr ht)]

/-- Above the threshold every optimum needs every pool and the fallback. -/
theorem full_count (ht : 0 < t) (hb : ∀ i, 0 < b i) (hx : Optimal (menu I t) b x)
    (h : ∑ i, b i < t) : count x = Fintype.card I + 1 := by
  have hp : 0 < x none := by
    have hl := mul_lt_mul_of_pos_left h (inv_pos.mpr ht)
    rw [inv_mul_cancel₀ ht.ne'] at hl
    rw [cost ht hb hx]
    exact lt_max_of_lt_right (sub_pos.mpr hl)
  have he : pools x = Finset.univ := by
    ext i
    simp [pools, binding ht hb hx h.le, hb]
  simp [count, he, hp]

/-- A covering set is necessary and sufficient. This gives the exact
minimum support by testing each cardinality, including the knife edge. -/
theorem count_iff (ht : 0 < t) (hb : ∀ i, 0 < b i) (h : t ≤ ∑ i, b i) (n : ℕ) :
    (∃ x, Optimal (menu I t) b x ∧ count x ≤ n) ↔
      ∃ s : Finset I, s.card ≤ n ∧ t ≤ ∑ i ∈ s, b i := by
  constructor
  · rintro ⟨x, hx, hn⟩
    have hc : x none = 0 := by
      obtain ⟨y, hy, he, _⟩ := cover ht hb Finset.univ h
      exact (le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1)).trans he
    refine ⟨pools x, (Nat.le_add_right _ _).trans hn, ?_⟩
    obtain ⟨hp, he⟩ := balance ht hx.1.1
    rw [hc, zero_add] at he
    have ht' : t = ∑ i, x (some i) := by
      calc
        t = t * (t⁻¹ * ∑ i, x (some i)) := by rw [he, mul_one]
        _ = _ := mul_inv_cancel_left₀ ht.ne' _
    rw [ht']
    have hs : ∑ i ∈ pools x, x (some i) = ∑ i, x (some i) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi hn'
      exact le_antisymm (le_of_not_gt fun hl ↦ hn' (Finset.mem_filter.mpr ⟨hi, hl⟩))
        (hp (some i))
    rw [← hs]
    exact Finset.sum_le_sum fun i _ ↦ hx.1.2 i
  · rintro ⟨s, hn, hs⟩
    obtain ⟨x, hx, hc, he⟩ := cover ht hb s hs
    have hsub : pools x ⊆ s := by
      intro i hi
      by_contra hnot
      have hl := (Finset.mem_filter.mp hi).2
      rw [he, ite_eq_right hnot] at hl
      exact lt_irrefl _ hl
    exact ⟨x, hx, by simpa [count, hc] using (Finset.card_le_card hsub).trans hn⟩

/-- Strict aggregate surplus permits simultaneous slack at an optimum. -/
theorem spare_iff (ht : 0 < t) (hb : ∀ i, 0 < b i) [Nonempty I] :
    (∃ x, Optimal (menu I t) b x ∧ ∀ i, x (some i) < b i) ↔ t < ∑ i, b i := by
  constructor
  · rintro ⟨x, hx, hs⟩
    obtain ⟨i⟩ := ‹Nonempty I›
    exact lt_of_not_ge fun h ↦ (hs i).ne (binding ht hb hx h i)
  · intro h
    obtain ⟨x, hx, _, he⟩ := cover ht hb Finset.univ h.le
    refine ⟨x, hx, fun i ↦ ?_⟩
    rw [he, ite_eq_left (Finset.mem_univ i)]
    exact mul_lt_of_lt_one_left (hb i) ((div_lt_one (ht.trans h)).mpr h)

private theorem price_identity {p : I → ℝ} (h : Supports (menu I t) b x p) :
    priced p x = x none + ∑ i, p i * b i := by
  change x none + ∑ i, p i * x (some i) = _
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hi := h.clears i
  rw [mul_sub, sub_eq_zero] at hi
  exact hi.symm

/-- Normalize the external cost to one. The common output price r is one
in shortage, zero in surplus, and may lie anywhere in [0,1] at equality. -/
def Price (t B r : ℝ) : Prop :=
  0 ≤ r ∧ r ≤ 1 ∧ (B < t → r = 1) ∧ (t < B → r = 0)

private theorem necessary (ht : 0 < t) (hb : ∀ i, 0 < b i) (hx : Optimal (menu I t) b x)
    {p : I → ℝ} (h : Supports (menu I t) b x p) :
    Price t (∑ i, b i) (priced p x) ∧ ∀ i, p i = priced p x * t⁻¹ := by
  let r := priced p x
  let B := ∑ i, b i
  have he : r = x none + ∑ i, p i * b i := price_identity h
  have hn : 0 ≤ r := he.symm ▸ add_nonneg ((balance ht hx.1.1).1 none)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (h.nonneg i) (hb i).le)
  have hmin (j : Option I) := h.minimizes (recipe t j)
    (subset_convexHull ℝ _ (mem_range_self j))
  have hu : r ≤ 1 := by simpa [r, priced, recipe, axis] using hmin none
  have hl (i : I) : r * t⁻¹ ≤ p i := by
    rw [← div_eq_mul_inv, div_le_iff₀ ht]
    simpa [r, priced, recipe, axis] using hmin (some i)
  have hs : r * t⁻¹ * B ≤ ∑ i, p i * b i := by
    unfold B
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hl i) (hb i).le
  have hc : x none = max 0 (1 - t⁻¹ * B) := cost ht hb hx
  have hlow : x none ≤ r * (1 - t⁻¹ * B) := by linarith
  have hhigh : r * (1 - t⁻¹ * B) ≤ x none := by
    rw [hc]
    rcases le_total 0 (1 - t⁻¹ * B) with hB | hB
    · rw [max_eq_right hB]
      exact mul_le_of_le_one_left hB hu
    · rw [max_eq_left hB]
      exact mul_nonpos_of_nonneg_of_nonpos hn hB
  have heq := le_antisymm hhigh hlow
  refine ⟨⟨hn, hu, ?_, ?_⟩, ?_⟩
  · intro hB
    have hl' := mul_lt_mul_of_pos_left hB (inv_pos.mpr ht)
    rw [inv_mul_cancel₀ ht.ne'] at hl'
    have ha : 0 < 1 - t⁻¹ * B := sub_pos.mpr hl'
    rw [max_eq_right ha.le] at hc
    exact mul_right_cancel₀ ha.ne' (heq.trans (hc.trans (one_mul _).symm))
  · intro hB
    have hl' := mul_lt_mul_of_pos_left hB (inv_pos.mpr ht)
    rw [inv_mul_cancel₀ ht.ne'] at hl'
    have ha : 1 - t⁻¹ * B < 0 := sub_neg.mpr hl'
    rw [max_eq_left ha.le] at hc
    exact (mul_eq_zero.mp (heq.trans hc)).resolve_right ha.ne
  · intro i
    refine le_antisymm (le_of_not_gt fun hi ↦ ?_) (hl i)
    have hlt := Finset.sum_lt_sum (s := Finset.univ)
      (fun j _ ↦ mul_le_mul_of_nonneg_right (hl j) (hb j).le)
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_right hi (hb i)⟩
    rw [← Finset.mul_sum] at hlt
    change r * t⁻¹ * B < _ at hlt
    linarith

private theorem quoted (ht : 0 < t) (hx : x ∈ convexHull ℝ (menu I t)) (r : ℝ) :
    priced (fun _ ↦ r * t⁻¹) x = r + (1 - r) * x none := by
  change x none + ∑ i, r * t⁻¹ * x (some i) = _
  rw [← Finset.mul_sum]
  linarith [congrArg (r * ·) (balance ht hx).2]

/-- Complete characterization of supporting wages at every optimum. -/
theorem wages_iff (ht : 0 < t) (hb : ∀ i, 0 < b i)
    (hx : Optimal (menu I t) b x) (p : I → ℝ) :
    Supports (menu I t) b x p ↔
      ∃ r, Price t (∑ i, b i) r ∧ ∀ i, p i = r * t⁻¹ := by
  constructor
  · intro h
    exact ⟨_, necessary ht hb hx h⟩
  · rintro ⟨r, ⟨hn, hu, hs, hl⟩, hp⟩
    have he : p = fun _ ↦ r * t⁻¹ := funext hp
    subst p
    refine ⟨fun _ ↦ mul_nonneg hn (inv_nonneg.mpr ht.le), ?_, ?_⟩
    · intro i
      rcases lt_or_ge t (∑ i, b i) with h | h
      · simp [hl h]
      · simp [binding ht hb hx h]
    · intro y hy
      rw [quoted ht hx.1.1, quoted ht hy]
      rcases lt_or_ge (∑ i, b i) t with h | h
      · simp [hs h]
      · obtain ⟨z, hz, he, _⟩ := cover ht hb Finset.univ h
        have hx0 := (le_antisymm (hx.2 _ hz.1) (hz.2 _ hx.1)).trans he
        rw [hx0, mul_zero, add_zero]
        exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) ((balance ht hy).1 none))

/-- Exact technology budget test on both sides of the threshold. -/
theorem budget_iff (ht : 0 < t) (hb : ∀ i, 0 < b i) (n : ℕ) :
    (∃ x, Optimal (menu I t) b x ∧ count x ≤ n) ↔
      Fintype.card I + 1 ≤ n ∨ ∃ s : Finset I, s.card ≤ n ∧ t ≤ ∑ i ∈ s, b i := by
  rcases le_or_gt t (∑ i, b i) with h | h
  · rw [count_iff ht hb h]
    refine ⟨Or.inr, ?_⟩
    rintro (hn | hs)
    · exact ⟨Finset.univ, by rw [Finset.card_univ]; omega, h⟩
    · exact hs
  · constructor
    · rintro ⟨x, hx, hn⟩
      exact Or.inl ((full_count ht hb hx h).symm.trans_le hn)
    · rintro (hn | ⟨s, _, hs⟩)
      · obtain ⟨x, hx, _⟩ := scarce ht hb h.le
        exact ⟨x, hx, (full_count ht hb hx h).trans_le hn⟩
      · have hl : ∑ i ∈ s, b i ≤ ∑ i, b i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ ↦ (hb i).le
        exact (h.not_ge (hs.trans hl)).elim

/-- Reducing labor requirements weakly reduces the minimum support. -/
theorem improvement {u : ℝ} (hu : 0 < u) (hut : u ≤ t) (hb : ∀ i, 0 < b i)
    (hx : Optimal (menu I t) b x) :
    ∃ y, Optimal (menu I u) b y ∧ count y ≤ count x := by
  apply (budget_iff hu hb _).mpr
  rcases (budget_iff (hu.trans_le hut) hb _).mp ⟨x, hx, le_rfl⟩ with h | ⟨s, hn, hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨s, hn, hut.trans hs⟩

omit [Fintype I] in
/-- A particular labor constraint can bind at some optimum precisely
when the pool alone cannot produce a unit with strict slack. -/
theorem can_bind_iff [Finite I] (ht : 0 < t) (hb : ∀ i, 0 < b i) (i : I) :
    (∃ x, Optimal (menu I t) b x ∧ x (some i) = b i) ↔ b i ≤ t := by
  let := Fintype.ofFinite I
  constructor
  · rintro ⟨x, hx, hi⟩
    obtain ⟨hn, he⟩ := balance ht hx.1.1
    have hl : t⁻¹ * ∑ j, x (some j) ≤ 1 := by linarith [show 0 ≤ x none from hn none]
    have hu := mul_le_mul_of_nonneg_left hl ht.le
    rw [mul_inv_cancel_left₀ ht.ne', mul_one] at hu
    rw [← hi]
    exact (Finset.single_le_sum (f := fun j ↦ x (some j)) (fun j _ ↦ hn (some j))
      (Finset.mem_univ i)).trans hu
  intro hi
  rcases le_total (∑ j, b j) t with h | h
  · obtain ⟨x, hx, _, he⟩ := scarce ht hb h
    exact ⟨x, hx, he i⟩
  obtain ⟨y, hy, he, _⟩ := cover ht hb Finset.univ h
  rcases (hy.1.2 i).eq_or_lt with hiy | hiy
  · exact ⟨y, hy, hiy⟩
  let a := (b i - y (some i)) / (t - y (some i))
  have hd := sub_pos.mpr (hiy.trans_le hi)
  have ha : 0 < a := div_pos (sub_pos.mpr hiy) hd
  have hu : a ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hi _)
  let z := recipe t (some i)
  let x := a • z + (1 - a) • y
  have hz : z ∈ convexHull ℝ (menu I t) := subset_convexHull ℝ _ (mem_range_self _)
  have hx : x ∈ convexHull ℝ (menu I t) :=
    (convex_convexHull ℝ _) hz hy.1.1 ha.le (sub_nonneg.mpr hu) (by linarith)
  have heq : x (some i) = b i := by
    have hh : a * (t - y (some i)) = b i - y (some i) := div_mul_cancel₀ _ hd.ne'
    simp [x, z, recipe, axis]
    linarith
  have hc : x none = 0 := by simp [x, z, recipe, axis, he]
  refine ⟨x, ⟨⟨hx, ?_⟩, fun u h₁ ↦ hc.trans_le ((balance ht h₁.1).1 none)⟩, heq⟩
  intro j
  by_cases hj : j = i
  · subst j
    exact heq.le
  · have hn : 0 ≤ y (some j) := (balance ht hy.1.1).1 (some j)
    have hl := (mul_le_of_le_one_left hn (show 1 - a ≤ 1 from sub_le_self _ ha.le)).trans
      (hy.1.2 j)
    simpa [x, z, recipe, axis, hj] using hl

omit [Fintype I] in
/-- Below every pool's capacity, all constraints are slack at every
optimum, even for industries concentrating production on one pool. -/
theorem slack_all [Finite I] (ht : 0 < t) (h : ∀ i, t < b i) (hx : Optimal (menu I t) b x) :
    ∀ i, x (some i) < b i := by
  intro i
  refine (hx.1.2 i).lt_of_ne fun hi ↦ ?_
  exact (h i).not_ge ((can_bind_iff ht (fun j ↦ ht.trans (h j)) i).mp ⟨x, hx, hi⟩)

end MathEconLibExamples.SparseIndustry.Substitution
