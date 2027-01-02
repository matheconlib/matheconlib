/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.TechnologySubstitution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Investment in labor-saving technology

A productivity gain z above baseline a costs c z + k z². Equal increases
in output per unit of labor cost strictly more at higher adoption levels.
Labor per unit becomes 1 / (a + z). The planner pays investment plus the
remaining external production bill. An organizational requirement can
impose a lower bound on z even after external purchases have stopped.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SparseIndustry.Substitution.Adoption

variable {a B c k L z : ℝ}

/-- Expenditure for a productivity gain z. -/
def spend (c k z : ℝ) := c * z + k * z ^ 2

/-- Optimized production expenditure plus adoption expenditure. -/
def total (a B c k z : ℝ) := spend c k z + max 0 (1 - (a + z) * B)

/-- The marginal optimum is capped at self-sufficiency, then raised
to the minimum productivity gain required by the organization. -/
def choice (a B c k L : ℝ) := max L (min (1 / B - a) ((B - c) / (2 * k)))

theorem diminishing {u v d : ℝ} (hk : 0 < k) (h : u < v) (hd : 0 < d) :
    spend c k (u + d) - spend c k u < spend c k (v + d) - spend c k v := by
  unfold spend
  linarith [mul_pos (mul_pos hk hd) (sub_pos.mpr h)]

private theorem strict (hB : 0 < B) (hc : 0 ≤ c) (hk : 0 < k)
    (hL : 0 ≤ L) (hz : L ≤ z) (hne : z ≠ choice a B c k L) :
    total a B c k (choice a B c k L) < total a B c k z := by
  let x := choice a B c k L
  have hbase : L ≤ x := le_max_left _ _
  have hx := hL.trans hbase
  have hq : 0 < k * (z - x) ^ 2 := mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hd : 0 < 2 * k := by positivity
  change total a B c k x < total a B c k z
  unfold total spend
  rcases lt_or_gt_of_ne (show z ≠ x from hne) with h | h
  · have hl : L < x := hz.trans_lt h
    have he : x = min (1 / B - a) ((B - c) / (2 * k)) := by
      exact max_eq_right (le_of_not_gt fun hm ↦ hl.ne (max_eq_left hm.le).symm)
    have h₁ : x ≤ 1 / B - a := he.trans_le (min_le_left _ _)
    have h₂ : x ≤ (B - c) / (2 * k) := he.trans_le (min_le_right _ _)
    have h₃ := (le_div_iff₀ hB).mp (show a + x ≤ 1 / B by linarith)
    have h₄ := (le_div_iff₀ hd).mp h₂
    rw [max_eq_right (sub_nonneg.mpr h₃)]
    linarith [mul_nonneg (sub_nonneg.mpr h₄) (sub_nonneg.mpr h.le),
      le_max_right (0 : ℝ) (1 - (a + z) * B)]
  · have hm : min (1 / B - a) ((B - c) / (2 * k)) ≤ x := le_max_right _ _
    rcases min_le_iff.mp hm with ht | ht
    · have h₁ := (div_le_iff₀ hB).mp (show 1 / B ≤ a + x by linarith)
      rw [max_eq_left (sub_nonpos.mpr h₁)]
      linarith [mul_nonneg hc (sub_nonneg.mpr h.le),
        mul_nonneg (mul_nonneg hk.le hx) (sub_nonneg.mpr h.le),
        le_max_left (0 : ℝ) (1 - (a + z) * B)]
    · have h₁ := (div_le_iff₀ hd).mp ht
      have h₂ := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h.le)
      rcases le_total 0 (1 - (a + x) * B) with hu | hu
      · rw [max_eq_right hu]
        linarith [le_max_right (0 : ℝ) (1 - (a + z) * B)]
      · rw [max_eq_left hu]
        linarith [mul_nonneg hc (sub_nonneg.mpr h.le),
          mul_nonneg (mul_nonneg hk.le hx) (sub_nonneg.mpr h.le),
          le_max_left (0 : ℝ) (1 - (a + z) * B)]

/-- Unique solution for any nonnegative minimum adoption requirement. -/
theorem optimal_iff (hB : 0 < B) (hc : 0 ≤ c) (hk : 0 < k) (hL : 0 ≤ L) :
    (L ≤ z ∧ ∀ y, L ≤ y → total a B c k z ≤ total a B c k y) ↔
      z = choice a B c k L := by
  have h : L ≤ choice a B c k L := le_max_left _ _
  constructor
  · rintro ⟨hz, hm⟩
    by_contra hn
    exact (strict hB hc hk hL hz hn).not_ge (hm _ h)
  · rintro rfl
    refine ⟨h, fun y hy ↦ ?_⟩
    by_cases he : y = choice a B c k L
    · exact le_of_eq (congrArg _ he.symm)
    · exact (strict hB hc hk hL hy he).le

/-- Positive voluntary adoption requires both residual external demand
and an initial marginal cost below the aggregate labor endowment. -/
theorem invest_iff (hB : 0 < B) (hk : 0 < k) :
    0 < choice a B c k 0 ↔ a * B < 1 ∧ c < B := by
  rw [choice, lt_max_iff, lt_min_iff, sub_pos, lt_div_iff₀ hB,
    div_pos_iff_of_pos_right (by positivity : 0 < 2 * k), sub_pos]
  simp

variable {I : Type} [DecidableEq I] [Fintype I] {b : I → ℝ} {x : Profile I}

/-- Link the scalar objective to the actual optimal industry at z. -/
theorem bill (ha : 0 < a) (hz : 0 ≤ z) (hb : ∀ i, 0 < b i)
    (hx : Optimal (menu I (1 / (a + z))) b x) :
    spend c k z + x none = total a (∑ i, b i) c k z := by
  rw [cost (by positivity) hb hx]
  simp [total]

omit [Fintype I] in
/-- A cost-minimizing industry exists at each feasible investment. -/
theorem industry [Finite I] (ha : 0 < a) (hz : 0 ≤ z) (hb : ∀ i, 0 < b i) :
    ∃ x, Optimal (menu I (1 / (a + z))) b x := by
  let := Fintype.ofFinite I
  have ht : 0 < 1 / (a + z) := by positivity
  rcases le_total (∑ i, b i) (1 / (a + z)) with h | h
  · obtain ⟨y, hy, _⟩ := scarce ht hb h
    exact ⟨y, hy⟩
  · obtain ⟨y, hy, _⟩ := cover ht hb Finset.univ h
    exact ⟨y, hy⟩

/-- Joint attainment. Competitors may use any feasible production plan,
including inefficient plans at a different investment level. -/
theorem joint (ha : 0 < a) (hb : ∀ i, 0 < b i) (hB : 0 < ∑ i, b i)
    (hc : 0 ≤ c) (hk : 0 < k) :
    let u := choice a (∑ i, b i) c k 0
    ∃ x, Optimal (menu I (1 / (a + u))) b x ∧
      ∀ y : ℝ, 0 ≤ y → ∀ v ∈ feasible (menu I (1 / (a + y))) b,
        spend c k u + x none ≤ spend c k y + v none := by
  intro u
  have hu : 0 ≤ u := le_max_left _ _
  obtain ⟨x, hx⟩ := industry ha hu hb
  refine ⟨x, hx, fun y hy v hv ↦ ?_⟩
  obtain ⟨w, hw⟩ := industry ha hy hb
  have hm : total a (∑ i, b i) c k u ≤ total a (∑ i, b i) c k y :=
    ((optimal_iff hB hc hk le_rfl).mpr (show u = choice a _ _ _ 0 from rfl)).2 y hy
  rw [bill ha hu hb hx]
  exact hm.trans ((bill (c := c) (k := k) ha hy hb hw).symm.trans_le
    (add_le_add_right (hw.2 v hv) _))

/-- C is the maximum capacity attainable with at most n pools. -/
def Best (b : I → ℝ) (n : ℕ) (C : ℝ) : Prop :=
  (∃ s : Finset I, s.card ≤ n ∧ ∑ i ∈ s, b i = C) ∧
    ∀ s : Finset I, s.card ≤ n → ∑ i ∈ s, b i ≤ C

variable {n : ℕ} {C : ℝ}

omit [DecidableEq I] [Fintype I] in
theorem best_exists [Finite I] [Nonempty I] (hb : ∀ i, 0 < b i) (hn : 0 < n) :
    ∃ C, 0 < C ∧ Best b n C := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨i⟩ := ‹Nonempty I›
  let S := Finset.univ.filter (fun s : Finset I ↦ s.card ≤ n)
  have hi : ({i} : Finset I) ∈ S := by simpa [S] using (show 1 ≤ n from hn)
  obtain ⟨s, hs, hm⟩ := S.exists_max_image (fun t ↦ ∑ j ∈ t, b j) ⟨_, hi⟩
  refine ⟨∑ j ∈ s, b j, ?_, ⟨s, (Finset.mem_filter.mp hs).2, rfl⟩,
    fun t ht ↦ hm t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩
  exact (hb i).trans_le (by simpa using hm _ hi)

/-- Least nonnegative gain allowing at most n technologies, with C the
capacity of the best n pools. -/
def threshold (a C : ℝ) := max 0 (1 / C - a)

/-- The technology limit must exclude the full menu including the fallback. -/
theorem threshold_iff (ha : 0 < a) (hb : ∀ i, 0 < b i) (hn : n ≤ Fintype.card I)
    (hC : 0 < C) (hbest : Best b n C) :
    (0 ≤ z ∧ ∃ x, Optimal (menu I (1 / (a + z))) b x ∧ count x ≤ n) ↔
      threshold a C ≤ z := by
  have he (hz : 0 ≤ z) : 1 / (a + z) ≤ C ↔ 1 / C - a ≤ z := by
    rw [div_le_iff₀ (by positivity : 0 < a + z), sub_le_iff_le_add, div_le_iff₀ hC]
    rw [add_comm z a, mul_comm C]
  constructor
  · rintro ⟨hz, hx⟩
    refine max_le hz ((he hz).mp ?_)
    rcases (budget_iff (by positivity : 0 < 1 / (a + z)) hb n).mp hx with h | ⟨s, hs, ht⟩
    · omega
    · exact ht.trans (hbest.2 s hs)
  · intro h
    have hz := (le_max_left _ _).trans h
    refine ⟨hz, (budget_iff (by positivity : 0 < 1 / (a + z)) hb n).mpr (Or.inr ?_)⟩
    obtain ⟨s, hs, hsum⟩ := hbest.1
    exact ⟨s, hs, ((he hz).mpr ((le_max_right _ _).trans h)).trans_eq hsum.symm⟩

omit [Fintype I] in
/-- At the organizational threshold all production is internal. -/
theorem internal [Finite I] (ha : 0 < a) (hb : ∀ i, 0 < b i) (hC : 0 < C) (hbest : Best b n C)
    (hz : threshold a C ≤ z) (hx : Optimal (menu I (1 / (a + z))) b x) :
    x none = 0 := by
  let := Fintype.ofFinite I
  obtain ⟨s, _, hs⟩ := hbest.1
  have hle : C ≤ ∑ i, b i := hs.symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ ↦ (hb i).le)
  have h0 : 0 ≤ z := (le_max_left _ _).trans hz
  have h₁ := (div_le_iff₀ hC).mp (show 1 / C ≤ a + z by
    have h₂ : 1 / C - a ≤ z := (le_max_right _ _).trans hz
    linarith)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ a + z))
  rw [cost (by positivity) hb hx, one_div, inv_inv, max_eq_left (sub_nonpos.mpr h₂)]


/-- An organizational saving V justifies the technology limit exactly
when it covers the extra optimized cost. Ties are attainable. -/
theorem worth_iff (ha : 0 < a) (hb : ∀ i, 0 < b i) (hn : n ≤ Fintype.card I)
    (hC : 0 < C) (hbest : Best b n C) (hc : 0 ≤ c) (hk : 0 < k) (V : ℝ) :
    let base := total a (∑ i, b i) c k (choice a (∑ i, b i) c k 0)
    (∃ z, 0 ≤ z ∧ ∃ x, Optimal (menu I (1 / (a + z))) b x ∧ count x ≤ n ∧
      spend c k z + x none - V ≤ base) ↔ spend c k (threshold a C) - base ≤ V := by
  intro base
  have hl : 0 ≤ threshold a C := le_max_left _ _
  constructor
  · rintro ⟨z, hz, x, hx, hcount, hv⟩
    have h := (threshold_iff ha hb hn hC hbest).mp ⟨hz, x, hx, hcount⟩
    rw [internal ha hb hC hbest h hx] at hv
    have hm : spend c k (threshold a C) ≤ spend c k z := by
      unfold spend
      exact add_le_add (mul_le_mul_of_nonneg_left h hc)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl h 2) hk.le)
    linarith
  · intro hv
    obtain ⟨hz, x, hx, hcount⟩ := (threshold_iff ha hb hn hC hbest).mpr
      (le_refl (threshold a C))
    refine ⟨_, hz, x, hx, hcount, ?_⟩
    rw [internal ha hb hC hbest le_rfl hx]
    linarith

end MathEconLibExamples.SparseIndustry.Substitution.Adoption
