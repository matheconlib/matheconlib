/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Sion

/-!
# Least-cost resource expansion

A joint investment `x` supplies `g i x` units of resource `i`, including existing
capacity. The planner can buy the remaining shortfall at a constant unit price
`a i` without rationing. A single portfolio can affect several resources.

`exists_optimal_expansion` applies Sion to portfolios and the box of prices.
`support` checks the resulting certificate against arbitrary feasible purchases
at any other targets, even when the competing plan buys more than it needs.
-/

namespace MathEconLib.Optimization.ResourceExpansion

variable {I X : Type*} {K : Set X} {c : X → ℝ} {g : I → X → ℝ}
  {a t p : I → ℝ} {x : X}

public section

/-- The direct purchases needed after a joint investment. -/
noncomputable def purchase (g : I → X → ℝ) (t : I → ℝ) (x : X) (i : I) :=
  max 0 (t i - g i x)

/-- Buying exactly the shortfalls is feasible. -/
theorem purchase_feasible (g : I → X → ℝ) (t : I → ℝ) (x : X) (i : I) :
    0 ≤ purchase g t x i ∧ t i ≤ g i x + purchase g t x i :=
  ⟨le_max_left _ _, sub_le_iff_le_add'.mp (le_max_right _ _)⟩

variable [Fintype I]

/-- A price certificate. Each resource clears at the direct purchase cost
and the portfolio minimizes investment cost net of the value of its output. -/
structure Certificate (K : Set X) (c : X → ℝ) (g : I → X → ℝ)
    (a t : I → ℝ) (x : X) (p : I → ℝ) : Prop where
  mem : x ∈ K
  bounds : p ∈ Set.Icc 0 a
  clears : ∀ i, p i * (t i - g i x) = a i * purchase g t x i
  optimal : ∀ y ∈ K, c x + ∑ i, p i * (t i - g i x) ≤
    c y + ∑ i, p i * (t i - g i y)

/-- A purchased resource is priced at the cap. Strict surplus has zero price. -/
theorem prices (h : Certificate K c g a t x p) (i : I) :
    (g i x < t i → p i = a i) ∧ (t i < g i x → p i = 0) := by
  have he := h.clears i
  unfold purchase at he
  constructor
  · intro hi
    rw [max_eq_right (sub_pos.mpr hi).le] at he
    exact mul_right_cancel₀ (sub_pos.mpr hi).ne' he
  · intro hi
    rw [max_eq_left (sub_neg.mpr hi).le, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_neg.mpr hi).ne

/-- A global lower bound on the cost of new targets. With unchanged targets
it certifies least cost against every feasible portfolio and purchase vector. -/
theorem support (h : Certificate K c g a t x p)
    (r z : I → ℝ) (y : X) (hy : y ∈ K) (hz : ∀ i, 0 ≤ z i)
    (hr : ∀ i, r i ≤ g i y + z i) :
    c x + (∑ i, a i * purchase g t x i) + (∑ i, p i * (r i - t i)) ≤
      c y + ∑ i, a i * z i := by
  simp_rw [← h.clears]
  refine (add_le_add_left (h.optimal y hy) _).trans ?_
  rw [add_assoc, ← Finset.sum_add_distrib]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_add, show t i - g i y + (r i - t i) = r i - g i y by ring]
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (hr i)) (h.bounds.1 i)).trans
    (mul_le_mul_of_nonneg_right (h.bounds.2 i) (hz i))

/-- Holding targets fixed, no feasible portfolio and purchase vector costs less. -/
theorem least_cost (h : Certificate K c g a t x p)
    (y : X) (hy : y ∈ K) (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    (ht : ∀ i, t i ≤ g i y + z i) :
    c x + (∑ i, a i * purchase g t x i) ≤ c y + ∑ i, a i * z i := by
  simpa using support h t z y hy hz ht

variable [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]

/-- A least-cost portfolio with supporting prices exists for every target vector.
Only the joint investments are constrained to a compact convex set. -/
theorem exists_optimal_expansion (hne : K.Nonempty) (hc : Convex ℝ K) (hk : IsCompact K)
    (cc : ContinuousOn c K) (cv : ConvexOn ℝ K c)
    (cg : ∀ i, ContinuousOn (g i) K) (gv : ∀ i, ConcaveOn ℝ K (g i))
    (ha : ∀ i, 0 ≤ a i) (t : I → ℝ) :
    ∃ x p, Certificate K c g a t x p := by
  let f := fun (y : X) (q : I → ℝ) ↦ c y + ∑ i, q i * (t i - g i y)
  have cf (q : I → ℝ) : ContinuousOn (fun y ↦ f y q) K :=
    cc.add (continuousOn_finsetSum _ fun i _ ↦
      continuousOn_const.mul (continuousOn_const.sub (cg i)))
  have cq (y) : Continuous (f y) := by unfold f; fun_prop
  have vf (q) (hq : q ∈ Set.Icc 0 a) : ConvexOn ℝ K (fun y ↦ f y q) := by
    refine cv.add (g := fun y ↦ ∑ i, q i * (t i - g i y)) ⟨hc, ?_⟩
    intro y hy z hz b d hb hd hbd
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact (ConvexOn.smul (hq.1 i) ((convexOn_const (t i) hc).sub (gv i))).2 hy hz hb hd hbd
  have box : Convex ℝ (Set.Icc (0 : I → ℝ) a) := by
    intro q hq r hr b d hb hd hbd
    have h (i) := (convex_Icc (𝕜 := ℝ) 0 (a i))
      (show q i ∈ Set.Icc 0 (a i) from ⟨hq.1 i, hq.2 i⟩)
      (show r i ∈ Set.Icc 0 (a i) from ⟨hr.1 i, hr.2 i⟩) hb hd hbd
    exact ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩
  have vq (y) : ConcaveOn ℝ (Set.Icc 0 a) (f y) := by
    refine ⟨box, ?_⟩
    intro q _ r _ b d _ _ hbd
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul, Finset.mul_sum,
      Finset.sum_add_distrib, mul_assoc]
    linarith only [congrArg (fun k : ℝ ↦ k * c y) hbd]
  obtain ⟨x, hx, p, hp, hs⟩ := Sion.exists_isSaddlePointOn (f := f) hne hc hk
    (fun q _ ↦ (cf q).lowerSemicontinuousOn) (fun q hq ↦ (vf q hq).quasiconvexOn)
    box ⟨0, le_rfl, ha⟩ isCompact_Icc
    (fun y _ ↦ (cq y).upperSemicontinuous.upperSemicontinuousOn _)
    (fun y _ ↦ (vq y).quasiconcaveOn)
  refine ⟨x, p, hx, hp, ?_, fun y hy ↦ hs y hy p hp⟩
  let q := fun i ↦ if g i x ≤ t i then a i else 0
  have hq : q ∈ Set.Icc 0 a := by
    constructor <;> intro i <;> simp only [q, Pi.zero_apply] <;> split <;> simp [ha]
  have he (i) : q i * (t i - g i x) = a i * purchase g t x i := by
    simp only [q, purchase]
    split
    next h => rw [max_eq_right (sub_nonneg.mpr h)]
    next h => rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h)), mul_zero, zero_mul]
  have hn (i) (_ : i ∈ Finset.univ) : 0 ≤ q i * (t i - g i x) - p i * (t i - g i x) := by
    rw [he, sub_nonneg]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (hp.1 i)).trans
      (mul_le_mul_of_nonneg_right (hp.2 i) (purchase_feasible g t x i).1)
  have hz := hs x hx q hq
  unfold f at hz
  have hz' : ∑ i, (q i * (t i - g i x) - p i * (t i - g i x)) = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg hn)
    rw [Finset.sum_sub_distrib]
    linarith
  intro i
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hz' i
    (Finset.mem_univ i))).symm.trans (he i)

end

end MathEconLib.Optimization.ResourceExpansion
