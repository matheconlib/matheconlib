/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.BoxPrices
public import MathEconLibExamples.Macroeconomics.LeontiefAllocation
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resource prices for process investment

The capital row has coefficients one. Additional rows can record energy, water
or emissions per dollar. The model requires additive savings and linear resource
use. Only the zero-plan existence argument needs nonnegative capacities.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Filter Topology MathEconLib.Optimization.FiniteLP

variable {I R : Type*} [Fintype I] [Fintype R] {k f u x y : I → ℝ}
  {A : Matrix R I ℝ} {b p : R → ℝ}

/-- Feasible investments with technical spending caps. -/
def resourcePlans (A : Matrix R I ℝ) (b : R → ℝ) (u : I → ℝ) :=
  {x | Feasible A b x ∧ x ≤ u}

/-- Each project faces the combined bill from all scarce inputs. -/
def ResourceClears (k f u : I → ℝ) (A : Matrix R I ℝ) (b p : R → ℝ) (x : I → ℝ) : Prop :=
  x ∈ resourcePlans A b u ∧ 0 ≤ p ∧ (∀ r, p r * (b r - A.mulVec x r) = 0) ∧
    ∀ i, Responds (k i) (f i) (u i) (A.transpose.mulVec p i) (x i)

private theorem segment_le {a b c t : ℝ} (ha : a ≤ c) (hb : b ≤ c)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : a + t * (b - a) ≤ c := by
  linarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
    mul_nonneg ht.1 (sub_nonneg.mpr hb)]

omit [Fintype I] in
private theorem segment_box (hx : x ∈ Set.Icc 0 u) (hy : y ∈ Set.Icc 0 u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : x + t • (y - x) ∈ Set.Icc 0 u := by
  refine ⟨fun i ↦ ?_, fun i ↦ segment_le (hx.2 i) (hy.2 i) ht⟩
  change 0 ≤ x i + t * (y i - x i)
  linarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ x i from hx.1 i),
    mul_nonneg ht.1 (show 0 ≤ y i from hy.1 i)]

private theorem slope_bound (hf : 0 ≤ f) (hx : x ∈ Set.Icc 0 u) (hy : y ∈ Set.Icc 0 u)
    {d : ℝ} (hm : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      benefits k f (x + t • (y - x)) - benefits k f x ≤ t * d) :
    dotProduct (fun i ↦ marginal (k i) (f i) (x i)) (y - x) ≤ d := by
  let z := fun t : ℝ ↦ x + t • (y - x)
  let s := fun (i : I) (t : ℝ) ↦
    (y i - x i) * k i / ((1 + x i * f i) * (1 + z t i * f i))
  have h (i : I) : 0 < 1 + x i * f i :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hx.1 i) (hf i))
  have hc (i : I) : ContinuousAt (s i) 0 := by
    unfold s z
    apply ContinuousAt.div
    · exact continuousAt_const
    · fun_prop
    · simpa using (mul_pos (h i) (h i)).ne'
  have hl : Tendsto (fun t ↦ ∑ i, s i t) (𝓝[>] 0) (𝓝 (∑ i, s i 0)) :=
    tendsto_finsetSum _ fun i _ ↦ (hc i).tendsto.mono_left nhdsWithin_le_nhds
  have he : dotProduct (fun i ↦ marginal (k i) (f i) (x i)) (y - x) = ∑ i, s i 0 := by
    apply Finset.sum_congr rfl
    intro i _
    simp [s, z, marginal]
    ring
  rw [he]
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  apply le_of_mul_le_mul_left _ ht.1
  refine le_trans (le_of_eq ?_) (hm t ht')
  unfold benefits
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hd := h i
  have hz : 0 < 1 + z t i * f i :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ((segment_box hx hy ht').1 i) (hf i))
  change t * s i t = gain (k i) (f i) (z t i) - gain (k i) (f i) (x i)
  unfold s gain
  rw [div_sub_div _ _ hz.ne' hd.ne', ← mul_div_assoc]
  congr 1
  · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    ring
  · exact mul_comm _ _

/-- At an optimum the vector of current marginal values is itself supported
by resource prices, including for zero capacities. -/
theorem resource_prices (hf : 0 ≤ f) (hx : x ∈ resourcePlans A b u)
    (hm : IsMaxOn (benefits k f) (resourcePlans A b u) x) :
    ∃ p, ResourceClears k f u A b p x := by
  let c := fun i ↦ marginal (k i) (f i) (x i)
  have h (y : I → ℝ) (hy : Feasible A b y) (hu : y ≤ u) :
      dotProduct c y ≤ dotProduct c x := by
    apply sub_nonpos.mp
    rw [← dotProduct_sub]
    apply slope_bound hf ⟨hx.1.1, hx.2⟩ ⟨hy.1, hu⟩
    intro t ht
    rw [mul_zero]
    apply sub_nonpos.mpr
    have hz := segment_box (x := x) (y := y) (u := u) ⟨hx.1.1, hx.2⟩ ⟨hy.1, hu⟩ ht
    apply hm
    refine ⟨⟨hz.1, fun r ↦ ?_⟩, hz.2⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
    exact segment_le (hx.1.2 r) (hy.2 r) ht
  obtain ⟨p, hp, hs, hr⟩ := box_prices hx.1 hx.2 h
  exact ⟨p, hx, hp, hs, hr⟩

/-- Global support across simultaneous changes in all resource limits. -/
theorem resource_bound (hk : 0 ≤ k) (hf : 0 ≤ f) (h : ResourceClears k f u A b p x)
    {a : R → ℝ} (hy : y ∈ resourcePlans A a u) :
    benefits k f y - benefits k f x ≤ dotProduct (a - b) p := by
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    priced_best (hk i) (hf i) ⟨h.1.1.1 i, h.1.2 i⟩ ⟨hy.1.1 i, hy.2 i⟩ (h.2.2.2 i)
  simp only [Finset.sum_sub_distrib] at hl
  change benefits k f y - dotProduct (A.transpose.mulVec p) y ≤
    benefits k f x - dotProduct (A.transpose.mulVec p) x at hl
  rw [accounting, accounting] at hl
  have he : dotProduct (A.mulVec x) p = dotProduct b p := by
    apply Finset.sum_congr rfl
    intro r _
    linarith [h.2.2.1 r]
  have ha : dotProduct (A.mulVec y) p ≤ dotProduct a p :=
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hy.1.2 r) (h.2.1 r)
  rw [sub_dotProduct]
  linarith

/-- Feasibility and optimality are equivalent to decentralized project responses
and complementary slackness at a common vector of input prices. -/
theorem resource_allocation_iff (hk : 0 ≤ k) (hf : 0 ≤ f) :
    x ∈ resourcePlans A b u ∧ IsMaxOn (benefits k f) (resourcePlans A b u) x ↔
      ∃ p, ResourceClears k f u A b p x := by
  refine ⟨fun h ↦ resource_prices hf h.1 h.2, ?_⟩
  rintro ⟨p, hp⟩
  refine ⟨hp.1, fun y hy ↦ ?_⟩
  have he := resource_bound hk hf hp hy
  rw [sub_self, zero_dotProduct] at he
  exact sub_nonpos.mp he

/-- Every feasible instance has an optimal allocation with supporting prices. -/
theorem resource_attainment (hf : 0 ≤ f) (hn : (resourcePlans A b u).Nonempty)
    (k : I → ℝ) : ∃ x p, ResourceClears k f u A b p x ∧
      IsMaxOn (benefits k f) (resourcePlans A b u) x := by
  have hc : IsCompact (resourcePlans A b u) := by
    have he : resourcePlans A b u =
        Set.Icc 0 u ∩ ⋂ r, {z | A.mulVec z r ≤ b r} := by
      ext z
      simp only [resourcePlans, Feasible, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_Icc, Set.mem_iInter]
      exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    rw [he]
    apply isCompact_Icc.inter_right
    refine isClosed_iInter fun r ↦ isClosed_le ?_ continuous_const
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have ht : ContinuousOn (benefits k f) (resourcePlans A b u) := by
    apply continuousOn_finsetSum
    intro i _
    exact ((continuous_apply i).mul continuous_const).continuousOn.div
      (continuous_const.add ((continuous_apply i).mul continuous_const)).continuousOn
      (fun z hz ↦ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hz.1.1 i) (hf i))).ne')
  obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn hn ht
  obtain ⟨p, hp⟩ := resource_prices hf hx hm
  exact ⟨x, p, hp, hm⟩

/-- Nonnegative budgets and caps suffice even when some resources are unavailable. -/
theorem resource_exists (hf : 0 ≤ f) (hu : 0 ≤ u) (hb : 0 ≤ b) (k : I → ℝ)
    (A : Matrix R I ℝ) : ∃ x p, ResourceClears k f u A b p x ∧
      IsMaxOn (benefits k f) (resourcePlans A b u) x :=
  resource_attainment hf ⟨0, ⟨fun _ ↦ le_rfl, fun r ↦ by simpa using hb r⟩, hu⟩ k

/-- Global support of savings for every capacity vector characterizes exactly
the clearing prices, including when redundant constraints permit many prices. -/
theorem resource_shadow_iff (hk : 0 ≤ k) (hf : 0 ≤ f) (hx : x ∈ resourcePlans A b u) :
    ResourceClears k f u A b p x ↔ 0 ≤ p ∧ ∀ a y, y ∈ resourcePlans A a u →
      benefits k f y - benefits k f x ≤ dotProduct (a - b) p := by
  classical
  refine ⟨fun h ↦ ⟨h.2.1, fun _ _ ↦ resource_bound hk hf h⟩, ?_⟩
  rintro ⟨hp, h⟩
  have he : dotProduct (b - A.mulVec x) p = 0 := by
    have ht := h (A.mulVec x) x ⟨⟨hx.1.1, fun _ ↦ le_rfl⟩, hx.2⟩
    apply le_antisymm
    · rw [sub_dotProduct] at ht ⊢
      linarith
    · exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (sub_nonneg.mpr (hx.1.2 r)) (hp r)
  refine ⟨hx, hp, fun r ↦ ?_, fun i ↦ ?_⟩
  · rw [mul_comm]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hx.1.2 j)) (hp j))).mp he r (Finset.mem_univ r)
  · have ht (v : ℝ) (hv : x i + v ∈ Set.Icc 0 (u i)) :
        marginal (k i) (f i) (x i) * v ≤ A.transpose.mulVec p i * v := by
      let y := x + Pi.single i v
      have hy : y ∈ Set.Icc 0 u := by
        constructor <;> intro j <;> by_cases e : j = i
        · subst j; simpa [y] using hv.1
        · simpa [y, Pi.single_apply, e] using hx.1.1 j
        · subst j; simpa [y] using hv.2
        · simpa [y, Pi.single_apply, e] using hx.2 j
      have hs : dotProduct (fun j ↦ marginal (k j) (f j) (x j)) (y - x) ≤
          dotProduct (A.transpose.mulVec p) (y - x) := by
        apply slope_bound hf ⟨hx.1.1, hx.2⟩ hy
        intro t ht
        let z := x + t • (y - x)
        have hz := segment_box (x := x) ⟨hx.1.1, hx.2⟩ hy ht
        have hc := h (A.mulVec z) z ⟨⟨hz.1, fun _ ↦ le_rfl⟩, hz.2⟩
        rw [sub_dotProduct] at he hc
        unfold z at hc
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
          smul_eq_mul] at hc
        rw [accounting]
        linarith
      simpa [y, dotProduct_single] using hs
    constructor
    · intro hi
      exact le_of_mul_le_mul_right (ht (u i - x i) (by
        rw [add_sub_cancel]
        exact ⟨le_trans (hx.1.1 i) (hx.2 i), le_rfl⟩)) (sub_pos.mpr hi)
    · intro hi
      have hd := ht (-x i) (by
        rw [add_neg_cancel]
        exact ⟨le_rfl, le_trans (hx.1.1 i) (hx.2 i)⟩)
      apply le_of_mul_le_mul_right _ hi
      linarith

/-- Exact loss from idle resources, boundary choices and project curvature. -/
theorem resource_gap (hf : 0 ≤ f) (h : ResourceClears k f u A b p x)
    (hy : y ∈ resourcePlans A b u) :
    benefits k f x - benefits k f y = dotProduct (b - A.mulVec y) p +
      ∑ i, ((marginal (k i) (f i) (x i) - A.transpose.mulVec p i) * (x i - y i) +
        marginal (k i) (f i) (x i) * f i * (y i - x i) ^ 2 / (1 + y i * f i)) := by
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦
    priced_gap (k i) (A.transpose.mulVec p i) (hf i) (h.1.1.1 i) (hy.1.1 i)
  rw [← hs, sub_dotProduct]
  simp only [Finset.sum_sub_distrib]
  have he : dotProduct (A.mulVec x) p = dotProduct b p := by
    apply Finset.sum_congr rfl
    intro r _
    linarith [h.2.2.1 r]
  have hx := accounting A p x
  have hz := accounting A p y
  unfold benefits
  unfold dotProduct at *
  linarith

-- Four retrofits and four rows (capital, energy, water, emissions).
-- The first retrofit needs only capital. Each other project also uses one
-- unit of its designated resource per dollar. All four prices are positive.
example :
    let w : Bool × Bool → ℝ := fun (i, j) ↦ if i then (if j then 4 else 3) else
      (if j then 2 else 1)
    let A : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
      Matrix.of fun r i ↦ if r = (false, false) ∨ i = r then 1 else 0
    ResourceClears (fun i ↦ if i = (false, false) then 4 else 4 * (1 + w i))
      (fun _ ↦ 1) (fun _ ↦ 2) A (fun r ↦ if r = (false, false) then 4 else 1)
      w (fun _ ↦ 1) := by
  have he (r : Bool × Bool) : Finset.univ.filter (fun i ↦ i = r) = {r} := by ext; simp
  norm_num [ResourceClears, resourcePlans, Feasible, Pi.le_def, Responds, marginal,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Prod.forall, Bool.forall_bool, he]

end MathEconLibExamples.Leontief
