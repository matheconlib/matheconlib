/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Investment
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Competing investments under shared resource limits

Each activity earns a linear return less a quadratic cost. Rows may price
capital, labor, water, energy, emissions or technical limits. Signed entries
allow activities that release resources. Linearizing at the optimum yields
a finite LP with the same feasible set, so supporting prices exist even
when strict feasibility fails.

See Boyd and Vandenberghe, *Convex Optimization* (2004), §§4.2.3 and 5.6.2.
-/

@[expose] public section

namespace MathEconLib.Optimization.SharedInvestment

open MathEconLib.Optimization.FiniteLP

variable {I R : Type*} [Fintype I] [Fintype R]
variable {A : Matrix R I ℝ} {b d p : R → ℝ} {c g x y : I → ℝ}

/-- Net portfolio return. Linear coordinates may encode benefit variables. -/
noncomputable def welfare (c g x : I → ℝ) : ℝ :=
  ∑ i, (c i * x i - g i * x i ^ 2)

/-- Marginal net return per unit of each activity. -/
noncomputable def marginal (c g x : I → ℝ) (i : I) : ℝ := c i - 2 * g i * x i

/-- The exact second-order term for moving from one allocation to another. -/
noncomputable def adjustment (g x y : I → ℝ) : ℝ :=
  ∑ i, g i * (y i - x i) ^ 2

/-- An affordable portfolio attaining maximal welfare. -/
def Optimal (A : Matrix R I ℝ) (b : R → ℝ) (c g x : I → ℝ) : Prop :=
  Feasible A b x ∧ ∀ y, Feasible A b y → welfare c g y ≤ welfare c g x

/-- Prices cover marginal returns and exactly exhaust the marginal bill. -/
def Priced (A : Matrix R I ℝ) (b : R → ℝ) (c g x : I → ℝ) (p : R → ℝ) : Prop :=
  Feasible A b x ∧ Covers A (marginal c g x) p ∧
    dotProduct (marginal c g x) x = dotProduct b p

private theorem expansion (c g x y : I → ℝ) :
    welfare c g y - welfare c g x =
      dotProduct (marginal c g x) y - dotProduct (marginal c g x) x - adjustment g x y := by
  unfold welfare dotProduct adjustment marginal
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem mix (a x y : I → ℝ) (t : ℝ) :
    dotProduct a (fun i ↦ (1 - t) * x i + t * y i) =
      (1 - t) * dotProduct a x + t * dotProduct a y := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Necessity follows by moving a small distance toward a putative better
linearized portfolio. No interior or rank condition is required. -/
theorem Optimal.prices (h : Optimal A b c g x) : ∃ p, Priced A b c g x p := by
  have bound (z : I → ℝ) (hz : Feasible A b z) :
      dotProduct (marginal c g x) z ≤ dotProduct (marginal c g x) x := by
    by_contra! hlt
    let D := dotProduct (marginal c g x) z - dotProduct (marginal c g x) x
    have hd : 0 < D := sub_pos.mpr hlt
    let H := max (adjustment g x z) 0 + D
    have hh : D ≤ H := le_add_of_nonneg_left (le_max_right _ _)
    have hp := hd.trans_le hh
    let t := D / H
    have ht : 0 < t := div_pos hd hp
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hp).mpr hh)
    let w := fun i ↦ (1 - t) * x i + t * z i
    have hw : Feasible A b w := by
      refine ⟨fun i ↦ add_nonneg (mul_nonneg ht' (h.1.1 i)) (mul_nonneg ht.le (hz.1 i)), ?_⟩
      intro r
      change dotProduct (A r) (fun i ↦ (1 - t) * x i + t * z i) ≤ b r
      rw [mix]
      exact (add_le_add (mul_le_mul_of_nonneg_left (h.1.2 r) ht')
        (mul_le_mul_of_nonneg_left (hz.2 r) ht.le)).trans (le_of_eq (by ring))
    have he : adjustment g x w = t ^ 2 * adjustment g x z := by
      unfold adjustment w
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hle := sub_nonpos.mpr (h.2 w hw)
    rw [expansion, he] at hle
    unfold w at hle
    rw [mix] at hle
    have hl : adjustment g x z < H := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ hd)
    have hd' : t * adjustment g x z < D :=
      (mul_lt_mul_of_pos_left hl ht).trans_eq (div_mul_cancel₀ _ hp.ne')
    have hgain := mul_lt_mul_of_pos_left hd' ht
    unfold D at hgain
    linarith only [hle, hgain]
  obtain ⟨p, hc, he⟩ := FiniteLP.prices h.1 bound
  exact ⟨p, h.1, hc, le_antisymm (weak h.1 hc) he⟩

/-- A finite budget change equals its old-price valuation less three
corrections at the new plan: unused resources, activity slack and curvature. -/
theorem Priced.change (h : Priced A b c g x p) (d : R → ℝ) (y : I → ℝ) :
    welfare c g y - welfare c g x = dotProduct (d - b) p -
      (∑ r, (d r - (A.mulVec y) r) * p r) -
      (∑ i, ((A.transpose.mulVec p) i - marginal c g x i) * y i) -
      adjustment g x y := by
  rw [expansion, h.2.2]
  have he := accounting A p y
  simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at he ⊢
  linarith only [he]

/-- Global support with the full quadratic correction. -/
theorem Priced.bound (h : Priced A b c g x p) (hy : Feasible A d y) :
    welfare c g y - welfare c g x + adjustment g x y ≤ dotProduct (d - b) p := by
  rw [expansion, h.2.2]
  have hw := weak hy h.2.1
  simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at hw ⊢
  linarith only [hw]

/-- Marginal pricing exactly characterizes optimality for nonnegative curvature. -/
theorem optimal_iff (hg : ∀ i, 0 ≤ g i) :
    Optimal A b c g x ↔ ∃ p, Priced A b c g x p := by
  refine ⟨Optimal.prices, ?_⟩
  rintro ⟨p, h⟩
  refine ⟨h.1, fun z hz ↦ ?_⟩
  have he := h.bound hz
  have ha : 0 ≤ adjustment g x z :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hg i) (sq_nonneg _)
  simp only [sub_self, dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at he
  linarith only [he, ha]

omit [Fintype R] in
/-- Coordinate bounds make the common feasible set compact. -/
theorem compact_feasible {u : I → ℝ} (hu : ∀ z, Feasible A b z → z ≤ u) :
    IsCompact {z | Feasible A b z} := by
  have hc : IsClosed {z | Feasible A b z} := by
    simp only [Feasible, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const
      (continuous_apply i)) (isClosed_iInter fun r ↦ isClosed_le ?_ continuous_const)
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  exact
    (isCompact_Icc (a := (0 : I → ℝ)) (b := u)).of_isClosed_subset hc
      fun z hz ↦ ⟨hz.1, hu z hz⟩

/-- Bounded feasible activity levels suffice for joint attainment of an
optimal portfolio and its resource prices, including zero budgets. -/
theorem exists_priced (hx : Feasible A b x) {u : I → ℝ}
    (hu : ∀ z, Feasible A b z → z ≤ u) (c g : I → ℝ) :
    ∃ y p, Optimal A b c g y ∧ Priced A b c g y p := by
  have hk := compact_feasible hu
  have hw : Continuous (welfare c g) := continuous_finsetSum _ fun i _ ↦
    (continuous_const.mul (continuous_apply i)).sub
      (continuous_const.mul ((continuous_apply i).pow 2))
  obtain ⟨y, hy, he⟩ := hk.exists_isMaxOn ⟨x, hx⟩ hw.continuousOn
  have ho : Optimal A b c g y := ⟨hy, fun _ hz ↦ he hz⟩
  obtain ⟨p, hp⟩ := ho.prices
  exact ⟨y, p, ho, hp⟩

/-- Exactly when the old resource bill predicts a finite change. Feasibility
at the new budgets is enough. Equality forces zero adjustment and both
families of complementary slackness conditions at the old marginal returns. -/
theorem Priced.exact_iff (h : Priced A b c g x p) (hg : ∀ i, 0 ≤ g i)
    (hy : Feasible A d y) :
    welfare c g y - welfare c g x = dotProduct (d - b) p ↔
      (∀ r, (d r - (A.mulVec y) r) * p r = 0) ∧
      (∀ i, ((A.transpose.mulVec p) i - marginal c g x i) * y i = 0) ∧
      ∀ i, g i * (y i - x i) ^ 2 = 0 := by
  have hr (r : R) (_ : r ∈ Finset.univ) :=
    mul_nonneg (sub_nonneg.mpr (hy.2 r)) (h.2.1.1 r)
  have hi (i : I) (_ : i ∈ Finset.univ) :=
    mul_nonneg (sub_nonneg.mpr (h.2.1.2 i)) (hy.1 i)
  have ha (i : I) (_ : i ∈ Finset.univ) := mul_nonneg (hg i) (sq_nonneg (y i - x i))
  rw [h.change d y, adjustment, sub_sub, sub_sub, sub_eq_self,
    add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hr)
      (add_nonneg (Finset.sum_nonneg hi) (Finset.sum_nonneg ha)),
    add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hi) (Finset.sum_nonneg ha)]
  simp only [Finset.sum_eq_zero_iff_of_nonneg hr,
    Finset.sum_eq_zero_iff_of_nonneg hi, Finset.sum_eq_zero_iff_of_nonneg ha,
    Finset.mem_univ, forall_const]

/-- Relaxing resource constraints cannot reduce optimal welfare. The gain
lies between the two endpoint valuations corrected for curvature. -/
theorem financing (hx : Priced A b c g x p) {q : R → ℝ} (hy : Priced A d c g y q)
    (hg : ∀ i, 0 ≤ g i) (hbd : b ≤ d) :
    0 ≤ welfare c g y - welfare c g x ∧
    dotProduct (d - b) q + adjustment g y x ≤ welfare c g y - welfare c g x ∧
    welfare c g y - welfare c g x + adjustment g x y ≤ dotProduct (d - b) p := by
  have ho := (optimal_iff hg).mpr ⟨q, hy⟩
  refine ⟨sub_nonneg.mpr (ho.2 x ⟨hx.1.1, fun r ↦ (hx.1.2 r).trans (hbd r)⟩),
    ?_, hx.bound hy.1⟩
  have hl := hy.bound hx.1
  simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at hl ⊢
  linarith only [hl]

end MathEconLib.Optimization.SharedInvestment
