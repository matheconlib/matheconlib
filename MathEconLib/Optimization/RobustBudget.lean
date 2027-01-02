/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
import Mathlib.Topology.Sion

/-!
# Robust capital allocation

An agency splits a budget among divisible reforms before learning the scenario.
Include cash as a zero-return reform. Starting welfare can vary across scenarios,
so the worst scenario can switch as the budget increases.

The saddle argument follows Arthur Freitas Ramos's use of Sion in
`GameTheory.Strategic.Mixed.Minimax`. Here the two finite types index scenarios
and uses of capital directly. Scenario weights certify upper bounds and need
not be the agency's beliefs.
-/

open MathEconLib.Probability

namespace MathEconLib.Optimization.RobustBudget

variable {I S : Type*} [Fintype I] [Fintype S]

private noncomputable def avg (a : I → S → ℝ) (q : S → ℝ) (x : I → ℝ) :=
  ∑ i, x i * ∑ s, q s * a i s

private def weights (A : Type*) [Fintype A] : Set (A → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

private lemma compactWeights (A : Type*) [Fintype A] : IsCompact (weights A) := by
  have h : weights A = Set.range (fun d : FinDist A ↦ d.val) :=
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨d, rfl⟩; exact d.2⟩
  rw [h]
  exact isCompact_range continuous_subtype_val

private lemma convexWeights (A : Type*) [Fintype A] : Convex ℝ (weights A) := by
  rintro x ⟨hx, sx⟩ y ⟨hy, sy⟩ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, sx, sy, mul_one, hab]

private lemma saddle [Nonempty I] [Nonempty S] (a : I → S → ℝ) :
    ∃ (x : FinDist I) (q : FinDist S) (v : ℝ),
      (∀ s, v ≤ ∑ i, x.pmf i * a i s) ∧
      (∀ i, (∑ s, q.pmf s * a i s) ≤ v) := by
  classical
  let L (q : S → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := avg a q
      map_add' := by intros; simp only [avg, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [avg, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.mul_sum, mul_assoc] }
  let R (x : I → ℝ) : (S → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ avg a q x
      map_add' := by
        intros
        simp only [avg, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intros
        simp only [avg, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
          mul_assoc]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _ }
  have cs (x : I → ℝ) : Continuous (fun q ↦ avg a q x) := by unfold avg; fun_prop
  have ci (q : S → ℝ) : Continuous (avg a q) := by unfold avg; fun_prop
  obtain ⟨q, hq, x, hx, h⟩ := Sion.exists_isSaddlePointOn (f := avg a)
    ⟨_, (FinDist.uniform (α := S)).2⟩ (convexWeights S) (compactWeights S)
    (fun x _ ↦ (cs x).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun x _ ↦ ((R x).convexOn (convexWeights S)).quasiconvexOn)
    (convexWeights I) ⟨_, (FinDist.uniform (α := I)).2⟩ (compactWeights I)
    (fun q _ ↦ (ci q).upperSemicontinuous.upperSemicontinuousOn _)
    (fun q _ ↦ ((L q).concaveOn (convexWeights I)).quasiconcaveOn)
  refine ⟨⟨x, hx⟩, ⟨q, hq⟩, avg a q x, ?_, ?_⟩
  · intro s
    simpa [avg, FinDist.pmf] using h _ ((FinDist.pure s).2) _ hx
  · intro i
    simpa [avg, FinDist.pmf] using
      h _ hq _ ((FinDist.pure i).2)

public section

/-- Scenario welfare for spending levels, including any cash balance. -/
noncomputable def welfare (base : S → ℝ) (gain : I → S → ℝ) (x : I → ℝ) (s : S) :=
  base s + ∑ i, x i * gain i s

/-- Weak duality for any proposed scenario law and nonnegative budget price.
This also bounds plans that leave some of the budget unassigned. -/
theorem upper (base : S → ℝ) (gain : I → S → ℝ) (q : FinDist S)
    {p C w : ℝ} (hp : 0 ≤ p) (hcap : ∀ i, (∑ s, q.pmf s * gain i s) ≤ p)
    (y : I → ℝ) (hy : ∀ i, 0 ≤ y i) (hc : ∑ i, y i ≤ C)
    (hw : ∀ s, w ≤ welfare base gain y s) :
    w ≤ (∑ s, q.pmf s * base s) + C * p := by
  calc
    w = ∑ s, q.pmf s * w := by rw [← Finset.sum_mul, q.sum_one, one_mul]
    _ ≤ ∑ s, q.pmf s * welfare base gain y s :=
      Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hw s) (q.nonneg s)
    _ = (∑ s, q.pmf s * base s) + ∑ i, y i * ∑ s, q.pmf s * gain i s := by
      simp only [welfare, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
    _ ≤ (∑ s, q.pmf s * base s) + C * p := by
      apply add_le_add_right
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hp)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcap i) (hy i)

/-- An optimal split and a supporting price exist simultaneously. The scenario law
prices every reform and the last inequality bounds every guarantee at every
other budget. Setting C = B gives optimality. Cash is counted in the split. -/
theorem exists_optimal_price [Nonempty S] (base : S → ℝ) (gain : I → S → ℝ)
    (cash : I) (idle : ∀ s, gain cash s = 0) {B : ℝ} (hB : 0 ≤ B) :
    ∃ (x : I → ℝ) (q : FinDist S) (p v : ℝ),
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = B ∧ (∀ s, v ≤ welfare base gain x s) ∧
      0 ≤ p ∧ (∀ i, (∑ s, q.pmf s * gain i s) ≤ p) ∧
      v = (∑ s, q.pmf s * base s) + B * p ∧
      ∀ (C w : ℝ) (y : I → ℝ), (∀ i, 0 ≤ y i) → (∑ i, y i) ≤ C →
        (∀ s, w ≤ welfare base gain y s) → w ≤ v + p * (C - B) := by
  let : Nonempty I := ⟨cash⟩
  obtain ⟨z, q, v, hz, hq⟩ := saddle (fun i s ↦ base s + B * gain i s)
  let x := fun i ↦ B * z.pmf i
  have hx (i) : 0 ≤ x i := mul_nonneg hB (z.nonneg i)
  have sx : ∑ i, x i = B := by simp only [x, ← Finset.mul_sum, z.sum_one, mul_one]
  have hv (s) : v ≤ welfare base gain x s := by
    refine (hz s).trans_eq ?_
    simp only [welfare, x, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, z.sum_one, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  let m := fun i ↦ ∑ s, q.pmf s * gain i s
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
  have cap (i) : m i ≤ m j := hj i (Finset.mem_univ i)
  have hp : 0 ≤ m j := by simpa [m, idle] using cap cash
  have eq : v = (∑ s, q.pmf s * base s) + B * m j := by
    refine le_antisymm (upper base gain q hp cap x hx sx.le hv) (le_trans ?_ (hq j))
    simp only [m, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    exact le_of_eq (congrArg _ (Finset.sum_congr rfl
      fun s _ ↦ mul_left_comm B (q.pmf s) (gain j s)))
  refine ⟨x, q, m j, v, hx, sx, hv, hp, cap, eq, ?_⟩
  intro C w y hy hc hw
  rw [eq]
  exact (upper base gain q hp cap y hy hc hw).trans_eq (by ring)

end

end MathEconLib.Optimization.RobustBudget
