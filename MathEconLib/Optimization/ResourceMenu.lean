/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Basic
public import MathEconLib.Probability.FinDist.Expect
import MathEconLib.Optimization.FiniteLP
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith

/-!
# Sparse lotteries with several resource constraints

Preserve a finite list of moments and improve a payoff by following a linear dependence
until one positive mass vanishes. Apply this to the optimal distribution from mixed LP
duality. Only expected resource use is constrained, so draws can exceed individual limits.
-/

public section

namespace MathEconLib

open Probability

variable {X R : Type*} [Fintype X] [Fintype R]

namespace Probability.FinDist

private theorem direction (d : FinDist X) (g : R → X → ℝ) (f : X → ℝ)
    (h : Fintype.card R + 1 < d.support.card) :
    ∃ u : X → ℝ, (∀ i, i ∉ d.support → u i = 0) ∧ (∃ i, u i ≠ 0) ∧
      ∑ i, u i = 0 ∧ (∀ r, ∑ i, u i * g r i = 0) ∧ ∑ i, u i * f i ≤ 0 := by
  classical
  let v : d.support → Option R → ℝ := fun i r ↦ r.elim 1 fun a ↦ g a i
  have hn : ¬ LinearIndependent ℝ v := by
    intro hv
    exact h.not_ge (by simpa [Module.finrank_pi] using hv.fintype_card_le_finrank)
  obtain ⟨w, hw, a, ha⟩ := Fintype.not_linearIndependent_iff.mp hn
  let z := fun i ↦ if hi : i ∈ d.support then w ⟨i, hi⟩ else 0
  have hz (i) (hi : i ∉ d.support) : z i = 0 := by simp [z, hi]
  have za : z a.val ≠ 0 := by simpa [z, a.property] using ha
  have sum (r : Option R) : ∑ i, z i * r.elim 1 (fun j ↦ g j i) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ d.support) (fun i _ hi ↦ by
      rw [hz i hi, zero_mul]), Finset.sum_subtype (F := inferInstanceAs (Fintype d.support))
      (p := fun i ↦ i ∈ d.support) d.support (fun _ ↦ Iff.rfl)]
    simpa [Finset.sum_apply, z, v] using congrFun hw r
  have sm : ∑ i, z i = 0 := by simpa using sum none
  have sg (r : R) : ∑ i, z i * g r i = 0 := sum (some r)
  rcases le_total (∑ i, z i * f i) 0 with hl | hr
  · exact ⟨z, hz, ⟨_, za⟩, sm, sg, hl⟩
  · refine ⟨fun i ↦ -z i, fun i hi ↦ by simp [hz i hi], ⟨_, neg_ne_zero.mpr za⟩,
      by simp [Finset.sum_neg_distrib, sm], fun r ↦ ?_, ?_⟩
    · simp [neg_mul, Finset.sum_neg_distrib, sg]
    · simpa [neg_mul, Finset.sum_neg_distrib] using hr

private theorem reduce (d : FinDist X) (g : R → X → ℝ) (f : X → ℝ)
    (h : Fintype.card R + 1 < d.support.card) :
    ∃ e : FinDist X, e.support ⊂ d.support ∧
      (∀ r, e.expect (g r) = d.expect (g r)) ∧ d.expect f ≤ e.expect f := by
  classical
  obtain ⟨u, hu, ⟨a, ha⟩, sm, sg, sf⟩ := direction d g f h
  let A := Finset.univ.filter fun i ↦ 0 < u i
  have ne : A.Nonempty := by
    by_contra hn
    have nonpos (i) (_ : i ∈ Finset.univ) : u i ≤ 0 :=
      le_of_not_gt fun hi ↦ hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    exact ha ((Finset.sum_eq_zero_iff_of_nonpos nonpos).mp sm a (Finset.mem_univ _))
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image A (fun i ↦ d.pmf i / u i) ne
  have ub : 0 < u b := (Finset.mem_filter.mp hb).2
  let t := d.pmf b / u b
  have ht : 0 ≤ t := div_nonneg (d.nonneg _) ub.le
  let e : FinDist X := ⟨fun i ↦ d.pmf i - t * u i, by
    refine ⟨fun i ↦ sub_nonneg.mpr ?_, ?_⟩
    · by_cases hi : 0 < u i
      · exact (le_div_iff₀ hi).mp (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hi)).trans (d.nonneg i)
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sm, mul_zero, sub_zero, d.sum_one]⟩
  have val (i) : e.pmf i = d.pmf i - t * u i := rfl
  have diff (k : X → ℝ) : e.expect k = d.expect k - t * ∑ i, u i * k i := by
    simp only [expect_eq_sum, smul_eq_mul, val, sub_mul, mul_assoc, Finset.sum_sub_distrib,
      Finset.mul_sum]
  refine ⟨e, ⟨?_, ?_⟩, fun r ↦ by rw [diff, sg, mul_zero, sub_zero], ?_⟩
  · intro i hi
    by_contra hn
    have he : 0 < e.pmf i := (Finset.mem_filter.mp hi).2
    rw [val, hu i hn, mul_zero, sub_zero] at he
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  · intro sub
    have he : 0 < e.pmf b := (Finset.mem_filter.mp
      (sub (by_contra fun hn ↦ ub.ne' (hu b hn)))).2
    rw [val, show t * u b = d.pmf b from div_mul_cancel₀ _ ub.ne', sub_self] at he
    exact lt_irrefl _ he
  · rw [diff]
    linarith only [mul_nonpos_of_nonneg_of_nonpos ht sf]

/-- Preserve every specified moment without losing payoff or introducing any new atom. -/
theorem compress_moments (d : FinDist X) (g : R → X → ℝ) (f : X → ℝ) :
    ∃ e : FinDist X, e.support ⊆ d.support ∧ e.support.card ≤ Fintype.card R + 1 ∧
      (∀ r, e.expect (g r) = d.expect (g r)) ∧ d.expect f ≤ e.expect f := by
  by_cases h : d.support.card ≤ Fintype.card R + 1
  · exact ⟨d, Finset.Subset.refl _, h, fun _ ↦ rfl, le_rfl⟩
  obtain ⟨e, he, hg, hf⟩ := reduce d g f (lt_of_not_ge h)
  have hlt := Finset.card_lt_card he
  obtain ⟨k, hk, hc, hkg, hkf⟩ := compress_moments e g f
  exact ⟨k, hk.trans he.1, hc, fun r ↦ (hkg r).trans (hg r), hf.trans hkf⟩
termination_by d.support.card

end Probability.FinDist

namespace Optimization.ConstrainedProgram

open FiniteLP

variable (P : ConstrainedProgram X R Empty)

private def rows : Matrix R X ℝ := Matrix.of fun r i ↦ -P.ineq r i

private def mass : Matrix Unit X ℝ := Matrix.of fun _ _ ↦ 1

omit [Fintype R] in
private theorem bal (w : X → ℝ) :
    Balanced P.rows 0 mass 1 w ↔
      ((∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) ∧ ∀ r, 0 ≤ ∑ i, w i * P.ineq r i := by
  simp only [FiniteLP.Balanced, FiniteLP.Feasible, rows, mass, Matrix.mulVec, dotProduct,
    Matrix.of_apply,
    Pi.zero_apply, Pi.one_apply, mul_one, mul_neg, Finset.sum_neg_distrib, neg_nonpos,
    forall_const, mul_comm]
  tauto

omit [Fintype R] in
private theorem payoff (d : FinDist X) :
    dotProduct P.objective d.pmf = d.expect P.objective := by
  simp [dotProduct, FinDist.expect_eq_sum, mul_comm]

omit [Fintype X] in
private theorem price (p : R → ℝ) (v : ℝ) :
    Supports P.rows mass P.objective p (fun _ ↦ v) ↔
      (∀ r, 0 ≤ p r) ∧ ∀ i, P.lagrangian p Empty.elim i ≤ v := by
  simp only [Supports, rows, mass, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.of_apply, mul_neg, Finset.sum_neg_distrib, lagrangian, Finset.univ_unique,
    Finset.sum_singleton, mul_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_comm]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  constructor <;> intro h <;> linarith

/-- Nonnegative resource prices give an upper bound even for expected feasibility. -/
theorem expect_le_resource_bound (d : FinDist X) (hd : ∀ r, 0 ≤ d.expect (P.ineq r))
    {p : R → ℝ} {v : ℝ} (hp : ∀ r, 0 ≤ p r) (hv : ∀ i, P.lagrangian p Empty.elim i ≤ v) :
    d.expect P.objective ≤ v := by
  have h := weak_mixed ((P.bal d.pmf).mpr ⟨d.property, hd⟩) ((P.price p v).mpr ⟨hp, hv⟩)
  rw [P.payoff] at h
  simpa [dotProduct] using h

/-- Any feasible lottery suffices for joint attainment by a sparse lottery and prices.
Neither a strictly feasible lottery nor a feasible pure plan is needed. -/
theorem sparse_resource_prices (d : FinDist X) (hd : ∀ r, 0 ≤ d.expect (P.ineq r)) :
    ∃ e : FinDist X, ∃ p : R → ℝ, e.support.card ≤ Fintype.card R + 1 ∧
      (∀ r, 0 ≤ e.expect (P.ineq r)) ∧ (∀ r, 0 ≤ p r) ∧
      ∀ i, P.lagrangian p Empty.elim i ≤ e.expect P.objective := by
  have h := (P.bal d.pmf).mpr ⟨d.property, hd⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ P.objective
    (Finset.univ_nonempty_iff.mpr (by
      obtain ⟨i, _⟩ := d.exists_pmf_pos
      exact ⟨i⟩))
  have upper : Supports P.rows mass P.objective 0 (fun _ ↦ P.objective a) := by
    refine (P.price _ _).mpr ⟨fun _ ↦ le_rfl, fun i ↦ ?_⟩
    simpa [lagrangian] using ha i (Finset.mem_univ _)
  obtain ⟨w, p, q, hw, hp, he⟩ := strong_mixed h
    ⟨_, fun _ hy ↦ weak_mixed hy upper⟩
  let b : FinDist X := ⟨w, ((P.bal w).mp hw).1⟩
  have hb : ∀ r, 0 ≤ b.expect (P.ineq r) := ((P.bal w).mp hw).2
  have heq : b.expect P.objective = q () := by
    rw [← P.payoff]
    simpa [dotProduct, b, FinDist.pmf] using he
  obtain ⟨e, _, hc, hg, hf⟩ := b.compress_moments P.ineq P.objective
  have bound := (P.price p (q ())).mp hp
  exact ⟨e, p, hc, fun r ↦ (hg r).symm ▸ hb r, bound.1,
    fun i ↦ (bound.2 i).trans (heq.ge.trans hf)⟩

/-- The greatest gain from relaxing all limits to expected limits is exactly
the least additive slack in a common price bound above the pure optimum. -/
theorem resource_menu_gap {x : X} (hx : x ∈ P.solutions) :
    ∃ δ : ℝ, IsGreatest {z | ∃ d : FinDist X, (∀ r, 0 ≤ d.expect (P.ineq r)) ∧
        z = d.expect P.objective - P.objective x} δ ∧
      IsLeast {ε | ∃ p : R → ℝ, (∀ r, 0 ≤ p r) ∧ ∀ i,
        P.lagrangian p Empty.elim i ≤ P.objective x + ε} δ := by
  classical
  have hd (r : R) : 0 ≤ (FinDist.pure x).expect (P.ineq r) := by
    rw [FinDist.expect_pure]
    exact ((P.mem_solutions_iff.mp hx).1.1 r)
  obtain ⟨e, p, _, he, hp, hv⟩ := P.sparse_resource_prices _ hd
  refine ⟨e.expect P.objective - P.objective x, ⟨⟨e, he, rfl⟩, ?_⟩, ⟨⟨p, hp, ?_⟩, ?_⟩⟩
  · rintro _ ⟨d, h, rfl⟩
    exact sub_le_sub (P.expect_le_resource_bound d h hp hv) le_rfl
  · rw [add_sub_cancel]
    exact hv
  · rintro ε ⟨q, hq, hb⟩
    exact sub_le_iff_le_add'.mpr (P.expect_le_resource_bound e he hq hb)

end Optimization.ConstrainedProgram

end MathEconLib
