/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Strictly positive price mixtures

A strict aggregate budget bound permits an interior finite mixture preserving
both each column's mass and its prescribed first moment.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.DemandInversion

open scoped BigOperators Topology
open Filter

variable {K : Type*} [Fintype K] [Nonempty K]

/-- Interiorize the diagonal mixture while preserving masses and first moments. -/
theorem price_interior (s u : K → ℝ) (B : ℝ)
    (hs : ∀ k, 0 < s k) (hu : ∀ k, 0 < u k ∧ u k < 1)
    (hg : (∑ k, s k / u k) < B) :
    ∃ (z : K → ℝ) (x : K → K → ℝ),
      (∀ i, 0 < z i ∧ z i < 1) ∧ (∀ i k, 0 < x i k) ∧
      (∀ k, ∑ i, x i k = s k) ∧
      (∀ k, ∑ i, x i k * z i = s k * u k) ∧
      (∑ i, ∑ k, x i k / z i) < B := by
  classical
  let n : ℝ := Fintype.card K
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hn0 : n ≠ 0 := ne_of_gt hn
  let m : ℝ := (∑ i, u i) / n
  let z : ℝ → K → ℝ := fun e i ↦ (u i - e * m) / (1 - e)
  let x : ℝ → K → K → ℝ := fun e i k ↦
    s k * ((if i = k then 1 - e else 0) + e / n)
  have hz0 (i : K) : z 0 i = u i := by simp [z]
  have hx0 (i k : K) : x 0 i k = if i = k then s k else 0 := by
    by_cases h : i = k <;> simp [x, h]
  have hzc (i : K) : ContinuousAt (fun e ↦ z e i) 0 := by
    dsimp [z]
    fun_prop (disch := norm_num)
  have hxc (i k : K) : ContinuousAt (fun e ↦ x e i k) 0 := by
    dsimp [x]
    split_ifs <;> fun_prop
  have hcost : ContinuousAt (fun e ↦ ∑ i, ∑ k, x e i k / z e i) 0 := by
    apply tendsto_finsetSum
    intro i hi
    apply tendsto_finsetSum
    intro k hk
    exact (hxc i k).div (hzc i) (by rw [hz0]; exact ne_of_gt (hu i).1)
  have hcost0 : (∑ i, ∑ k, x 0 i k / z 0 i) < B := by
    simpa only [hx0, hz0, ite_div, zero_div, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hg
  have hev : ∀ᶠ e in 𝓝 (0 : ℝ),
      (∀ i, 0 < z e i ∧ z e i < 1) ∧
      (∑ i, ∑ k, x e i k / z e i) < B ∧ e < 1 := by
    have hzv : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i, 0 < z e i ∧ z e i < 1 := by
      apply Filter.eventually_all.mpr
      intro i
      exact ((hzc i).eventually (eventually_gt_nhds (by simpa [hz0] using (hu i).1))).and
        ((hzc i).eventually (eventually_lt_nhds (by simpa [hz0] using (hu i).2)))
    exact hzv.and ((hcost.eventually (eventually_lt_nhds hcost0)).and
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)))
  have hev' : ∀ᶠ e in 𝓝[Set.Ioi (0 : ℝ)] 0,
      (∀ i, 0 < z e i ∧ z e i < 1) ∧
      (∑ i, ∑ k, x e i k / z e i) < B ∧ e < 1 :=
    hev.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ e in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e, he, hegood⟩ := (hpos.and hev').exists
  have he1 : 1 - e ≠ 0 := ne_of_gt (sub_pos.mpr hegood.2.2)
  have hsumz : (∑ i, z e i) = n * m := by
    simp only [z, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    change ((∑ i, u i) - n * (e * m)) / (1 - e) = n * m
    have hnm : n * m = ∑ i, u i := by dsimp [m]; field_simp
    rw [div_eq_iff he1]
    rw [← hnm]
    ring
  refine ⟨z e, x e, hegood.1, ?_, ?_, ?_, hegood.2.1⟩
  · intro i k
    apply mul_pos (hs k)
    apply add_pos_of_nonneg_of_pos
    · split_ifs <;> linarith [hegood.2.2]
    · exact div_pos he hn
  · intro k
    simp only [x, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    change s k * (1 - e + n * (e / n)) = s k
    field_simp
    ring
  · intro k
    simp only [x, mul_assoc, add_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum, hsumz]
    change s k * ((1 - e) * ((u k - e * m) / (1 - e)) + e / n * (n * m)) = s k * u k
    field_simp
    ring

end MathEconLib.Examples.Econometrics.DemandInversion
