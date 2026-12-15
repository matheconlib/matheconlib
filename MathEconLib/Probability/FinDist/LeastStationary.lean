/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.Probability.FinDist.MonotoneTransition
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Least stationary laws of finite monotone transitions

For a stochastically increasing transition on a finite linear order, the laws obtained by
iterating from the least state converge to the least stationary law in stochastic order.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] [LinearOrder α]

private theorem pmf_eq_cdf_sub (d : FinDist α) (a : α) :
    d.pmf a = d.probEvent (Iic a) - ∑ b ∈ Finset.univ.filter (· < a), d.pmf b := by
  have hfilter : Finset.univ.filter (fun b : α ↦ b ∈ Iic a) =
      insert a (Finset.univ.filter (· < a)) := by
    ext b
    simp [le_iff_eq_or_lt]
  rw [probEvent_eq_sum_filter, hfilter, Finset.sum_insert (by simp)]
  exact (add_sub_cancel_right _ _).symm

private theorem exists_coordinate_limits_of_cdf (d : ℕ → FinDist α)
    (h : ∀ a, ∃ x : ℝ, Tendsto (fun n ↦ (d n).probEvent (Iic a)) atTop (𝓝 x)) :
    ∃ μ : FinDist α, ∀ a, Tendsto (fun n ↦ (d n).pmf a) atTop (𝓝 (μ.pmf a)) := by
  classical
  have hmass (a : α) : ∃ x : ℝ, Tendsto (fun n ↦ (d n).pmf a) atTop (𝓝 x) := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      obtain ⟨c, hc⟩ := h a
      let m (b : α) : ℝ :=
        if hb : ∃ x : ℝ, Tendsto (fun n ↦ (d n).pmf b) atTop (𝓝 x) then hb.choose else 0
      have hm (b : α) (hb : b < a) :
          Tendsto (fun n ↦ (d n).pmf b) atTop (𝓝 (m b)) := by
        simpa only [m, dite_eq_left (ih b hb)] using (ih b hb).choose_spec
      have hsum := tendsto_finsetSum (Finset.univ.filter (· < a)) fun b hb ↦
        hm b (Finset.mem_filter.mp hb).2
      refine ⟨c - ∑ b ∈ Finset.univ.filter (· < a), m b, ?_⟩
      simpa only [← pmf_eq_cdf_sub] using hc.sub hsum
  choose mass hmass using hmass
  have hnonneg (a : α) : 0 ≤ mass a := ge_of_tendsto' (hmass a) fun n ↦ (d n).nonneg a
  have hone : ∑ a, mass a = 1 := by
    have hsum := tendsto_finsetSum Finset.univ fun a _ ↦ hmass a
    have hone : Tendsto (fun n ↦ ∑ a, (d n).pmf a) atTop (𝓝 1) := by
      simp only [sum_one, tendsto_const_nhds]
    exact tendsto_nhds_unique hsum hone
  exact ⟨⟨mass, hnonneg, hone⟩, hmass⟩

variable [MeasurableSpace α] [MeasurableSingletonClass α]

private theorem pure_least_stochasticLE (a₀ : α) (h₀ : ∀ a, a₀ ≤ a) (d : FinDist α) :
    StochasticLE (pure a₀).toMeasure d.toMeasure := by
  rw [stochasticLE_toMeasure_iff_expect_le]
  intro u hu
  rw [expect_pure, ← expect_const d (u a₀)]
  exact d.expect_mono _ _ fun a ↦ hu (h₀ a)

/-- Iterating a stochastically increasing transition from the least state converges to a
stationary law that is stochastically below every stationary law. -/
theorem exists_least_stationary_finMixture (a₀ : α) (h₀ : ∀ a, a₀ ≤ a)
    (P : α → FinDist α)
    (hP : ∀ i j, i ≤ j → StochasticLE (P i).toMeasure (P j).toMeasure) :
    ∃ μ : FinDist α,
      Tendsto (fun n ↦ ((fun d : FinDist α ↦ finMixture d P)^[n]) (pure a₀)) atTop (𝓝 μ) ∧
      finMixture μ P = μ ∧
      ∀ ν : FinDist α, finMixture ν P = ν → StochasticLE μ.toMeasure ν.toMeasure := by
  classical
  let step (d : FinDist α) := finMixture d P
  let orbit (n : ℕ) := (step^[n]) (pure a₀)
  have hstep (n : ℕ) : orbit (n + 1) = step (orbit n) :=
    Function.iterate_succ_apply' step n (pure a₀)
  have hord (n : ℕ) : StochasticLE (orbit n).toMeasure (orbit (n + 1)).toMeasure := by
    have hbase := pure_least_stochasticLE a₀ h₀ (step (pure a₀))
    simpa only [orbit, Function.iterate_succ_apply] using
      stochasticLE_toMeasure_iterate_finMixture hbase P hP n
  have hcdf (a : α) : ∃ x : ℝ, Tendsto (fun n ↦ (orbit n).probEvent (Iic a)) atTop (𝓝 x) := by
    have ha : Antitone (fun n ↦ (orbit n).probEvent (Iic a)) :=
      antitone_nat_of_succ_le fun n ↦ stochasticLE_toMeasure_iff_probEvent_Iic_le.1 (hord n) a
    have hb : BddBelow (range (fun n ↦ (orbit n).probEvent (Iic a))) :=
      ⟨0, fun x ⟨n, hn⟩ ↦ hn ▸ (orbit n).probEvent_nonneg (Iic a)⟩
    exact ⟨_, tendsto_atTop_ciInf ha hb⟩
  obtain ⟨μ, hμ⟩ := exists_coordinate_limits_of_cdf orbit hcdf
  refine ⟨μ, tendsto_subtype_rng.2 (tendsto_pi_nhds.2 hμ), ?_, ?_⟩
  · apply FinDist.ext
    intro a
    have hmul := tendsto_finsetSum Finset.univ fun b _ ↦ (hμ b).mul_const ((P b).pmf a)
    have hleft : Tendsto (fun n ↦ (orbit (n + 1)).pmf a) atTop (𝓝 ((step μ).pmf a)) := by
      simpa only [hstep, step, finMixture_pmf] using hmul
    exact tendsto_nhds_unique hleft ((hμ a).comp (tendsto_add_atTop_nat 1))
  · intro ν hν
    have hfixed (n : ℕ) : (step^[n]) ν = ν := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, show step ν = ν from hν]
    have hbound (n : ℕ) : StochasticLE (orbit n).toMeasure ν.toMeasure := by
      have h := stochasticLE_toMeasure_iterate_finMixture (pure_least_stochasticLE a₀ h₀ ν) P hP n
      change StochasticLE (orbit n).toMeasure ((step^[n]) ν).toMeasure at h
      simpa only [hfixed n] using h
    apply stochasticLE_toMeasure_iff_probEvent_Iic_le.2
    intro a
    have hlim : Tendsto (fun n ↦ (orbit n).probEvent (Iic a)) atTop (𝓝 (μ.probEvent (Iic a))) :=
      tendsto_finsetSum (Finset.univ.filter (fun b : α ↦ b ∈ Iic a)) fun b _ ↦ hμ b
    exact ge_of_tendsto' hlim fun n ↦ stochasticLE_toMeasure_iff_probEvent_Iic_le.1 (hbound n) a

end MathEconLib.Probability.FinDist
