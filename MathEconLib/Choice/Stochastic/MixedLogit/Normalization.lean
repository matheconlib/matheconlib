/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.MixedLogit.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field

/-!
# Utility normalization

Exponential normalization identifies utilities modulo additive constants with
strictly positive simplex vectors. Choosing any outside option fixes the
constant by setting its utility to zero. Face preservation then lifts a unique
simplex inverse at a positive target to a unique normalized utility inverse.
-/

@[expose] public section

namespace MathEconLib.Choice.Stochastic.MixedLogit

open BigOperators

variable {J : Type*} [Fintype J]

/-- Exponential attractiveness normalized to sum to one. -/
noncomputable def attraction (u : J → ℝ) (j : J) : ℝ :=
  Real.exp (u j) / ∑ k, Real.exp (u k)

/-- Utility relative to an arbitrary outside option. -/
noncomputable def logOdds (o : J) (x : J → ℝ) (j : J) : ℝ :=
  Real.log (x j) - Real.log (x o)

theorem exp_sum_pos [Nonempty J] (u : J → ℝ) :
    0 < ∑ k, Real.exp (u k) := by
  exact Finset.sum_pos (fun k _ => Real.exp_pos (u k)) Finset.univ_nonempty

theorem attraction_pos [Nonempty J] (u : J → ℝ) (j : J) :
    0 < attraction u j :=
  div_pos (Real.exp_pos (u j)) (exp_sum_pos u)

theorem attraction_mem_simplex [Nonempty J] (u : J → ℝ) :
    attraction u ∈ simplex J := by
  constructor
  · exact fun j => (attraction_pos u j).le
  · simp only [attraction, ← Finset.sum_div]
    exact div_self (ne_of_gt (exp_sum_pos u))

omit [Fintype J] in
@[simp] theorem logOdds_self (o : J) (x : J → ℝ) : logOdds o x o = 0 := by
  simp [logOdds]

omit [Fintype J] in
/-- The exponential ratio identity used in Gibbs and logit formulas. -/
theorem exp_logOdds (o : J) (x : J → ℝ) (hx : ∀ j, 0 < x j) (j : J) :
    Real.exp (logOdds o x j) = x j / x o := by
  rw [logOdds, Real.exp_sub, Real.exp_log (hx j), Real.exp_log (hx o)]

theorem attraction_logOdds (o : J) (x : J → ℝ)
    (hx : x ∈ simplex J) (hpos : ∀ j, 0 < x j) :
    attraction (logOdds o x) = x := by
  funext j
  simp only [attraction, exp_logOdds o x hpos, ← Finset.sum_div, hx.2]
  field_simp [ne_of_gt (hpos o)]

/-- Normalization recovers utilities up to their outside-option value. -/
theorem logOdds_attraction (o : J) (u : J → ℝ) :
    logOdds o (attraction u) = fun j => u j - u o := by
  let : Nonempty J := ⟨o⟩
  funext j
  simp only [logOdds, attraction,
    Real.log_div (Real.exp_ne_zero _) (ne_of_gt (exp_sum_pos u)), Real.log_exp]
  ring

theorem logOdds_attraction_of_normalized (o : J) (u : J → ℝ) (hu : u o = 0) :
    logOdds o (attraction u) = u := by
  rw [logOdds_attraction]
  simp [hu]

/-- Exponential normalization is continuous on the entire utility space. -/
theorem attraction_continuous [Nonempty J] : Continuous (attraction (J := J)) := by
  apply continuous_pi
  intro j
  apply Continuous.div
  · exact Real.continuous_exp.comp (continuous_apply j)
  · fun_prop
  · exact fun u => ne_of_gt (exp_sum_pos u)

omit [Fintype J] in
/-- Relative log utilities are continuous wherever all coordinates are positive. -/
theorem logOdds_continuousOn (o : J) :
    ContinuousOn (logOdds o) {x : J → ℝ | ∀ j, 0 < x j} := by
  apply continuousOn_pi.2
  intro j
  have hlog (k : J) : ContinuousOn (fun x : J → ℝ => Real.log (x k))
      {x : J → ℝ | ∀ i, 0 < x i} :=
    (continuous_apply k).continuousOn.log (fun x hx => ne_of_gt (hx k))
  exact (hlog j).sub (hlog o)

/-- A positive target and preservation of faces force every preimage to be positive. -/
theorem preimage_pos (F : (J → ℝ) → J → ℝ) (s x : J → ℝ)
    (hs : ∀ j, 0 < s j) (hF : ShareSystem F) (hx : x ∈ simplex J)
    (hxs : F x = s) : ∀ j, 0 < x j := by
  intro j
  apply lt_of_le_of_ne (hx.1 j)
  intro heq
  have hz := hF.face x hx j heq.symm
  rw [hxs] at hz
  exact (ne_of_gt (hs j)) hz

/-- A unique simplex inverse at a positive target gives a unique normalized utility inverse. -/
theorem lift_inverse (o : J) (F : (J → ℝ) → J → ℝ) (s : J → ℝ)
    (hs : ∀ j, 0 < s j) (hF : ShareSystem F)
    (h : ∃! x, x ∈ simplex J ∧ F x = s) :
    ∃! u, u o = 0 ∧ F (attraction u) = s := by
  let : Nonempty J := ⟨o⟩
  obtain ⟨x, ⟨hx, hxs⟩, huniq⟩ := h
  have hpos := preimage_pos F s x hs hF hx hxs
  refine ⟨logOdds o x, ⟨logOdds_self o x, ?_⟩, ?_⟩
  · rw [attraction_logOdds o x hx hpos]
    exact hxs
  · intro u hu
    have hattr : attraction u = x := huniq (attraction u) ⟨attraction_mem_simplex u, hu.2⟩
    rw [← hattr, logOdds_attraction_of_normalized o u hu.1]

end MathEconLib.Choice.Stochastic.MixedLogit
