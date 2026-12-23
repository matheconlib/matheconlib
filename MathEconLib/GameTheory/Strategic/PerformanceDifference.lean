/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.StationaryEvaluation
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith

/-!
# The exact performance difference of a stationary profile

`StationaryEvaluation` prices a trial table `v` by its worst-case one-step residual:
`value_le_add_of_step_le` charges the uniform price `ε / (1 - β)`. This file proves the
exact identity behind that bound (state-dependent refinement suggested by Sven Benson).
The one-step residual of `v` under its own profile, transported along the profile's own
transition row and discounted, sums to the whole performance difference:

`value - v = ∑' t, β^t • (transport^[t] (step v - v))`.

So a pointwise residual bound `ε` prices each state by the discounted transport of `ε`
itself. This price is never larger than `ε_max / (1 - β)`; it is strictly smaller at a
start that visits a below-maximum cap with positive discounted probability. A nonconstant
cap alone does not imply strictness at every start. A constant `ε` recovers the uniform price.

This is policy evaluation only. It does not assert existence of an equilibrium or
anything about history-dependent strategies, and it is not part of a uniform-equilibrium
proof.

## Main declarations

* `residual`: the one-step residual `step v - v` of a candidate table.
* `transport`: one application of the induced transition row to a table.
* `hasSum_value_sub`: the exact performance-difference identity.
* `value_le_add_tsum_of_residual_le`: the state-dependent price of a residual bound.
* `value_le_add_const_of_residual_le`: the uniform price, recovered at constant `ε`.
-/

@[expose] public noncomputable section

open MathEconLib.Probability NNReal Filter

namespace MathEconLib.GameTheory.StrategicGame.StationaryEvaluation

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type*} [∀ s i, Fintype (A s i)]

/-- One application of the transition row induced by `σ` to a continuation table. -/
def transport (P : ∀ s, (∀ i, A s i) → FinDist S) (σ : ∀ s, FiniteMixedStrategy (A s))
    (w : S → ℝ) (s : S) : ℝ :=
  (mixedTransitionRow P σ s).expect w

/-- The one-step residual of a candidate table `v` under its own profile's step operator:
what one period of play gains over `v`, before discounting the transported remainder. -/
def residual (P : ∀ s, (∀ i, A s i) → FinDist S) (σ : ∀ s, FiniteMixedStrategy (A s))
    (r : ∀ s, (∀ i, A s i) → ℝ) (β : ℝ≥0) (v : S → ℝ) : S → ℝ :=
  step P σ r β v - v

variable (P : ∀ s, (∀ i, A s i) → FinDist S) (σ : ∀ s, FiniteMixedStrategy (A s))
variable (r : ∀ s, (∀ i, A s i) → ℝ) (β : ℝ≥0)

theorem transport_sub_apply (w v : S → ℝ) (s : S) :
    transport P σ (w - v) s = transport P σ w s - transport P σ v s := by
  rw [transport, transport, transport, Pi.sub_def, FinDist.expect_sub]

theorem transport_smul_apply (c : ℝ) (w : S → ℝ) (s : S) :
    transport P σ (c • w) s = c * transport P σ w s := by
  rw [transport, transport, FinDist.expect_smul, smul_eq_mul]

theorem transport_const_apply (c : ℝ) (s : S) :
    transport P σ (fun _ ↦ c) s = c :=
  FinDist.expect_const _ _

theorem transport_mono_apply {w u : S → ℝ} (h : w ≤ u) (s : S) :
    transport P σ w s ≤ transport P σ u s :=
  FinDist.expect_mono _ _ _ h

/-- A transition row is nonexpansive in the sup norm. -/
theorem abs_transport_apply_le (w : S → ℝ) (s : S) :
    |transport P σ w s| ≤ ‖w‖ := by
  have h := FinDist.abs_expect_sub_le_of_forall (mixedTransitionRow P σ s) w (fun _ ↦ 0)
    (C := ‖w‖) (fun a ↦ by simpa using norm_le_pi_norm w a)
  simpa [transport, FinDist.expect_const] using h

/-- A transition row is nonexpansive in the sup norm, as a statement about tables. -/
theorem norm_transport_le (w : S → ℝ) : ‖transport P σ w‖ ≤ ‖w‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
  intro s
  rw [Real.norm_eq_abs]
  exact abs_transport_apply_le P σ w s

theorem norm_transport_iterate_le (n : ℕ) (w : S → ℝ) :
    ‖(transport P σ)^[n] w‖ ≤ ‖w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (norm_transport_le P σ _).trans ih

theorem abs_transport_iterate_apply_le (n : ℕ) (w : S → ℝ) (s : S) :
    |(transport P σ)^[n] w s| ≤ ‖w‖ :=
  le_trans (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ s)
    (norm_transport_iterate_le P σ n w)

/-- One period of play separates: the reward cancels and the continuation difference is
transported once and discounted. -/
theorem step_sub_apply (w v : S → ℝ) (s : S) :
    step P σ r β w s - step P σ r β v s = (β : ℝ) * transport P σ (w - v) s := by
  rw [transport_sub_apply]
  simp only [step, transport]
  ring

/-- Iterating one period of play transports the initial table difference `n` times,
discounted by `β ^ n`. -/
theorem iterate_step_sub_apply (n : ℕ) (w v : S → ℝ) (s : S) :
    (step P σ r β)^[n] w s - (step P σ r β)^[n] v s =
      (β : ℝ) ^ n * (transport P σ)^[n] (w - v) s := by
  induction n generalizing w v s with
  | zero => simp
  | succ n ih =>
    have hfun : (step P σ r β)^[n] w - (step P σ r β)^[n] v =
        (β : ℝ) ^ n • (transport P σ)^[n] (w - v) := by
      funext t
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact ih w v t
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', step_sub_apply, hfun, transport_smul_apply,
      pow_succ]
    ring

/-- The first `n` transported residual terms telescope to the `n`-fold iterate gap. -/
theorem sum_range_residual (n : ℕ) (v : S → ℝ) (s : S) :
    ∑ t ∈ Finset.range n, (β : ℝ) ^ t * (transport P σ)^[t] (residual P σ r β v) s =
      (step P σ r β)^[n] v s - v s := by
  have term : ∀ t : ℕ, (β : ℝ) ^ t * (transport P σ)^[t] (residual P σ r β v) s =
      (step P σ r β)^[t + 1] v s - (step P σ r β)^[t] v s := by
    intro t
    have h := iterate_step_sub_apply P σ r β t (step P σ r β v) v s
    rw [← Function.iterate_succ_apply] at h
    rw [show residual P σ r β v = step P σ r β v - v from rfl, ← h]
  have htele := Finset.sum_range_sub (fun t ↦ (step P σ r β)^[t] v s) n
  rw [Finset.sum_congr rfl (fun t _ ↦ term t)]
  exact htele

theorem summable_transport_series (hβ : β < 1) (w : S → ℝ) (s : S) :
    Summable (fun t ↦ (β : ℝ) ^ t * (transport P σ)^[t] w s) := by
  refine Summable.of_norm_bounded (g := fun t ↦ ‖w‖ * (β : ℝ) ^ t) ?_ ?_
  · exact (summable_geometric_of_lt_one (NNReal.coe_nonneg β)
      (by exact_mod_cast hβ)).mul_left ‖w‖
  · intro t
    have h1 : ‖(β : ℝ) ^ t * (transport P σ)^[t] w s‖ =
        (β : ℝ) ^ t * |(transport P σ)^[t] w s| := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (NNReal.coe_nonneg β)]
    rw [h1]
    exact (mul_le_mul_of_nonneg_left
      (abs_transport_iterate_apply_le P σ t w s)
      (pow_nonneg (NNReal.coe_nonneg β) t)).trans_eq (mul_comm _ _)

theorem tendsto_step_iterate_apply (hβ : β < 1) (v : S → ℝ) (s : S) :
    Tendsto (fun n ↦ (step P σ r β)^[n] v s) atTop (nhds (value P σ r β hβ s)) := by
  have ht := (step_contractingWith P σ r β hβ).tendsto_iterate_fixedPoint v
  have h0 : Tendsto (fun n ↦ dist ((step P σ r β)^[n] v) (value P σ r β hβ))
      atTop (nhds 0) := tendsto_iff_dist_tendsto_zero.mp ht
  have hle : ∀ n, ‖(step P σ r β)^[n] v s - value P σ r β hβ s‖ ≤
      dist ((step P σ r β)^[n] v) (value P σ r β hβ) := by
    intro n
    rw [dist_eq_norm, ← Pi.sub_apply]
    exact norm_le_pi_norm _ s
  have hsub := squeeze_zero_norm hle h0
  have hadd := hsub.add_const (value P σ r β hβ s)
  simpa only [sub_add_cancel, zero_add] using hadd

/-- **The exact performance-difference identity.** The gap between the value of a
stationary profile and a candidate table is the discounted residual of the table,
transported along the profile's own transitions and summed over all periods. -/
theorem hasSum_value_sub (hβ : β < 1) (v : S → ℝ) (s : S) :
    HasSum (fun t ↦ (β : ℝ) ^ t * (transport P σ)^[t] (residual P σ r β v) s)
      (value P σ r β hβ s - v s) := by
  apply (Summable.hasSum_iff_tendsto_nat
    (summable_transport_series P σ β hβ (residual P σ r β v) s)).mpr
  have hsum : (fun n ↦ ∑ t ∈ Finset.range n,
      (β : ℝ) ^ t * (transport P σ)^[t] (residual P σ r β v) s) =
      (fun n ↦ (step P σ r β)^[n] v s - v s) :=
    funext fun n ↦ sum_range_residual P σ r β n v s
  rw [hsum]
  exact (tendsto_step_iterate_apply P σ r β hβ v s).sub_const (v s)

/-- The performance difference as a `tsum`: `value - v` is the transported residual
series. -/
theorem value_sub_eq_tsum (hβ : β < 1) (v : S → ℝ) (s : S) :
    value P σ r β hβ s - v s =
      ∑' t, (β : ℝ) ^ t * (transport P σ)^[t] (residual P σ r β v) s :=
  (hasSum_value_sub P σ r β hβ v s).tsum_eq.symm

theorem transport_iterate_mono_apply {w u : S → ℝ} (h : w ≤ u) (n : ℕ) (s : S) :
    (transport P σ)^[n] w s ≤ (transport P σ)^[n] u s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact transport_mono_apply P σ (fun t ↦ ih t) s

/-- **State-dependent price.** If the residual of `v` is bounded pointwise by a table
`ε`, the value exceeds `v` at each state by at most the discounted transport of `ε`
itself — state by state, not by the worst state everywhere. -/
theorem value_le_add_tsum_of_residual_le (hβ : β < 1) {v ε : S → ℝ}
    (h : residual P σ r β v ≤ ε) (s : S) :
    value P σ r β hβ s ≤
      v s + ∑' t, (β : ℝ) ^ t * (transport P σ)^[t] ε s := by
  have hle : ∑' t, (β : ℝ) ^ t * (transport P σ)^[t] (residual P σ r β v) s ≤
      ∑' t, (β : ℝ) ^ t * (transport P σ)^[t] ε s :=
    Summable.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left
      (transport_iterate_mono_apply P σ h t s) (pow_nonneg (NNReal.coe_nonneg β) t))
      (summable_transport_series P σ β hβ (residual P σ r β v) s)
      (summable_transport_series P σ β hβ ε s)
  rw [← value_sub_eq_tsum P σ r β hβ v s] at hle
  linarith

/-- The mirror bound: a pointwise lower bound on the residual prices the value from
below by its own transported series. -/
theorem value_ge_add_tsum_of_le_residual (hβ : β < 1) {v ε : S → ℝ}
    (h : ε ≤ residual P σ r β v) (s : S) :
    v s + ∑' t, (β : ℝ) ^ t * (transport P σ)^[t] ε s ≤ value P σ r β hβ s := by
  have hle : ∑' t, (β : ℝ) ^ t * (transport P σ)^[t] ε s ≤
      ∑' t, (β : ℝ) ^ t * (transport P σ)^[t] (residual P σ r β v) s :=
    Summable.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left
      (transport_iterate_mono_apply P σ h t s) (pow_nonneg (NNReal.coe_nonneg β) t))
      (summable_transport_series P σ β hβ ε s)
      (summable_transport_series P σ β hβ (residual P σ r β v) s)
  rw [← value_sub_eq_tsum P σ r β hβ v s] at hle
  linarith

theorem transport_iterate_const (c : ℝ) (n : ℕ) :
    (transport P σ)^[n] (fun _ ↦ c) = (fun _ ↦ c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext s
    exact transport_const_apply P σ c s

/-- **The uniform price, recovered.** At a constant residual bound `ε`, the transported
series collapses to `ε / (1 - β)`: the state-dependent price of
`value_le_add_tsum_of_residual_le` specializes to the uniform bound shape of
`value_le_add_of_step_le`. -/
theorem value_le_add_const_of_residual_le (hβ : β < 1) {v : S → ℝ} {ε : ℝ}
    (h : residual P σ r β v ≤ fun _ ↦ ε) (s : S) :
    value P σ r β hβ s ≤ v s + ε / (1 - (β : ℝ)) := by
  have hβ' : (β : ℝ) < 1 := by exact_mod_cast hβ
  have htsum : ∑' t, (β : ℝ) ^ t * (transport P σ)^[t] (fun _ ↦ ε) s = ε / (1 - (β : ℝ)) := by
    have hterm : ∀ t : ℕ, (β : ℝ) ^ t * (transport P σ)^[t] (fun _ ↦ ε) s =
        (β : ℝ) ^ t * ε := by
      intro t
      rw [transport_iterate_const]
    rw [tsum_congr hterm]
    have hg : HasSum (fun t ↦ (β : ℝ) ^ t) (1 - (β : ℝ))⁻¹ :=
      hasSum_geometric_of_lt_one (NNReal.coe_nonneg β) hβ'
    have hmul := (hg.mul_right ε).tsum_eq
    rw [hmul, div_eq_mul_inv, mul_comm]
  have := value_le_add_tsum_of_residual_le P σ r β hβ h s
  rwa [htsum] at this

/-- A table that one period of play cannot raise, priced by its own residual, lies above
the value. -/
theorem value_le_of_residual_nonpos (hβ : β < 1) {v : S → ℝ}
    (h : residual P σ r β v ≤ 0) : value P σ r β hβ ≤ v := by
  intro s
  have h' : residual P σ r β v ≤ fun _ ↦ (0 : ℝ) := h
  have := value_le_add_const_of_residual_le P σ r β hβ (ε := 0) h' s
  simpa using this

/-- A table with zero residual is the value: exact evaluation. -/
theorem eq_value_of_residual_eq_zero (hβ : β < 1) {v : S → ℝ}
    (h : residual P σ r β v = 0) : v = value P σ r β hβ := by
  have hv : step P σ r β v = v := by
    have h0 : step P σ r β v - v = 0 := h
    exact sub_eq_zero.mp h0
  exact eq_value_of_step_eq P σ r β hβ hv

end MathEconLib.GameTheory.StrategicGame.StationaryEvaluation
