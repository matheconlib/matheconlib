/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Performance difference: evidence for the hypotheses

Evidence companion to `MathEconLib.GameTheory.Strategic.StationaryEvaluation`
(the performance-difference identity of fork PR #165), following the
Claims/Evidence discipline of anthropics/crypto-notes note 000010
(CC0-1.0): statements live with the library; this file fixes, as proved
theorems, the variants that break when exactly one load-bearing hypothesis
is dropped.

The load-bearing hypotheses of the #165 results, and the variant that
isolates each:

* `β < 1` — at `β = 1` the transported residual series of the zero table in
  the reward-one one-state game is not summable, and the step operator has
  no fixed point at all: the identity and the value it prices do not exist
  (`evidence_beta_lt_one`).
* The pointwise residual bound `residual ≤ ε` in
  `value_le_add_tsum_of_residual_le` — a bound failing at exactly one state
  makes the state-dependent price false at that state
  (`evidence_residual_bound_tsum`).
* The constant residual bound `residual ≤ fun _ ↦ ε` in
  `value_le_add_const_of_residual_le` — a constant failing at exactly one
  state makes the uniform price false at that state
  (`evidence_residual_bound_const`).
* `residual ≤ 0` in `value_le_of_residual_nonpos` — a table whose residual
  is positive at exactly one state need not lie above the value
  (`evidence_residual_nonpos`).
* `residual = 0` in `eq_value_of_residual_eq_zero` — a table with nonzero
  residual is not the value (`evidence_residual_eq_zero`).

Every variant satisfies all remaining hypotheses of the result it targets:
same model, same discount (except in the `β` variant itself), same table
shape. The two models are the controls of
`MathEconLibTest.GameTheory.PerformanceDifference`: the absorbing two-state
game (`home`) and the reward-one one-state game (`stay`).
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.GameTheory NNReal Filter

namespace MathEconLibTest.GameTheory.PerformanceDifferenceEvidence

open StrategicGame.StationaryEvaluation

/-! ## Shared scaffolding: the two control models -/

private noncomputable def half : ℝ≥0 := ⟨1 / 2, by norm_num⟩

private lemma half_lt_one : half < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  change (1 / 2 : ℝ) < 1
  norm_num

private lemma half_coe : ((half : ℝ≥0) : ℝ) = 1 / 2 := rfl

/-- The absorbing two-state game: every state is a self-loop. -/
private noncomputable def home (s : Fin 2) (_ : Fin 1 → Unit) : FinDist (Fin 2) :=
  FinDist.pure s

private noncomputable def only (_ : Fin 2) (_ : Fin 1) : FinDist Unit :=
  FinDist.pure ()

private lemma row_home (w : Fin 2 → ℝ) (s : Fin 2) :
    (StrategicGame.mixedTransitionRow (I := Fin 1) (A := fun _ _ ↦ Unit) home only s).expect
      w = w s := by
  have hσ : only s = fun _ ↦ FinDist.pure () := rfl
  have hP : home s (fun _ ↦ ()) = FinDist.pure s := rfl
  rw [StrategicGame.mixedTransitionRow, hσ, FinDist.productD_pure,
    FinDist.finMixture_pure_left, hP, FinDist.expect_pure]

private lemma transport_home (w : Fin 2 → ℝ) (s : Fin 2) :
    transport (I := Fin 1) (A := fun _ _ ↦ Unit) home only w s = w s :=
  row_home w s

private lemma transport_home_iterate (w : Fin 2 → ℝ) (t : ℕ) :
    (transport (I := Fin 1) (A := fun _ _ ↦ Unit) home only)^[t] w = w := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext s
    exact transport_home w s

/-- With zero reward, one step in the absorbing game rescales by `β`. -/
private lemma step_home (w : Fin 2 → ℝ) (s : Fin 2) :
    StrategicGame.StationaryEvaluation.step (I := Fin 1) (A := fun _ _ ↦ Unit) home only
      (fun _ _ ↦ 0) half w s = (1 / 2 : ℝ) * w s := by
  simp only [StrategicGame.StationaryEvaluation.step, row_home, FinDist.expect_const,
    zero_add, half_coe]

private lemma residual_home (w : Fin 2 → ℝ) (s : Fin 2) :
    residual (I := Fin 1) (A := fun _ _ ↦ Unit) home only (fun _ _ ↦ 0) half w s =
      -(1 / 2 : ℝ) * w s := by
  change StrategicGame.StationaryEvaluation.step (I := Fin 1) (A := fun _ _ ↦ Unit) home
      only (fun _ _ ↦ 0) half w s - w s = _
  rw [step_home]
  ring

private lemma value_home_zero :
    StrategicGame.StationaryEvaluation.value (I := Fin 1) (A := fun _ _ ↦ Unit) home only
      (fun _ _ ↦ 0) half half_lt_one = fun _ ↦ 0 := by
  have h : StrategicGame.StationaryEvaluation.step (I := Fin 1) (A := fun _ _ ↦ Unit) home
      only (fun _ _ ↦ 0) half (fun _ ↦ 0) = fun _ ↦ 0 := by
    funext s
    simp only [StrategicGame.StationaryEvaluation.step, FinDist.expect_const,
      mul_zero, add_zero]
  exact (StrategicGame.StationaryEvaluation.eq_value_of_step_eq _ _ _ _ half_lt_one
    h).symm

/-- The transported series of a table `w` in the absorbing game at a state `s`:
every iterate is `w` itself, so the series is geometric in `w s`. -/
private lemma price_home (w : Fin 2 → ℝ) (s : Fin 2) :
    ∑' t, ((half : ℝ≥0) : ℝ) ^ t *
        (transport (I := Fin 1) (A := fun _ _ ↦ Unit) home only)^[t] w s =
      2 * w s := by
  have hterm : ∀ t : ℕ, ((half : ℝ≥0) : ℝ) ^ t *
      (transport (I := Fin 1) (A := fun _ _ ↦ Unit) home only)^[t] w s =
        (1 / 2 : ℝ) ^ t * w s := by
    intro t
    rw [transport_home_iterate, half_coe]
  rw [tsum_congr hterm, _root_.tsum_mul_right,
    (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).tsum_eq]
  norm_num

/-! ## Variant 1: dropping `β < 1` -/

/-- The reward-one one-state game. -/
private noncomputable def stay (_ : Unit) (_ : Fin 3 → Unit) : FinDist Unit :=
  FinDist.pure ()

private noncomputable def still (_ : Unit) (_ : Fin 3) : FinDist Unit :=
  FinDist.pure ()

private lemma step_unit (β : ℝ≥0) (w : Unit → ℝ) :
    StrategicGame.StationaryEvaluation.step (I := Fin 3) (A := fun _ _ ↦ Unit) stay still
      (fun _ _ ↦ 1) β w = fun _ ↦ 1 + (β : ℝ) * w () := by
  obtain ⟨x, hx⟩ : ∃ x, w = fun _ ↦ x := ⟨w (), funext fun ⟨⟩ ↦ rfl⟩
  rw [hx]
  funext s
  simp only [StrategicGame.StationaryEvaluation.step, FinDist.expect_const]

/-- **Evidence: `β < 1` is load-bearing.** At `β = 1`, in the reward-one
one-state game (the same game the controls evaluate at `β = 1/2`):

* the step operator has no fixed point — there is no value table; and
* the transported residual series of the zero table, whose sum at
  `β = 1/2` is the value `2`, has every term equal to `1` and so is not
  summable: the identity of `hasSum_value_sub` has no right-hand side.

So the convergence hypothesis cannot be dropped or weakened to `β ≤ 1`
in `hasSum_value_sub`, `value_sub_eq_tsum`, or any of their corollaries. -/
theorem evidence_beta_lt_one :
    (¬ ∃ v : Unit → ℝ,
      StrategicGame.StationaryEvaluation.step (I := Fin 3) (A := fun _ _ ↦ Unit) stay still
        (fun _ _ ↦ 1) 1 v = v) ∧
    (¬ Summable (fun t ↦ ((1 : ℝ≥0) : ℝ) ^ t *
      (transport (I := Fin 3) (A := fun _ _ ↦ Unit) stay still)^[t]
        (residual (I := Fin 3) (A := fun _ _ ↦ Unit) stay still (fun _ _ ↦ 1) 1
          (fun _ ↦ 0)) ())) := by
  have hres : residual (I := Fin 3) (A := fun _ _ ↦ Unit) stay still (fun _ _ ↦ 1) 1
      (fun _ ↦ 0) = fun _ ↦ 1 := by
    funext s
    change StrategicGame.StationaryEvaluation.step (I := Fin 3) (A := fun _ _ ↦ Unit) stay
        still (fun _ _ ↦ 1) 1 (fun _ ↦ 0) s - (0 : ℝ) = _
    rw [step_unit]
    simp
  have hterm : ∀ t : ℕ, ((1 : ℝ≥0) : ℝ) ^ t *
      (transport (I := Fin 3) (A := fun _ _ ↦ Unit) stay still)^[t]
        (residual (I := Fin 3) (A := fun _ _ ↦ Unit) stay still (fun _ _ ↦ 1) 1
          (fun _ ↦ 0)) () = 1 := by
    intro t
    rw [hres, transport_iterate_const]
    simp
  constructor
  · rintro ⟨v, hv⟩
    have h := congrFun hv ()
    rw [step_unit] at h
    simp only [Pi.zero_apply] at h
    simp at h
  · intro hf
    have h0 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 0) := by
      have h := hf.tendsto_atTop_zero
      simpa only [hterm] using h
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique h1 h0
    norm_num at h10

/-! ## Variant 2: dropping the pointwise residual bound (series form) -/

private def vtab : Fin 2 → ℝ := fun s ↦ if s = 0 then 2 else 1

/-- A cap that the residual of `vtab` satisfies at state `1` but not at
state `0` (where the residual is `-1 > -2`). -/
private noncomputable def eps' : Fin 2 → ℝ := fun s ↦ if s = 0 then -2 else -1 / 2

/-- **Evidence: the pointwise bound `residual ≤ ε` is load-bearing.** In the
absorbing game at `β = 1/2`, with `ε'` as above:

* the residual bound fails at exactly one state (`0`), and holds at `1`;
* the conclusion of `value_le_add_tsum_of_residual_le` is false at the
  failing state: the value `0` exceeds `vtab 0 + (transported ε' series) =
  2 + (-4) = -2`.

So the hypothesis cannot be relaxed to "the bound holds at the state being
priced's neighbours", nor to any single-state failure. -/
theorem evidence_residual_bound_tsum :
    (¬ residual (I := Fin 1) (A := fun _ _ ↦ Unit) home only (fun _ _ ↦ 0) half vtab ≤
      eps') ∧
    (residual (I := Fin 1) (A := fun _ _ ↦ Unit) home only (fun _ _ ↦ 0) half vtab 1 ≤
      eps' 1) ∧
    (¬ StrategicGame.StationaryEvaluation.value (I := Fin 1) (A := fun _ _ ↦ Unit) home
      only (fun _ _ ↦ 0) half half_lt_one 0 ≤
        vtab 0 + ∑' t, ((half : ℝ≥0) : ℝ) ^ t *
          (transport (I := Fin 1) (A := fun _ _ ↦ Unit) home only)^[t] eps' 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    have h0 := hle 0
    rw [residual_home] at h0
    norm_num [vtab, eps'] at h0
  · rw [residual_home]
    norm_num [vtab, eps']
  · intro hle
    rw [value_home_zero, price_home] at hle
    norm_num [vtab, eps'] at hle

/-! ## Variant 3: dropping the constant residual bound (uniform price) -/

/-- **Evidence: the constant bound `residual ≤ fun _ ↦ ε` is load-bearing.**
In the absorbing game at `β = 1/2`, the constant cap `ε = -3/4`:

* is satisfied by the residual of `vtab` at state `0` (`-1 ≤ -3/4`) and
  fails at exactly one state, `1` (where the residual is `-1/2 > -3/4`);
* the uniform-price conclusion of `value_le_add_const_of_residual_le`
  is false at the failing state: the value `0` exceeds
  `vtab 1 + (-3/4) / (1 - 1/2) = 1 - 3/2 = -1/2`.

So the uniform price cannot be quoted from a cap that holds only at some
states, even all but one. -/
theorem evidence_residual_bound_const :
    (residual (I := Fin 1) (A := fun _ _ ↦ Unit) home only (fun _ _ ↦ 0) half vtab 0 ≤
      -3 / 4) ∧
    (¬ residual (I := Fin 1) (A := fun _ _ ↦ Unit) home only (fun _ _ ↦ 0) half vtab ≤
      fun _ ↦ (-3 / 4 : ℝ)) ∧
    (¬ StrategicGame.StationaryEvaluation.value (I := Fin 1) (A := fun _ _ ↦ Unit) home
      only (fun _ _ ↦ 0) half half_lt_one 1 ≤
        vtab 1 + (-3 / 4 : ℝ) / (1 - ((half : ℝ≥0) : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [residual_home]
    norm_num [vtab]
  · intro hle
    have h1 := hle 1
    rw [residual_home] at h1
    norm_num [vtab] at h1
  · intro hle
    rw [value_home_zero, half_coe] at hle
    norm_num [vtab] at hle

/-! ## Variant 4: dropping `residual ≤ 0` -/

/-- A table whose residual in the absorbing game is positive at state `0`
only: `residual = (1/2, 0)`. -/
private def vneg : Fin 2 → ℝ := fun s ↦ if s = 0 then -1 else 0

/-- **Evidence: `residual ≤ 0` is load-bearing.** In the absorbing game at
`β = 1/2`:

* the residual of `vneg` is `≤ 0` at state `1` and positive at exactly one
  state, `0`;
* the conclusion of `value_le_of_residual_nonpos` fails at that state:
  the value is `0`, which is not `≤ vneg 0 = -1`.

So a table that one period of play raises at even a single state need not
lie above the value. -/
theorem evidence_residual_nonpos :
    (0 < residual (I := Fin 1) (A := fun _ _ ↦ Unit) home only (fun _ _ ↦ 0) half vneg 0) ∧
    (residual (I := Fin 1) (A := fun _ _ ↦ Unit) home only (fun _ _ ↦ 0) half vneg 1 ≤ 0) ∧
    (¬ StrategicGame.StationaryEvaluation.value (I := Fin 1) (A := fun _ _ ↦ Unit) home
      only (fun _ _ ↦ 0) half half_lt_one ≤ vneg) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [residual_home]
    norm_num [vneg]
  · rw [residual_home]
    norm_num [vneg]
  · intro hle
    have h0 := hle 0
    rw [value_home_zero] at h0
    norm_num [vneg] at h0

/-! ## Variant 5: dropping `residual = 0` -/

/-- **Evidence: `residual = 0` is load-bearing.** In the absorbing game at
`β = 1/2`, the table `vtab` has residual `-1` at state `0` — nonzero — and
is not the value (the value is `0`, while `vtab 0 = 2`). So the exact
evaluation of `eq_value_of_residual_eq_zero` cannot be extended to tables
whose residual merely stays small or nonpositive: any nonzero residual
moves the table off the value, by exactly the transported series of the
identity. -/
theorem evidence_residual_eq_zero :
    (residual (I := Fin 1) (A := fun _ _ ↦ Unit) home only (fun _ _ ↦ 0) half vtab ≠ 0) ∧
    (vtab ≠ StrategicGame.StationaryEvaluation.value (I := Fin 1) (A := fun _ _ ↦ Unit)
      home only (fun _ _ ↦ 0) half half_lt_one) := by
  constructor
  · intro h
    have h0 := congrFun h 0
    rw [residual_home] at h0
    norm_num [vtab] at h0
  · intro h
    have h0 := congrFun h 0
    rw [value_home_zero] at h0
    norm_num [vtab] at h0

-- Audit the dependencies of the evidence declarations in CI.
#print axioms evidence_beta_lt_one
#print axioms evidence_residual_bound_tsum
#print axioms evidence_residual_bound_const
#print axioms evidence_residual_nonpos
#print axioms evidence_residual_eq_zero

end MathEconLibTest.GameTheory.PerformanceDifferenceEvidence
