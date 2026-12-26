/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import MathEconLibTest.GameTheory.Stochastic.Strategies


/-!
# Dates, expected rewards and evaluations

If the owner starts the machine at date `k`, it pays zero up to and including date `k` and one
afterwards. This checks the date convention and the order of transitions and rewards.

A second machine starts only half the time when its owner tries. If the owner tries with
probability one half, the expected reward at date one is one quarter, which checks the expectations
over actions and over transitions together.

If the owner starts the first machine with probability `p`, it pays nothing at once and `p` in
expectation one stage later.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory MathEconLib.GameTheory.Stochastic

namespace MathEconLibTest.GameTheory.Stochastic

universe u v w

/-! ### Signature pins -/

example (x : ℕ → ℝ) (n : ℕ) : average x n = (∑ t ∈ Finset.range n, x t) / n := rfl

example (x : ℕ → ℝ) (l : ℝ) : discounted x l = ∑' t : ℕ, l * (1 - l) ^ t * x t := rfl

section Pins

variable {I : Type u} {S : Type v} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type w} [∀ s i, Fintype (A s i)]
variable (G : Game A) (σ : Profile A) (i : I)

/-- The reward at date zero is the expected payoff of the mixed profile in the stage game. -/
example (h : History A) (s : S) :
    G.stage σ i 0 h s = (G.stageGame s).finiteExpectedPayoff i (fun j ↦ σ j h s) := rfl

example (t : ℕ) (h : History A) (s : S) :
    G.stage σ i (t + 1) h s = (jointLaw σ h s).expect fun a ↦
      (G.transition s a).expect fun s' ↦ G.stage σ i t (⟨s, a⟩ :: h) s' := rfl

example (s : S) (t : ℕ) : G.stream s σ i t = G.stage σ i t [] s := rfl

end Pins

/-! ### The machine -/

theorem stage_running (σ : Profile Actions) (t : ℕ) (h : History Actions) :
    machine.stage σ () t h true = 1 := by
  induction t generalizing h with
  | zero => exact FinDist.expect_const _ _
  | succ t ih =>
    have next (a : JointAction Actions true) : machine.transition true a = FinDist.pure true := rfl
    simp only [Game.stage, next, FinDist.expect_pure, ih, FinDist.expect_const]

/-- After history `h`, `startAt k` waits another `k - h.length` stages. -/
theorem stage_startAt (k t : ℕ) (h : History Actions) :
    machine.stage (startAt k) () t h false = if k - h.length < t then 1 else 0 := by
  induction t generalizing h with
  | zero => exact FinDist.expect_const _ _
  | succ t ih =>
    rw [Game.stage, jointLaw_startAt, FinDist.expect_pure]
    by_cases hk : k ≤ h.length
    · have next : machine.transition false (fun _ ↦ startAct k h false) = FinDist.pure true := by
        simp [machine, startAct, hk]
      rw [next, FinDist.expect_pure, stage_running, ite_eq_left (by omega)]
    · have next : machine.transition false (fun _ ↦ startAct k h false) = FinDist.pure false := by
        simp [machine, startAct, hk]
      rw [next, FinDist.expect_pure, ih, List.length_cons]
      exact if_congr (by omega) rfl rfl

theorem stream_startAt (k t : ℕ) :
    machine.stream false (startAt k) () t = if k < t then 1 else 0 := by
  simpa [Game.stream] using stage_startAt k t []

/-- Starting at once earns three out of the first four rewards. -/
theorem average_startAt_zero :
    average (machine.stream false (startAt 0) ()) 4 = 3 / 4 := by
  simp only [average, stream_startAt, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- The first stage has weight `l`, so starting at once loses exactly `l`. -/
theorem discounted_startAt_zero {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1) :
    discounted (machine.stream false (startAt 0) ()) l = 1 - l := by
  have geo := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hl') (sub_lt_self 1 hl)).mul_left
    (l * (1 - l))
  have tail : HasSum (fun t : ℕ ↦ l * (1 - l) ^ (t + 1) *
      machine.stream false (startAt 0) () (t + 1)) (1 - l) := by
    convert geo using 1
    · funext t
      rw [stream_startAt, ite_eq_left t.succ_pos]
      ring
    · rw [sub_sub_cancel]
      field_simp
  refine HasSum.tsum_eq ?_
  have sum := HasSum.zero_add
    (f := fun t : ℕ ↦ l * (1 - l) ^ t * machine.stream false (startAt 0) () t) tail
  simpa [stream_startAt] using sum

/-! ### An unreliable machine -/

/-- Trying to start this machine succeeds with probability one half. -/
def unreliable : Game Actions where
  transition s a :=
    if s then FinDist.pure true
    else if (a ()).val = 1 then FinDist.uniform else FinDist.pure false
  stageGame := machine.stageGame

/-- While the machine is stopped, try to start it with probability one half. -/
def tryHalf : Profile Actions := fun _ _ s ↦
  match s with
  | false => (FinDist.uniform : FinDist (Fin 2))
  | true => FinDist.pure (0 : Fin 1)

/-- With one player, the joint action is drawn from that player's strategy. -/
theorem jointLaw_expect_unit (σ : Profile Actions) (h : History Actions) (s : Bool)
    (f : JointAction Actions s → ℝ) :
    (jointLaw σ h s).expect f = (σ () h s).expect fun a ↦ f fun _ ↦ a := by
  rw [FinDist.expect_eq_sum, FinDist.expect_eq_sum]
  refine Fintype.sum_equiv (Equiv.piUnique _) _ _ fun a ↦ ?_
  change (∏ i, σ i h s (a i)) • f a = σ () h s (a ()) • f a
  rw [Fintype.prod_unique]

example : unreliable.stream false tryHalf () 0 = 0 :=
  FinDist.expect_const (jointLaw tryHalf [] false) 0

/-- The owner tries with probability one half, and a try succeeds with probability one half. -/
theorem stream_tryHalf : unreliable.stream false tryHalf () 1 = 1 / 4 := by
  have reward (h : History Actions) (s : Bool) :
      unreliable.stage tryHalf () 0 h s = if s then 1 else 0 := FinDist.expect_const _ _
  rw [Game.stream, Game.stage, jointLaw_expect_unit]
  simp only [reward]
  change (FinDist.uniform : FinDist (Fin 2)).expect _ = _
  rw [FinDist.expect_uniform, Fintype.expect_eq_sum_div_card]
  simp [unreliable, FinDist.expect_uniform, FinDist.expect_pure, Fin.sum_univ_two]
  norm_num

/-! ### Starting the machine with probability `p` -/

/-- While the machine is stopped, start it with probability `p`. -/
def startWith (p : unitInterval) : Profile Actions := fun _ _ s ↦
  match s with
  | false => FinDist.mixture p (FinDist.pure (1 : Fin 2)) (FinDist.pure (0 : Fin 2))
  | true => FinDist.pure (0 : Fin 1)

/-- The next stage finds the machine running with probability `p`. -/
example (p : unitInterval) :
    (jointLaw (startWith p) [] false).expect
      (fun a ↦ (machine.transition false a).pmf true) = (p : ℝ) := by
  rw [jointLaw_expect_unit]
  change (FinDist.mixture p (FinDist.pure (1 : Fin 2)) (FinDist.pure (0 : Fin 2))).expect _ = _
  simp [FinDist.expect_mixture, FinDist.expect_pure, machine]

/-- The start pays nothing at once. -/
example (p : unitInterval) : machine.stream false (startWith p) () 0 = 0 :=
  FinDist.expect_const (jointLaw (startWith p) [] false) 0

/-- One stage later the expected reward is `p`. -/
theorem stream_startWith (p : unitInterval) : machine.stream false (startWith p) () 1 = p := by
  have reward (h : History Actions) (s : Bool) :
      machine.stage (startWith p) () 0 h s = if s then 1 else 0 := FinDist.expect_const _ _
  rw [Game.stream, Game.stage, jointLaw_expect_unit]
  simp only [reward]
  change (FinDist.mixture p (FinDist.pure (1 : Fin 2)) (FinDist.pure (0 : Fin 2))).expect _ = _
  simp [FinDist.expect_mixture, FinDist.expect_pure, machine]

end MathEconLibTest.GameTheory.Stochastic
