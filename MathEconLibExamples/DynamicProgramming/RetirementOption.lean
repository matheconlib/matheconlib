/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
public import MathEconLib.Probability.FinDist.Map
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-horizon renegotiation of a sunk investment

The installed project earns cash while active. Exercising cancellation
delivers a net, transferable recovery (after release costs) and sends the
project irreversibly to the absorbing retired state. In particular there
is no second recovery and no repurchase. All values are integrated over
the actual Markov rows. Finite horizon permits discount one.

Compare state-contingent Bellman decisions with precommitted cancellation
dates. The same initial sunk cost is subtracted from both. This is a
post-installation expected-value problem, distinct from the robust staged
protection credit optimization in #1756 or the pre-installation waiting
option in #1413. Recovery can be assumed nonnegative and bounded by the
sunk cost; the recurrence itself also covers costly abandonment.
-/

@[expose] public noncomputable section
namespace MathEconLibExamples.RetirementOption

open MathEconLib.Probability
open MathEconLib.DynamicProgramming.StochasticBellman
open NNReal

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `none` is retired; `some s` represents an installed project in state
`s`. True exercises cancellation; false continues. All future decisions
at the retired state give zero reward and keep the project retired. -/
def retirement (cash recovery : S → ℝ) (next : S → FinDist S) :
    Model (Option S) Bool where
  menu := fun _ => Finset.univ
  available := fun _ => Finset.univ_nonempty
  reward := fun s b => match s with
    | none => 0
    | some x => if b then recovery x else cash x
  row := fun s b => match s with
    | none => FinDist.pure none
    | some x => if b then FinDist.pure none else (next x).map some

variable (cash recovery : S → ℝ) (next : S → FinDist S) (β : ℝ≥0)

theorem score_retired (v : Option S → ℝ) (b : Bool) :
    score (retirement cash recovery next) β v none b = (β : ℝ) * v none := by
  simp [score, retirement, FinDist.expect_pure]

theorem score_cancel (v : Option S → ℝ) (s : S) :
    score (retirement cash recovery next) β v (some s) true =
      recovery s + (β : ℝ) * v none := by
  simp [score, retirement, FinDist.expect_pure]

theorem score_continue (v : Option S → ℝ) (s : S) :
    score (retirement cash recovery next) β v (some s) false =
      cash s + (β : ℝ) * (next s).expect (v ∘ some) := by
  simp [score, retirement, FinDist.expect_map]

private theorem bellman_eq_max (v : Option S → ℝ) (s : Option S) :
    bellman (retirement cash recovery next) β v s =
      max (score (retirement cash recovery next) β v s false)
          (score (retirement cash recovery next) β v s true) := by
  refine le_antisymm ?_ (max_le
    (score_le_bellman (retirement cash recovery next) β v s (a := false) (by simp [retirement]))
    (score_le_bellman (retirement cash recovery next) β v s (a := true) (by simp [retirement])))
  obtain ⟨b, _, hb⟩ := attained (retirement cash recovery next) β v s
  rw [hb]
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Predetermined actions, including any precommitted cancellation date. -/
def fixedReturn (M : Model (Option S) Bool) (β : ℝ≥0) : List Bool → Option S → ℝ
  | [] => 0
  | b :: bs => fun s => score M β (fixedReturn M β bs) s b

/-- Finite backward induction using the native stochastic Bellman operator. -/
def adaptiveReturn (M : Model (Option S) Bool) (β : ℝ≥0) : ℕ → Option S → ℝ
  | 0 => 0
  | n + 1 => bellman M β (adaptiveReturn M β n)

theorem fixed_retired (bs : List Bool) :
    fixedReturn (retirement cash recovery next) β bs none = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [fixedReturn, score_retired, ih]

theorem adaptive_retired (n : ℕ) :
    adaptiveReturn (retirement cash recovery next) β n none = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [adaptiveReturn, bellman_eq_max, score_retired, ih]

/-- Even a schedule requesting repeated cancellation pays recovery once. -/
theorem cancel_once (bs : List Bool) (s : S) :
    fixedReturn (retirement cash recovery next) β (true :: bs) (some s) =
      recovery s := by
  simp [fixedReturn, score_cancel, fixed_retired]

/-- A one-shot contractual recovery enters only the cancellation branch. -/
theorem adaptive_step (n : ℕ) (s : S) :
    adaptiveReturn (retirement cash recovery next) β (n + 1) (some s) =
      max (recovery s) (cash s + (β : ℝ) * (next s).expect
        (adaptiveReturn (retirement cash recovery next) β n ∘ some)) := by
  rw [adaptiveReturn, bellman_eq_max, score_cancel, score_continue, adaptive_retired]
  simp [max_comm]

theorem last_period (s : S) :
    adaptiveReturn (retirement cash recovery next) β 1 (some s) =
      max (recovery s) (cash s) := by
  rw [adaptive_step]
  simp [adaptiveReturn, Function.comp_def, FinDist.expect_const]

theorem fixed_single (b : Bool) (s : S) :
    fixedReturn (retirement cash recovery next) β [b] (some s) =
      if b then recovery s else cash s := by
  cases b
  · simp [fixedReturn, score_continue, Function.comp_def, FinDist.expect_const]
  · simp [fixedReturn, score_cancel]

/-- Every precommitted schedule is feasible in the adaptive model; hence
its return is bounded by the native finite-horizon optimum. -/
theorem schedule_le_adaptive (bs : List Bool) :
    fixedReturn (retirement cash recovery next) β bs ≤
      adaptiveReturn (retirement cash recovery next) β bs.length := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
      intro s
      change score (retirement cash recovery next) β
          (fixedReturn (retirement cash recovery next) β bs) s b ≤
        bellman (retirement cash recovery next) β
          (adaptiveReturn (retirement cash recovery next) β bs.length) s
      calc
        _ ≤ score (retirement cash recovery next) β
            (adaptiveReturn (retirement cash recovery next) β bs.length) s b := by
          unfold score
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left
              (((retirement cash recovery next).row s b).expect_mono _ _
                (fun t => ih t)) β.coe_nonneg)
        _ ≤ _ := score_le_bellman _ _ _ _ (by simp [retirement])

/-- Identical sunk investment costs cannot change the option comparison. -/
theorem sunk_cost_bound (K : ℝ) (bs : List Bool) (s : Option S) :
    fixedReturn (retirement cash recovery next) β bs s - K ≤
      adaptiveReturn (retirement cash recovery next) β bs.length s - K :=
  sub_le_sub_right (schedule_le_adaptive cash recovery next β bs s) K

end MathEconLibExamples.RetirementOption

namespace MathEconLibExamples.RetirementOption.Example

open MathEconLib.Probability
open MathEconLib.DynamicProgramming.StochasticBellman
open NNReal

/-! The project is installed before the two periods. The initial operating
state is `none : Option Bool`, not the retired state of the outer Option.
Continuation there leads with equal probability to good (true) or bad
(false). The next cash flow is four in good and zero in bad. Net recovery
is one in good and three in bad; both are bounded by sunk cost three. -/

def cash : Option Bool → ℝ
  | some true => 4
  | _ => 0

def recovery : Option Bool → ℝ
  | none => 0
  | some false => 3
  | some true => 1

def next : Option Bool → FinDist (Option Bool)
  | none => (FinDist.uniform (α := Bool)).map some
  | some b => FinDist.pure (some b)

abbrev installedModel : Model (Option (Option Bool)) Bool :=
  retirement cash recovery next

private theorem uniform_bool_expect (f : Bool → ℝ) :
    (FinDist.uniform (α := Bool)).expect f = (f false + f true) / 2 := by
  rw [FinDist.expect_eq_sum]
  simp [smul_eq_mul]; ring

theorem recovery_bounded (s : Option Bool) :
    0 ≤ recovery s ∧ recovery s ≤ 3 := by
  cases s with
  | none => norm_num [recovery]
  | some b => cases b <;> norm_num [recovery]

private theorem adaptive_next :
    (next none).expect (adaptiveReturn installedModel 1 1 ∘ some) = 7 / 2 := by
  change ((FinDist.uniform (α := Bool)).map (some : Bool → Option Bool)).expect
    (adaptiveReturn installedModel 1 1 ∘ some) = _
  rw [FinDist.expect_map, uniform_bool_expect]
  change (adaptiveReturn installedModel 1 1 (some (some false)) +
    adaptiveReturn installedModel 1 1 (some (some true))) / 2 = _
  rw [last_period, last_period]
  norm_num [cash, recovery]

theorem adaptive_two :
    adaptiveReturn installedModel 1 2 (some none) = 7 / 2 := by
  rw [adaptive_step, adaptive_next]
  norm_num [cash, recovery]

private theorem fixed_next (b : Bool) :
    (next none).expect (fixedReturn installedModel 1 [b] ∘ some) = 2 := by
  change ((FinDist.uniform (α := Bool)).map (some : Bool → Option Bool)).expect
    (fixedReturn installedModel 1 [b] ∘ some) = _
  rw [FinDist.expect_map, uniform_bool_expect]
  change (fixedReturn installedModel 1 [b] (some (some false)) +
    fixedReturn installedModel 1 [b] (some (some true))) / 2 = _
  rw [fixed_single, fixed_single]
  cases b <;> norm_num [cash, recovery]

theorem fixed_two (a b : Bool) :
    fixedReturn installedModel 1 [a, b] (some none) = if a then 0 else 2 := by
  cases a
  · change score installedModel 1 (fixedReturn installedModel 1 [b]) (some none) false = 2
    rw [score_continue, fixed_next]
    norm_num [cash]
  · change fixedReturn installedModel 1 (true :: [b]) (some none) = 0
    rw [cancel_once]; rfl

theorem best_fixed_two :
    (∀ a b : Bool, fixedReturn installedModel 1 [a, b] (some none) ≤ 2) ∧
      fixedReturn installedModel 1 [false, false] (some none) = 2 := by
  constructor
  · intro a b
    rw [fixed_two]
    cases a <;> norm_num
  · rw [fixed_two]; rfl

/-- At sunk cost three the best predetermined schedule loses one, while
the adaptive project returns a positive one half. The option is worth 3/2. -/
theorem exact_option :
    adaptiveReturn installedModel 1 2 (some none) - 3 = 1 / 2 ∧
    fixedReturn installedModel 1 [false, false] (some none) - 3 = -1 ∧
    (adaptiveReturn installedModel 1 2 (some none) - 3) -
      (fixedReturn installedModel 1 [false, false] (some none) - 3) = 3 / 2 := by
  rw [adaptive_two, best_fixed_two.2]
  norm_num

theorem repeat_cancel_bad :
    fixedReturn installedModel 1 [true, true] (some (some false)) = 3 := by
  rw [cancel_once]; rfl

end MathEconLibExamples.RetirementOption.Example
