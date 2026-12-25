/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import MathEconLibTest.GameTheory.Stochastic.Repeated
public import MathEconLibTest.GameTheory.Stochastic.Strategies

/-!
# Punishment after a history of probability zero

In a repeated prisoners' dilemma, grim trigger and unconditional cooperation lead to the same play
and the same payoffs. They differ only after a defection, which has probability zero under either
profile. A player who defects forever reaches those histories, so the opponent's strategy there
decides whether the deviation pays.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory MathEconLib.GameTheory.Stochastic

namespace MathEconLibTest.GameTheory.Stochastic

/-- Two players choose whether to cooperate (`true`) in the only state. -/
abbrev Choices (_ : Unit) (_ : Bool) := Bool

/-- Joint cooperation pays two each and joint defection one each. A player who defects alone gets
three, and the other player gets zero. -/
def dilemma : Game Choices := repeated
  ⟨fun i a ↦ if a i then (if a (!i) then 2 else 0) else (if a (!i) then 3 else 1)⟩

/-- Both players have always cooperated. -/
def clean (h : History Choices) : Bool := h.all fun z ↦ z.2 true && z.2 false

/-- Play according to a rule for each player, without randomization. -/
def follow (f : Bool → History Choices → Bool) : Profile Choices :=
  fun i h _ ↦ FinDist.pure (f i h)

/-- Cooperate until someone defects. -/
def grim : Profile Choices := follow fun _ h ↦ clean h

/-- Cooperate after every history. -/
def cooperate : Profile Choices := follow fun _ _ ↦ true

/-- Defect after every history. -/
def defect (i : Bool) : Strategy Choices i := fun _ _ ↦ FinDist.pure false

theorem jointLaw_follow (f : Bool → History Choices → Bool) (h : History Choices) (s : Unit) :
    jointLaw (follow f) h s = FinDist.pure (fun i ↦ f i h) :=
  jointLaw_pure (fun i h _ ↦ f i h) h s

theorem stage_follow_zero (f : Bool → History Choices → Bool) (i : Bool) (h : History Choices) :
    dilemma.stage (follow f) i 0 h () = (dilemma.stageGame ()).payoff i (fun j ↦ f j h) := by
  rw [Game.stage, jointLaw_follow, FinDist.expect_pure]

theorem stage_follow_succ (f : Bool → History Choices → Bool) (i : Bool) (t : ℕ)
    (h : History Choices) :
    dilemma.stage (follow f) i (t + 1) h () =
      dilemma.stage (follow f) i t (⟨(), fun j ↦ f j h⟩ :: h) () := by
  rw [Game.stage, jointLaw_follow, FinDist.expect_pure]
  exact FinDist.expect_pure _ _

theorem update_defect (f : Bool → History Choices → Bool) (i : Bool) :
    Function.update (follow f) i (defect i) = follow (Function.update f i fun _ ↦ false) := by
  funext j h s
  by_cases hj : j = i
  · subst j
    simp only [follow, defect, Function.update_self]
  · simp only [follow, Function.update_of_ne hj]

/-! ### On path -/

theorem stream_grim (i : Bool) (t : ℕ) : dilemma.stream () grim i t = 2 := by
  suffices H : ∀ h, clean h → dilemma.stage grim i t h () = 2 from H [] rfl
  induction t with
  | zero => intro h hh; rw [grim, stage_follow_zero]; simp [dilemma, repeated, hh]
  | succ t ih =>
    intro h hh
    rw [grim, stage_follow_succ]
    exact ih _ (by simpa [clean] using hh)

theorem stream_cooperate (i : Bool) (t : ℕ) : dilemma.stream () cooperate i t = 2 := by
  suffices H : ∀ h, dilemma.stage cooperate i t h () = 2 from H []
  induction t with
  | zero => intro h; rw [cooperate, stage_follow_zero]; simp [dilemma, repeated]
  | succ t ih => intro h; rw [cooperate, stage_follow_succ]; exact ih _

/-- Under grim trigger, the first stage is a defection by player `i` with probability zero. -/
example (i : Bool) : (jointLaw grim [] ()).pmf (fun j ↦ j != i) = 0 := by
  rw [grim, jointLaw_follow]
  exact FinDist.pure_pmf_of_ne fun h ↦ by simpa [clean] using congrFun h i

/-! ### After a defection -/

/-- Grim trigger answers the defection from the next date on, so defecting pays only once. -/
theorem stream_defect_grim (i : Bool) (t : ℕ) :
    dilemma.stream () (Function.update grim i (defect i)) i t = if t = 0 then 3 else 1 := by
  rw [grim, update_defect]
  have punished (t : ℕ) (h : History Choices) (hh : clean h = false) :
      dilemma.stage (follow (Function.update (fun _ h ↦ clean h) i fun _ ↦ false)) i t h () =
        1 := by
    induction t generalizing h with
    | zero => rw [stage_follow_zero]; simp [dilemma, repeated, hh]
    | succ t ih =>
      rw [stage_follow_succ]
      refine ih _ ?_
      change (_ && clean h) = false
      rw [hh, Bool.and_false]
  cases t with
  | zero => rw [Game.stream, stage_follow_zero]; simp [dilemma, repeated, clean]
  | succ t =>
    rw [Game.stream, stage_follow_succ, punished _ _ (by cases i <;> simp [clean])]
    simp

/-- Unconditional cooperation never answers it. -/
theorem stream_defect_cooperate (i : Bool) (t : ℕ) :
    dilemma.stream () (Function.update cooperate i (defect i)) i t = 3 := by
  rw [cooperate, update_defect]
  suffices H : ∀ h, dilemma.stage (follow (Function.update (fun _ _ ↦ true) i fun _ ↦ false))
      i t h () = 3 from H []
  induction t with
  | zero => intro h; rw [stage_follow_zero]; simp [dilemma, repeated]
  | succ t ih => intro h; rw [stage_follow_succ]; exact ih _

/-- Over four stages, defecting against grim trigger loses one half per stage. -/
example (i : Bool) : average (dilemma.stream () (Function.update grim i (defect i)) i) 4 =
    average (dilemma.stream () grim i) 4 - 1 / 2 := by
  simp only [average, stream_defect_grim, stream_grim, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num

/-- Unconditional cooperation has the same payoffs on path, but it is not an approximate
equilibrium: defecting gains one per stage. -/
example (v : Unit → Bool → ℝ) :
    ¬ dilemma.Delivers (fun x ↦ average x 4) v (1 / 2) cooperate := by
  rw [Game.delivers_iff]
  intro h
  have gain := (h () true).2 (defect true)
  simp only [average, stream_defect_cooperate, stream_cooperate, Finset.sum_range_succ,
    Finset.sum_range_zero] at gain
  norm_num at gain

end MathEconLibTest.GameTheory.Stochastic
