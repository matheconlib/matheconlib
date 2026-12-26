/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib

/-!
# Public-step laws in a period-two quitting game

The regression uses the four-player rational phase rule in Scott Hardie's [roadmap comment].
At even dates players zero and two quit independently with probability one quarter. At odd dates
players one and three do so. The absorbing state records the quitting profile and has a singleton
action type. The payoff regression uses an absorbing reward of one exactly when player zero
quit alone.

The original quitting game is from Eilon Solan and Nicolas Vieille (2003),
*Quitting games — an example*, International Journal of Game Theory 31, 365–381, Figure 2.

[roadmap comment]: https://github.com/matheconlib/matheconlib/issues/856#issuecomment-7894601744
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory.Stochastic
open scoped BigOperators

namespace MathEconLibTest.GameTheory.Stochastic.PeriodTwoQuitting

section Pins

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type*} [∀ s i, Fintype (A s i)]
variable (G : Game A) (σ : Profile A) (h : History A) (s : S)

example [DecidableEq S] :
    (G.publicStepLaw σ h s).map Prod.snd = (jointLaw σ h s).finMixture (G.transition s) :=
  G.map_snd_publicStepLaw σ h s

example (i : I) (t : ℕ) :
    G.stage σ i (t + 1) h s =
      (G.publicStepLaw σ h s).expect fun (a, s') ↦ G.stage σ i t (⟨s, a⟩ :: h) s' :=
  G.stage_succ_eq_expect_publicStepLaw σ i t h s

end Pins

abbrev QuitProfile := Fin 4 → Bool

abbrev QuitState := Option QuitProfile

abbrev QuitAction (s : QuitState) (_ : Fin 4) :=
  match s with
  | none => Bool
  | some _ => Unit

instance (s : QuitState) (i : Fin 4) : Fintype (QuitAction s i) := by
  cases s with
  | none => exact inferInstanceAs (Fintype Bool)
  | some _ => exact inferInstanceAs (Fintype Unit)

open Classical in
/-- An absorbing state stores the first joint action in which anyone quits. -/
def quittingGame (reward : QuitProfile → Fin 4 → ℝ) : Game QuitAction where
  transition
    | none, a => FinDist.pure (if ∀ i, a i = false then none else some a)
    | some a, _ => FinDist.pure (some a)
  stageGame
    | none => ⟨fun _ _ ↦ 0⟩
    | some a => ⟨fun i _ ↦ reward a i⟩

def quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩

def periodTwo : Profile QuitAction := fun i h s ↦
  match s with
  | none =>
    if i.val % 2 = h.length % 2 then
      FinDist.mixture quarter (FinDist.pure true) (FinDist.pure false)
    else FinDist.pure false
  | some _ => FinDist.pure ()

def quitZero (i : Fin 4) : Bool := decide (i.val = 0)

open Classical in
theorem soleQuitterProb (reward : QuitProfile → Fin 4 → ℝ) (h : History QuitAction) :
    ((quittingGame reward).publicStepLaw periodTwo h none).expect
      (fun step ↦ if step.1 = quitZero then (1 : ℝ) else 0) =
        ∏ i, (periodTwo i h none).pmf (quitZero i) := by
  rw [Game.expect_publicStepLaw]
  change (jointLaw periodTwo h none).expect
    (fun a ↦ ((quittingGame reward).transition none a).expect
      (fun _ ↦ if a = quitZero then (1 : ℝ) else 0)) = _
  simp_rw [FinDist.expect_const]
  rw [FinDist.expect_eq_sum]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

open Classical in
/-- The reward at a state reached by player zero quitting alone is one. -/
def soleQuitterReward (a : QuitProfile) (_ : Fin 4) : ℝ :=
  if a = quitZero then 1 else 0

open Classical in
theorem stageOne_eq_soleQuitterProb (h : History QuitAction) (i : Fin 4) :
    (quittingGame soleQuitterReward).stage periodTwo i 1 h none =
      ∏ j, (periodTwo j h none).pmf (quitZero j) := by
  rw [← soleQuitterProb soleQuitterReward h, Game.stage_succ_eq_expect_publicStepLaw]
  simp only [Game.expect_publicStepLaw]
  congr 1
  funext a
  simp only [quittingGame, FinDist.expect_pure]
  split
  · rename_i hall
    have hne : a ≠ quitZero := by
      intro ha
      subst a
      simpa [quitZero] using hall 0
    simp [Game.stage, FinDist.expect_const, hne]
  · simp [Game.stage, FinDist.expect_const, soleQuitterReward]

/-- The expected date-one payoff is the probability of reaching the sole-quitter state. -/
example (i : Fin 4) : (quittingGame soleQuitterReward).stage periodTwo i 1 [] none = 3 / 16 := by
  rw [stageOne_eq_soleQuitterProb, Fin.prod_univ_four]
  norm_num [periodTwo, quitZero, FinDist.pure_pmf]
  change (FinDist.mixture quarter (FinDist.pure true) (FinDist.pure false)).pmf true *
    (FinDist.mixture quarter (FinDist.pure true) (FinDist.pure false)).pmf false = _
  rw [FinDist.mixture_pmf, FinDist.mixture_pmf]
  norm_num [quarter, FinDist.pure_pmf]

/-- The same continuation payoff is zero after one round in which everyone continued. -/
example (i : Fin 4) :
    (quittingGame soleQuitterReward).stage periodTwo i 1 [⟨none, fun _ ↦ false⟩] none = 0 := by
  rw [stageOne_eq_soleQuitterProb, Fin.prod_univ_four]
  norm_num [periodTwo, quitZero, quarter, FinDist.mixture, FinDist.pure_pmf]

end MathEconLibTest.GameTheory.Stochastic.PeriodTwoQuitting
