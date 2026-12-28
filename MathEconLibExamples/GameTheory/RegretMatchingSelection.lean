/-
Copyright (c) 2026 Yuanhongde Wang, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang, Bo Cowgill
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Equilibrium selection by simultaneous regret matching

In a zero-sum game with three actions per player, keep the initial row strategy uniform
and vary only the column mixture. For every `p ∈ [1/5, 4/5]`, `target_nash` verifies the
mixed equilibrium `((p, 1-p, 0), (1, 0, 0))`. From the corresponding full-support start,
`stationary` gives this profile at every play after the first. It is the play, not the
signed regret state, that becomes constant. `different_selections` compares two runs.
The formula `averagePlay_eq_mixture` gives the finite-time average, including the
supplied first play.

This ports the constructive part of Yuanhongde Wang (2026),
*Equilibrium Selection by the First Round of Regret Matching*
([DOI](https://doi.org/10.5281/zenodo.25223342)),
§§2–4, from the author's
[Lean development](https://github.com/zianyan233/regret-matching-equilibrium-selection).
The source also characterizes all equilibria and proves average-play limits; neither
is needed here.

The question is initialization independence in Q. Ju, T. Tellier, M. Sun, Z. Fang and
Y. Luo (2025), *Preference-CFR: Beyond Nash Equilibrium for Better Game Strategies*
([ICML](https://proceedings.mlr.press/v267/ju25b.html)), §3.2, Conjecture 3.1. We use ordinary
regret matching (equations 4–5), not RM+ or the preference-weighted algorithm.
-/

noncomputable section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibExamples.GameTheory.RegretMatchingSelection

local notation "Mix" => FinDist (Fin 3)
local notation "Strategies" => Fin 2 → Mix
local notation "Regrets" => Fin 2 → Fin 3 → ℝ
local notation "Segment" => Set.Icc (1 / 5 : ℝ) (4 / 5)

/-- Player 0 receives the matrix entry and player 1 its negative. -/
@[expose] public def game : StrategicGame (Fin 2) (fun _ ↦ Fin 3) ℝ where
  payoff i s :=
    let u : ℝ := ![![0, 4, -1], ![0, -1, 4], ![-3, 3, 3]] (s 0) (s 1)
    if i = 0 then u else -u

private def value (x y : Mix) : ℝ :=
  x 0 * (4 * y 1 - y 2) + x 1 * (4 * y 2 - y 1) +
    x 2 * (-3 * y 0 + 3 * y 1 + 3 * y 2)

private lemma payoff (i : Fin 2) (s : Strategies) :
    game.finiteExpectedPayoff i s =
      if i = 0 then value (s 0) (s 1) else -value (s 0) (s 1) := by
  rw [StrategicGame.finiteExpectedPayoff_eq_sum,
    ← (finTwoArrowEquiv (Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
  fin_cases i <;>
    simp [Fin.sum_univ_three, Fin.prod_univ_two, finTwoArrowEquiv, game, value] <;> ring

/-- The row mixes the first two actions; the column plays its first action. -/
@[expose] public def target (p : Segment) : Strategies :=
  ![⟨![(p : ℝ), 1 - p, 0], by
      intro a
      fin_cases a <;> simp <;> linarith [p.property.1, p.property.2], by
      simp [Fin.sum_univ_three]⟩, FinDist.pure 0]

private lemma target_row (p : Segment) (a : Fin 3) :
    target p 0 a = ![(p : ℝ), 1 - p, 0] a := rfl

private lemma target_col (p : Segment) : target p 1 = FinDist.pure 0 := rfl

/-- No unilateral deviation, including an arbitrary mixed deviation, improves payoff. -/
public theorem target_nash (p : Segment) : game.IsFiniteMixedNash (target p) := by
  rw [StrategicGame.isFiniteMixedNash_iff]
  intro i τ
  -- The two unused columns give the column player nonpositive payoffs.
  have h₁ : 0 ≤ 5 * (p : ℝ) - 1 := by linarith [p.property.1]
  have h₂ : 0 ≤ 4 - 5 * (p : ℝ) := by linarith [p.property.2]
  fin_cases i <;> simp [payoff, value, target_row, target_col]
  linarith [mul_nonneg (show 0 ≤ τ 1 from τ.nonneg 1) h₁,
    mul_nonneg (show 0 ≤ τ 2 from τ.nonneg 2) h₂]

/-- The uniform row is fixed; only the split between the last two columns varies. -/
@[expose] public def start (p : Segment) : Strategies :=
  ![FinDist.uniform, ⟨![(2 : ℝ) / 3, (3 * (p : ℝ) + 1) / 15, (4 - 3 * (p : ℝ)) / 15], by
      intro a
      fin_cases a <;> norm_num <;> linarith [p.property.1, p.property.2], by
      simp [Fin.sum_univ_three]
      ring⟩]

private lemma start_row (p : Segment) : start p 0 = FinDist.uniform := rfl

private lemma start_col (p : Segment) (a : Fin 3) :
    start p 1 a = ![2 / 3, (3 * (p : ℝ) + 1) / 15, (4 - 3 * (p : ℝ)) / 15] a := rfl

/-- Both players give positive probability to all three actions, endpoints included. -/
public lemma start_full (p : Segment) (i : Fin 2) (a : Fin 3) : 0 < start p i a := by
  fin_cases i <;> fin_cases a <;> norm_num [start_row, start_col] <;>
    linarith [p.property.1, p.property.2]

/-! ### Signed external regrets and simultaneous play -/

/-- Each pure deviation is evaluated against the same pre-update opponent. -/
private def gain (s : Strategies) : Regrets := fun i a ↦
  game.finiteExpectedPayoff i (Function.update s i (FinDist.pure a)) -
    game.finiteExpectedPayoff i s

private def mass (r : Fin 3 → ℝ) : ℝ := ∑ a, max (r a) 0

/-- Only the action rule clips regrets. Zero positive mass gives uniform play. -/
private def matchRegret (r : Fin 3 → ℝ) : Mix :=
  if h : mass r = 0 then FinDist.uniform
  else ⟨fun a ↦ max (r a) 0 / mass r, fun a ↦
    div_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _), by
    rw [← Finset.sum_div]
    exact div_self h⟩

example : matchRegret 0 = FinDist.uniform := by
  simp [matchRegret, mass]

private def update (n : ℕ) (r : Regrets) : Strategies := fun i ↦
  matchRegret (fun a ↦ r i a / ((n : ℝ) + 1))

/-- Zero prior regrets. State `n` includes the supplied play 0 through play `n`. -/
private def cumulative (s : Strategies) : ℕ → Regrets
  | 0 => gain s
  | n + 1 => cumulative s n + gain (update n (cumulative s n))

/-- Ordinary simultaneous regret matching for this game, with supplied initial play. -/
public def play (s : Strategies) : ℕ → Strategies
  | 0 => s
  | n + 1 => update n (cumulative s n)

/-- The initial play is supplied, not obtained by normalizing zero regrets. -/
public lemma play_zero (s : Strategies) : play s 0 = s := by
  rw [play]

-- Timing check: neither the supplied play nor the most recent gain is dropped.
example (s : Strategies) (n : ℕ) :
    cumulative s n = ∑ k ∈ Finset.range (n + 1), gain (play s k) := by
  induction n with
  | zero => simp [cumulative, play_zero]
  | succ n ih => rw [Finset.sum_range_succ, ← ih, cumulative, play]

/-- Averaging preserves the normalized positive part when its original mass is one. -/
private lemma match_average (r : Fin 3 → ℝ) (x : Mix) {d : ℝ} (hd : 0 < d)
    (h : ∀ a, max (r a) 0 = x a) : matchRegret (fun a ↦ r a / d) = x := by
  have hs (a : Fin 3) : max (r a / d) 0 = x a / d := by
    simpa only [zero_div, h] using max_div_div_right hd.le (r a) 0
  have hm : mass (fun a ↦ r a / d) = 1 / d := by
    simp only [mass, hs, ← Finset.sum_div]
    rw [show ∑ a, x a = 1 from x.sum_one]
  unfold matchRegret
  have hpos : 0 < mass (fun a ↦ r a / d) := hm.symm ▸ one_div_pos.mpr hd
  rw [dite_eq_right hpos.ne']
  apply Subtype.ext
  funext a
  change max (r a / d) 0 / mass (fun a ↦ r a / d) = x a
  rw [hm, hs]
  field_simp

/-! ### Selection along the entire segment -/

private def scores (p : Segment) (n : ℕ) : Regrets :=
  ![![(p : ℝ), 1 - p, -1 - 3 * (n : ℝ)],
    ![1, -2 - (n : ℝ) * (5 * (p : ℝ) - 1), -2 - (n : ℝ) * (4 - 5 * (p : ℝ))]]

private lemma first_gain (p : Segment) : gain (start p) = scores p 0 := by
  funext i a
  fin_cases i <;> fin_cases a <;>
    simp [gain, payoff, value, start_row, start_col, scores] <;> ring

private lemma step_scores (p : Segment) (n : ℕ) :
    scores p n + gain (target p) = scores p (n + 1) := by
  funext i a
  fin_cases i <;> fin_cases a <;>
    simp [gain, payoff, value, target_row, target_col, scores] <;> ring

-- Even at an endpoint the unused column with zero increment retains regret -2.
private lemma select (p : Segment) (n : ℕ) : update n (scores p n) = target p := by
  have hp : 0 ≤ (p : ℝ) := by linarith [p.property.1]
  have hq : 0 ≤ 1 - (p : ℝ) := by linarith [p.property.2]
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hr : -1 - 3 * (n : ℝ) ≤ 0 := by linarith
  have hc : -2 - (n : ℝ) * (5 * (p : ℝ) - 1) ≤ 0 := by
    linarith [mul_nonneg hn (show 0 ≤ 5 * (p : ℝ) - 1 by linarith [p.property.1])]
  have hd : -2 - (n : ℝ) * (4 - 5 * (p : ℝ)) ≤ 0 := by
    linarith [mul_nonneg hn (show 0 ≤ 4 - 5 * (p : ℝ) by linarith [p.property.2])]
  funext i
  refine match_average (scores p n i) (target p i) (d := (n : ℝ) + 1) (by positivity) ?_
  intro a
  fin_cases i <;> fin_cases a <;>
    simp [scores, target_row, target_col, max_eq_left hp, max_eq_left hq, max_eq_right hr,
      max_eq_right hc, max_eq_right hd]

/-- The first update selects the target and no subsequent update changes play. -/
public theorem stationary (p : Segment) (n : ℕ) : play (start p) (n + 1) = target p := by
  have state : cumulative (start p) n = scores p n := by
    induction n with
    | zero => exact first_gain p
    | succ n ih => rw [cumulative, ih, select, step_scores]
  rw [play, state, select]

/-- Two full-support starts differing only in the column strategy select distinct
mixed Nash equilibria from play 1 onwards. -/
public theorem different_selections :
    ∃ s t e f : Strategies,
      (∀ i a, 0 < s i a) ∧ (∀ i a, 0 < t i a) ∧ s 0 = t 0 ∧ s 1 ≠ t 1 ∧
      game.IsFiniteMixedNash e ∧ game.IsFiniteMixedNash f ∧ e ≠ f ∧
      ∀ n : ℕ, play s (n + 1) = e ∧ play t (n + 1) = f := by
  let p : Segment := ⟨1 / 3, by norm_num [Set.mem_Icc]⟩
  let q : Segment := ⟨2 / 3, by norm_num [Set.mem_Icc]⟩
  refine ⟨start p, start q, target p, target q, start_full p, start_full q, rfl, ?_,
    target_nash p, target_nash q, ?_, fun n ↦ ⟨stationary p n, stationary q n⟩⟩
  · intro h
    have := congrArg (fun x : Mix ↦ x 1) h
    norm_num [start_col, p, q] at this
  · intro h
    have := congrArg (fun s : Strategies ↦ s 0 0) h
    norm_num [target_row, p, q] at this

/-! ### Finite-time averages -/

/-- The marginal strategy of each player averaged over plays `0` through `n`. -/
@[expose] public def averagePlay (s : Strategies) (n : ℕ) : Strategies :=
  fun i ↦ FinDist.finMixture FinDist.uniform (fun t : Fin (n + 1) ↦ play s t i)

/-- The supplied first play has weight `1 / (n + 1)` in each player's average.
The remaining weight is on the target strategy. -/
public theorem averagePlay_eq_mixture (p : Segment) (n : ℕ) (i : Fin 2) :
    averagePlay (start p) n i =
      FinDist.mixture
        ⟨1 / ((n : ℝ) + 1), by positivity,
          by
            rw [div_le_iff₀ (by positivity)]
            linarith [Nat.cast_nonneg (α := ℝ) n]⟩
        (start p i) (target p i) := by
  apply FinDist.ext
  simp only [averagePlay, FinDist.finMixture_pmf, FinDist.mixture_pmf, Fin.sum_univ_succ,
    FinDist.uniform_pmf, Fintype.card_fin, Nat.cast_add, Nat.cast_one, Fin.val_zero, play_zero,
    Fin.val_succ, stationary, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  intro a
  field_simp
  ring

/-- The signed probability error is the initial coordinate error divided by the
number of plays in the average. -/
public theorem averagePlay_sub_target (p : Segment) (n : ℕ) (i : Fin 2) (a : Fin 3) :
    averagePlay (start p) n i a - target p i a =
      (start p i a - target p i a) / ((n : ℝ) + 1) := by
  change (averagePlay (start p) n i).pmf a - (target p i).pmf a =
    ((start p i).pmf a - (target p i).pmf a) / ((n : ℝ) + 1)
  rw [averagePlay_eq_mixture, FinDist.mixture_pmf]
  ring

/-- Each averaged action probability is within `1 / (n + 1)` of its target. -/
public theorem abs_averagePlay_sub_target_le (p : Segment) (n : ℕ) (i : Fin 2) (a : Fin 3) :
    |averagePlay (start p) n i a - target p i a| ≤ 1 / ((n : ℝ) + 1) := by
  rw [averagePlay_sub_target, abs_div, abs_of_pos (show 0 < (n : ℝ) + 1 by positivity)]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (by positivity)
  · calc
      -1 = 0 - 1 := (zero_sub (1 : ℝ)).symm
      _ ≤ _ := sub_le_sub ((start p i).nonneg a) ((target p i).pmf_le_one a)
  · calc
      _ ≤ 1 - 0 := sub_le_sub ((start p i).pmf_le_one a) ((target p i).nonneg a)
      _ = 1 := sub_zero _

end MathEconLibExamples.GameTheory.RegretMatchingSelection

end
