/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Finite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Equilibrium selection by simultaneous regret matching

In a zero-sum game with three actions per player, keep the initial row strategy uniform
and vary only the column mixture. For every `p ∈ [1/5, 4/5]`, `target_nash` verifies the
mixed equilibrium `((p, 1-p, 0), (1, 0, 0))`. From the corresponding full-support start,
`stationary` gives this profile at every play after the first. It is the play, not the
signed regret state, that becomes constant. `different_selections` compares two runs.

This ports the constructive part of Yuanhongde Wang (2026),
*Equilibrium Selection by the First Round of Regret Matching*
([DOI](https://doi.org/10.5281/zenodo.25223342)),
§§2–4, from the author's
[Lean development](https://github.com/zianyan233/regret-matching-equilibrium-selection).
Together, `target_nash` and `exists_target_of_nash` identify the whole Nash set with the
line segment above, a convex polyhedron in the six probability coordinates.
By `average_tendsto`, the empirical average of the mixed strategies, including the supplied
initial play, converges coordinatewise to the same target as current play. Thus different
initializations can give different limits for both notions of play.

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

/-- There are no other equilibria: the Nash set is the segment of targets. -/
public theorem exists_target_of_nash (e : Strategies) (h : game.IsFiniteMixedNash e) :
    ∃ p : Segment, e = target p := by
  rw [StrategicGame.isFiniteMixedNash_iff] at h
  let half : Mix := ⟨![1 / 2, 1 / 2, 0], by intro a; fin_cases a <;> norm_num, by
    norm_num [Fin.sum_univ_three]⟩
  have half_apply (a : Fin 3) : half a = ![(1 : ℝ) / 2, 1 / 2, 0] a := rfl
  have h0 := h 0 half
  have h1 := h 1 (FinDist.pure 0)
  have h2 := h 1 (FinDist.pure 1)
  have h3 := h 1 (FinDist.pure 2)
  simp [payoff, value, half_apply] at h0 h1 h2 h3
  have hx : e 0 0 + e 0 1 + e 0 2 = 1 := by
    have := (e 0).sum_one
    simpa only [Fin.sum_univ_three, FinDist.pmf_eq_coe] using this
  have hy : e 1 0 + e 1 1 + e 1 2 = 1 := by
    have := (e 1).sum_one
    simpa only [Fin.sum_univ_three, FinDist.pmf_eq_coe] using this
  have x0 : 0 ≤ e 0 0 := by simpa only [FinDist.pmf_eq_coe] using (e 0).nonneg 0
  have x1 : 0 ≤ e 0 1 := by simpa only [FinDist.pmf_eq_coe] using (e 0).nonneg 1
  have x2 : 0 ≤ e 0 2 := by simpa only [FinDist.pmf_eq_coe] using (e 0).nonneg 2
  have y1 : 0 ≤ e 1 1 := by simpa only [FinDist.pmf_eq_coe] using (e 1).nonneg 1
  have y2 : 0 ≤ e 1 2 := by simpa only [FinDist.pmf_eq_coe] using (e 1).nonneg 2
  have y1z : e 1 1 = 0 := by linarith
  have y2z : e 1 2 = 0 := by linarith
  have y0 : e 1 0 = 1 := by linarith
  simp [y0, y1z, y2z] at h0 h1 h2 h3
  have x2z : e 0 2 = 0 := by linarith
  have lo : 1 / 5 ≤ e 0 0 := by linarith
  have hi : e 0 0 ≤ 4 / 5 := by linarith
  refine ⟨⟨e 0 0, lo, hi⟩, ?_⟩
  funext i
  apply FinDist.ext
  intro a
  fin_cases i
  · fin_cases a
    · exact (target_row ⟨e 0 0, lo, hi⟩ 0).symm
    · change e 0 1 = 1 - e 0 0
      linarith
    · exact x2z
  · fin_cases a
    · simpa [target_col, FinDist.pure_pmf] using y0
    · simpa [target_col, FinDist.pure_pmf] using y1z
    · simpa [target_col, FinDist.pure_pmf] using y2z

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

/-- Average play, the initial play included, converges to the selected equilibrium. -/
public theorem average_tendsto (p : Segment) (i : Fin 2) (a : Fin 3) :
    Filter.Tendsto (fun n : ℕ ↦ (∑ t ∈ Finset.range (n + 1), play (start p) t i a) / (n + 1))
      Filter.atTop (nhds (target p i a)) := by
  have sum (n : ℕ) : ∑ t ∈ Finset.range (n + 1), play (start p) t i a =
      start p i a + n * target p i a := by
    induction n with
    | zero => simp [play_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, stationary]
      push_cast
      ring
  have eq (n : ℕ) : (∑ t ∈ Finset.range (n + 1), play (start p) t i a) / (n + 1) =
      target p i a + (start p i a - target p i a) * (1 / ((n : ℝ) + 1)) := by
    rw [sum]
    field_simp
    ring
  simp_rw [eq]
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
    (start p i a - target p i a)).const_add (target p i a)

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

end MathEconLibExamples.GameTheory.RegretMatchingSelection

end
