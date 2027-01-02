/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# When should a worker inspect the higher-scale offer first?

A risk-neutral worker fixes the interview order before seeing any wages. At scale
`c` the wage is `0`, `c` or `3c` with probabilities `4/8`, `3/8` and `1/8`.
Rejection loses the offer and gives a fresh independent draw at the next scale.
Acceptance (`true`) pays once and ends search. There is no discount or search
cost, and rejecting every offer pays zero. States 0–2 record the current wage
level. State 3 records that a wage has already been taken.

For two offers, descending scales maximize expected pay. If `0 < b < a ≤ 9b/8`,
adding a final offer of scale `b` reverses the strict ranking of the first two
interviews. In either three-offer order compared here, passing up the middle
wage is optimal at the first interview (possibly a tie), but accepting it is
strictly better at the second. We compare fixed orders under optimal stopping,
not a common cutoff, adaptive ordering or a full-information benchmark.

## References

* Yuanhongde Wang (2026), *Descending-Optimal Free-Order Prophet Inequalities
  for Scale Families*, [source](https://github.com/zianyan233/descending-optimal-prophet),
  [archive](https://doi.org/10.5281/zenodo.25120745), SOLUTION §1 and
  `lean/Examples.lean` (`Witness.two`, `Witness.dp_three`). This example derives the
  recurrence from stochastic Bellman decisions and keeps the swap gain symbolic
  on an interval containing the source's scales `101/100, 1, 1`.
* Vianney Perchet (2026), problem in *Online Algorithms beyond Competitive Analysis*,
  Dagstuhl Seminar 25471, §4.1, pp. 131–132,
  [report](https://doi.org/10.4230/DagRep.15.11.114). Only the discrete
  two-versus-three DP separation is treated here, not the general characterization.
-/

noncomputable section

open MathEconLib.Probability

namespace MathEconLib.DynamicProgramming.StochasticBellman.OfferOrder

-- A plan sees the interview number and the current state, not future wages.
private def earnings (M : ℝ → Model (Fin 4) Bool) (cs : List ℝ) :
    (ℕ → Fin 4 → Bool) → Fin 4 → ℝ :=
  cs.foldr (fun c next π => policyStep (M c) 1 (π 0) (next fun i => π (i + 1))) (fun _ => 0)

private def optimal (M : ℝ → Model (Fin 4) Bool) (cs : List ℝ) : Fin 4 → ℝ :=
  cs.foldr (fun c => bellman (M c) 1) 0

-- A single plan realizes the whole value table, including off-path states.
private theorem bestPlan (M : ℝ → Model (Fin 4) Bool)
    (menu : ∀ c s, (M c).menu s = Finset.univ) (cs : List ℝ) :
    IsGreatest (Set.range (earnings M cs)) (optimal M cs) := by
  induction cs with
  | nil =>
    exact ⟨⟨fun _ _ => false, rfl⟩, by rintro _ ⟨π, rfl⟩; exact le_rfl⟩
  | cons c cs ih =>
    constructor
    · obtain ⟨π, hπ⟩ := ih.1
      choose act _ hact using attained (M c) 1 (optimal M cs)
      refine ⟨fun i => Nat.casesOn i act π, ?_⟩
      change policyStep (M c) 1 act (earnings M cs π) = bellman (M c) 1 (optimal M cs)
      rw [hπ]
      exact funext fun s => (hact s).symm
    · rintro _ ⟨π, rfl⟩ s
      have h := ih.2 (Set.mem_range_self (f := earnings M cs) (fun i => π (i + 1)))
      refine le_trans ?_ (score_le_bellman (M c) 1 (optimal M cs) s
        (a := π 0 s) (by rw [menu]; exact Finset.mem_univ _))
      change score (M c) 1 (earnings M cs fun i => π (i + 1)) s (π 0 s) ≤ _
      simp only [score, NNReal.coe_one, one_mul, add_le_add_iff_left]
      exact FinDist.expect_mono _ _ _ h

-- State 3 is absorbing, unlike an observed wage of zero in state 0.
private theorem backup (d : FinDist (Fin 4)) (M : Model (Fin 4) Bool) (c : ℝ)
    (menu : ∀ s, M.menu s = Finset.univ)
    (reward : ∀ s a, M.reward s a = if a then ![0, c, 3 * c, 0] s else 0)
    (row : ∀ s a, M.row s a = if a ∨ s = 3 then FinDist.pure 3 else d)
    (v : Fin 4 → ℝ) (hv : v 3 = 0) (s : Fin 4) :
    bellman M 1 v s = max (![0, c, 3 * c, 0] s) (if s = 3 then 0 else d.expect v) := by
  have take : score M 1 v s true = ![0, c, 3 * c, 0] s := by
    simp [score, reward, row, FinDist.expect_pure, hv]
  have pass : score M 1 v s false = if s = 3 then 0 else d.expect v := by
    by_cases hs : s = 3 <;> simp [score, reward, row, hs, FinDist.expect_pure, hv]
  rw [← take, ← pass]
  refine le_antisymm ?_ (max_le
    (score_le_bellman M 1 v s (by rw [menu]; exact Finset.mem_univ _))
    (score_le_bellman M 1 v s (by rw [menu]; exact Finset.mem_univ _)))
  obtain ⟨a, _, ha⟩ := attained M 1 v s
  rw [ha]
  cases a
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- For a known sequence of scales, the Bellman value is the maximum expected wage
over deterministic plans indexed by date and state. Inspecting the higher scale
first is weakly optimal for any two positive scales. The next clause gives the
strict reversal for nearby scales, and the last evaluates Wang's witness. -/
public theorem offerOrder_reversal :
    let d : FinDist (Fin 4) := ⟨![1 / 2, 3 / 8, 1 / 8, 0], by
      constructor
      · intro i
        fin_cases i <;> norm_num
      · norm_num [Fin.sum_univ_four]⟩
    let M : ℝ → Model (Fin 4) Bool := fun c => {
      menu := fun _ => Finset.univ
      available := fun _ => ⟨false, Finset.mem_univ _⟩
      reward := fun s a => if a then ![0, c, 3 * c, 0] s else 0
      row := fun s a => if a ∨ s = 3 then FinDist.pure 3 else d }
    let V := fun cs : List ℝ => d.expect (cs.foldr (fun c => bellman (M c) 1) 0)
    let pay := fun (cs : List ℝ) (π : ℕ → Fin 4 → Bool) =>
      d.expect (cs.foldr (fun c next p => policyStep (M c) 1 (p 0)
        (next fun i => p (i + 1))) (fun _ => 0) π)
    (∀ cs, IsGreatest (Set.range (pay cs)) (V cs)) ∧
    (∀ a b, 0 < b → b ≤ a → V [b, a] ≤ V [a, b] ∧ V [a, b] = 3 * a / 4 + 3 * b / 8) ∧
    (∀ a b, 0 < b → b < a → a ≤ 9 * b / 8 →
      V [b, a] < V [a, b] ∧
      V [b, a, b] - V [a, b, b] = 9 * (a - b) / 32 ∧ V [a, b, b] < V [b, a, b]) ∧
    (V [101 / 100, 1, 1] = 2181 / 1600 ∧ V [1, 101 / 100, 1] = 4371 / 3200) := by
  intro d M V pay
  refine ⟨?_, ?_⟩
  · intro cs
    obtain ⟨⟨π, hπ⟩, hmax⟩ := bestPlan M (fun _ _ => rfl) cs
    refine ⟨⟨π, congrArg d.expect hπ⟩, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact d.expect_mono _ _ (hmax (Set.mem_range_self p))
  have update (c : ℝ) (cs : List ℝ) (h : optimal M cs 3 = 0) :=
    backup d (M c) c (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (optimal M cs) h
  have closed (cs : List ℝ) : optimal M cs 3 = 0 := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      change bellman (M c) 1 (optimal M cs) 3 = 0
      simp [update c cs ih]
  have step (c : ℝ) (cs : List ℝ) (hv : 0 ≤ V cs) :
      V (c :: cs) = V cs / 2 + 3 / 8 * max c (V cs) + 1 / 8 * max (3 * c) (V cs) := by
    change d.expect (bellman (M c) 1 (optimal M cs)) = _
    rw [FinDist.expect_eq_sum, Fin.sum_univ_four]
    have weights : (d : Fin 4 → ℝ) = ![1 / 2, 3 / 8, 1 / 8, 0] := rfl
    have ev : d.expect (optimal M cs) = V cs := rfl
    simp [weights, update c cs (closed cs), ev, max_eq_right hv]
    ring
  have empty : V [] = 0 := d.expect_const 0
  have one (a : ℝ) (ha : 0 < a) : V [a] = 3 * a / 4 := by
    rw [step a [] empty.ge, empty, max_eq_left ha.le, max_eq_left (by linarith : 0 ≤ 3 * a)]
    ring
  have pair (a b : ℝ) (hb : 0 < b) (hab : b ≤ a) :
      V [a, b] = 3 * a / 4 + 3 * b / 8 := by
    rw [step a [b] (by linarith [one b hb]), one b hb,
      max_eq_left (by linarith : 3 * b / 4 ≤ a),
      max_eq_left (by linarith : 3 * b / 4 ≤ 3 * a)]
    ring
  -- The two remaining interviews are worth at least the first middle wage,
  -- but less than the first high wage, in either order.
  have triple (a b : ℝ) (hb : 0 < b) (hab : b < a) (hu : a ≤ 9 * b / 8) :
      V [a, b, b] = 3 * a / 8 + 63 * b / 64 ∧
      V [b, a, b] = 21 * a / 32 + 45 * b / 64 := by
    have hbb := pair b b hb le_rfl
    have hab' := pair a b hb hab.le
    rw [step a [b, b] (by linarith), step b [a, b] (by linarith),
      max_eq_right (by linarith : a ≤ V [b, b]),
      max_eq_left (by linarith : V [b, b] ≤ 3 * a),
      max_eq_right (by linarith : b ≤ V [a, b]),
      max_eq_left (by linarith : V [a, b] ≤ 3 * b)]
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · intro a b hb hab
    refine ⟨?_, pair a b hb hab⟩
    have ha := one a (hb.trans_le hab)
    rw [step b [a] (by linarith), pair a b hb hab, ha]
    simp only [max_def]
    split_ifs <;> linarith
  · intro a b hb hab hu
    constructor
    · have ha := one a (hb.trans hab)
      rw [step b [a] (by linarith), pair a b hb hab.le, ha,
        max_eq_left (by linarith : 3 * a / 4 ≤ b),
        max_eq_left (by linarith : 3 * a / 4 ≤ 3 * b)]
      linarith
    · obtain ⟨h₁, h₂⟩ := triple a b hb hab hu
      constructor <;> linarith
  · obtain ⟨h₁, h₂⟩ := triple (101 / 100) 1 (by norm_num) (by norm_num) (by norm_num)
    rw [h₁, h₂]
    norm_num

end MathEconLib.DynamicProgramming.StochasticBellman.OfferOrder
