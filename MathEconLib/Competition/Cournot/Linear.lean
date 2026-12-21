/-
Copyright (c) 2026 Scott Duke Kominers, Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers, Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLib.GameTheory.Strategic.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Linear Cournot competition

Firms face inverse demand `a - b * Q` and common marginal cost `k`. The economic game
has nonnegative quantities and untruncated linear inverse demand. An auxiliary game on
real quantities isolates the quadratic optimization from feasibility. Under `0 < b`, its
symmetric profile is Nash for every `a` and `k`; `k ≤ a` makes that profile nonnegative.
Restricting actions uses the existing Nash transport theorem. When `a ≤ k` and `0 ≤ b`,
producing zero is Nash in the nonnegative game. For `0 < b`, `symmetricNashProfile` uses the
nonnegative part of the demand margin. At these profiles, strict gains from merger require
a positive margin.

The scalar payoff-gap identity also holds at `n = 0`; profile results quantify over `Fin n`.
The quantity-competition calculation here was extracted from the all-purchase development
in #121, following the shared-core design in #193. The equilibrium theorems give explicit
profiles. Welfare and auction accounting are developed in their own modules.
-/

@[expose] public noncomputable section

namespace MathEconLib.Competition.Cournot

open Finset
open MathEconLib.GameTheory

/-- Profit with inverse demand `a - b * Q` and common marginal cost `k`. -/
def profit {n : ℕ} (a b k : ℝ) (i : Fin n) (q : Fin n → ℝ) : ℝ :=
  q i * (a - b * ∑ j, q j - k)

/-- Auxiliary real-quantity game used to separate optimality from nonnegative feasibility. -/
def unconstrainedGame (n : ℕ) (a b k : ℝ) : StrategicGame (Fin n) (fun _ => ℝ) ℝ where
  payoff := profit a b k

/-- The economic Cournot game restricts each firm's quantity to be nonnegative. -/
def game (n : ℕ) (a b k : ℝ) :
    StrategicGame (Fin n) (fun _ => {q : ℝ // 0 ≤ q}) ℝ :=
  (unconstrainedGame n a b k).comapActions (fun _ q => q.val)

/-- Symmetric stationary quantity; feasibility and optimality are separate theorems. -/
def symmetricQuantity (n : ℕ) (a b k : ℝ) : ℝ :=
  (a - k) / (b * ((n : ℝ) + 1))

/-- Positive demand slope and cost at most the intercept make the stationary quantity feasible. -/
theorem symmetricQuantity_nonneg (n : ℕ) (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) :
    0 ≤ symmetricQuantity n a b k :=
  div_nonneg (sub_nonneg.mpr hk) (mul_nonneg hb.le (by positivity))

/-- Completing the square gives the loss from any real deviation, including at `n = 0`.
No feasibility restriction on the stationary quantity or the deviation is needed. -/
theorem symmetricQuantity_payoff_gap (n : ℕ) (a b k : ℝ) (hb : 0 < b) (x : ℝ) :
    symmetricQuantity n a b k * (a - b * (n * symmetricQuantity n a b k) - k) -
      x * (a - b * (x + ((n : ℝ) - 1) * symmetricQuantity n a b k) - k) =
        b * (x - symmetricQuantity n a b k) ^ 2 := by
  have hden : b * ((n : ℝ) + 1) ≠ 0 := ne_of_gt (mul_pos hb (by positivity))
  have hstationary : symmetricQuantity n a b k * (b * ((n : ℝ) + 1)) = a - k :=
    div_mul_cancel₀ _ hden
  linear_combination -(symmetricQuantity n a b k - x) * hstationary

/-- The deviation changes total quantity as well as the deviator's own quantity. -/
theorem symmetric_payoff_gap {n : ℕ} (a b k : ℝ) (hb : 0 < b) (i : Fin n) (x : ℝ) :
    profit a b k i (fun _ => symmetricQuantity n a b k) -
      profit a b k i (Function.update (fun _ => symmetricQuantity n a b k) i x) =
        b * (x - symmetricQuantity n a b k) ^ 2 := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  have htotal : (∑ j, Function.update (fun _ : Fin n => symmetricQuantity n a b k) i x j) =
      x + ((n : ℝ) - 1) * symmetricQuantity n a b k := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have heq : (∑ j ∈ Finset.univ.erase i,
        Function.update (fun _ : Fin n => symmetricQuantity n a b k) i x j) =
        ∑ _j ∈ Finset.univ.erase i, symmetricQuantity n a b k := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [heq]
    simp only [Function.update_self, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  simpa only [profit, Function.update_self, htotal, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using symmetricQuantity_payoff_gap n a b k hb x

/-- The auxiliary symmetric profile is Nash under `0 < b`, without assuming `k ≤ a`. -/
theorem unconstrained_symmetricProfile_isNash (n : ℕ) (a b k : ℝ) (hb : 0 < b) :
    (unconstrainedGame n a b k).IsNash (fun _ => symmetricQuantity n a b k) := by
  rw [StrategicGame.isNash_iff]
  intro i x
  have h := symmetric_payoff_gap a b k hb i x
  have hnonneg := mul_nonneg hb.le (sq_nonneg (x - symmetricQuantity n a b k))
  change profit a b k i (Function.update (fun _ => symmetricQuantity n a b k) i x) ≤
    profit a b k i (fun _ => symmetricQuantity n a b k)
  linarith

/-- The symmetric profile in the economic game, under its feasibility hypotheses. -/
def symmetricProfile (n : ℕ) (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) :
    Fin n → {q : ℝ // 0 ≤ q} :=
  fun _ => ⟨symmetricQuantity n a b k, symmetricQuantity_nonneg n a b k hb hk⟩

/-- Restricting the auxiliary game to nonnegative quantities preserves this feasible equilibrium. -/
theorem symmetricProfile_isNash (n : ℕ) (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) :
    (game n a b k).IsNash (symmetricProfile n a b k hb hk) :=
  (unconstrained_symmetricProfile_isNash n a b k hb).comapActions
    (fun _ (q : {q : ℝ // 0 ≤ q}) => q.val)

/-- With weakly decreasing inverse demand and an intercept at most marginal cost,
the all-zero profile is Nash. -/
theorem zeroProfile_isNash (n : ℕ) (a b k : ℝ) (hb : 0 ≤ b) (hk : a ≤ k) :
    (game n a b k).IsNash (fun _ => ⟨0, le_rfl⟩) := by
  rw [StrategicGame.isNash_iff]
  intro i x
  let q : Fin n → {q : ℝ // 0 ≤ q} := Function.update (fun _ => ⟨0, le_rfl⟩) i x
  have hsum : 0 ≤ ∑ j, (q j).val := Finset.sum_nonneg fun j _ => (q j).property
  change profit a b k i (fun j => (q j).val) ≤ profit a b k i (fun _ => 0)
  simp only [profit, zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (q i).property
    (by linarith [mul_nonneg hb hsum])

/-- A symmetric Nash profile in the nonnegative game, including shutdown at `a ≤ k`. -/
def symmetricNashProfile (n : ℕ) (a b k : ℝ) (hb : 0 < b) : Fin n → {q : ℝ // 0 ≤ q} :=
  symmetricProfile n (max a k) b k hb (le_max_right a k)

/-- Each firm produces the symmetric quantity computed from the nonnegative demand margin. -/
theorem symmetricNashProfile_val (n : ℕ) (a b k : ℝ) (hb : 0 < b) (i : Fin n) :
    (symmetricNashProfile n a b k hb i).val = max (a - k) 0 / (b * ((n : ℝ) + 1)) := by
  change (max a k - k) / (b * ((n : ℝ) + 1)) = _
  rw [← max_sub_sub_right, sub_self]

/-- The symmetric nonnegative-quantity profile is Nash for any demand intercept and cost. -/
theorem symmetricNashProfile_isNash (n : ℕ) (a b k : ℝ) (hb : 0 < b) :
    (game n a b k).IsNash (symmetricNashProfile n a b k hb) := by
  by_cases hk : k ≤ a
  · convert symmetricProfile_isNash n a b k hb hk using 1
    funext i
    apply Subtype.ext
    simp [symmetricNashProfile_val, symmetricProfile, symmetricQuantity,
      max_eq_left (sub_nonneg.mpr hk)]
  · have hka := le_of_not_ge hk
    convert zeroProfile_isNash n a b k hb.le hka using 1
    funext i
    apply Subtype.ext
    simp [symmetricNashProfile_val, max_eq_right (sub_nonpos.mpr hka)]

/-- Profit of any firm at the symmetric stationary profile. Under `k ≤ a` this is
the payoff of the nonnegative-quantity Nash profile (`symmetricProfile_isNash`). -/
theorem symmetric_profit_eq {n : ℕ} (a b k : ℝ) (hb : 0 < b) (i : Fin n) :
    profit a b k i (fun _ => symmetricQuantity n a b k) =
      (a - k) ^ 2 / (b * ((n : ℝ) + 1) ^ 2) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [profit, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, symmetricQuantity]
  field_simp [ne_of_gt hb, hn]
  ring

/-- The two-firm case of the Cournot merger paradox: with at least one outsider
(`n + 3` firms before the merger), the merged firm's profit at the new symmetric Nash
profile is strictly less than the sum of the two merging firms' old profits.

The merger is an exogenous change in the number of independent quantity setters, with
unchanged inverse demand and constant marginal cost; there are no merger efficiencies.
This compares symmetric equilibria, not arbitrary equilibria or a full merger game.

Stephen W. Salant, Sheldon Switzer and Robert J. Reynolds (1983),
*Losses From Horizontal Merger: The Effects of an Exogenous Change in Industry Structure
on Cournot-Nash Equilibrium*, QJE 98(2), 185–199, §III.
https://doi.org/10.2307/1885620 -/
theorem symmetric_two_firm_merger_loss (n : ℕ) (a b k : ℝ)
    (hb : 0 < b) (hk : k < a) (merged : Fin (n + 2))
    (i j : Fin (n + 3)) :
    profit a b k merged (fun _ => symmetricQuantity (n + 2) a b k) <
      profit a b k i (fun _ => symmetricQuantity (n + 3) a b k) +
      profit a b k j (fun _ => symmetricQuantity (n + 3) a b k) := by
  simp only [symmetric_profit_eq a b k hb]
  push_cast
  rw [← add_div]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hgap : 0 < 2 * ((n : ℝ) + 3) ^ 2 - ((n : ℝ) + 4) ^ 2 := by
    nlinarith only [hn, sq_nonneg (n : ℝ)]
  have hmargin : 0 < (a - k) ^ 2 := pow_pos (sub_pos.mpr hk) 2
  have hscaled := mul_pos (mul_pos hmargin hb) hgap
  nlinarith only [hscaled]

/-- The signed profit change of an arbitrary coalition merging into one quantity
setter, holding demand and marginal cost fixed. There are `r` outsiders and `m`
coalition members before merger. The coalition is an actual finite set of firms,
so its pre-merger profit counts each participant once.

The factorization is the symmetric linear Cournot specialization of the merger
comparison in Salant, Switzer and Reynolds (1983), cited above. -/
theorem symmetric_merger_profit_gap (r m : ℕ) (a b k : ℝ) (hb : 0 < b)
    (coalition : Finset (Fin (r + m))) (hcard : coalition.card = m)
    (merged : Fin (r + 1)) :
    profit a b k merged (fun _ => symmetricQuantity (r + 1) a b k) -
      (∑ i ∈ coalition, profit a b k i (fun _ => symmetricQuantity (r + m) a b k)) =
      ((a - k) ^ 2 * ((m : ℝ) - 1) * ((m : ℝ) - ((r : ℝ) + 1) ^ 2)) /
        (b * ((r : ℝ) + (m : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) ^ 2) := by
  simp only [symmetric_profit_eq a b k hb, Finset.sum_const, hcard, nsmul_eq_mul]
  push_cast
  have hpre : (r : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
  have hpost : (r : ℝ) + 1 + 1 ≠ 0 := by positivity
  have hpost' : (r : ℝ) + 2 ≠ 0 := by positivity
  field_simp [ne_of_gt hb, hpre, hpost, hpost']
  ring

/-- Exact integer threshold for a strictly profitable merger of at least two firms:
the number of coalition members must exceed the square of one plus the number
of outsiders. Positive demand margin ensures strictness. Both compared profiles
are Nash by `symmetricProfile_isNash`. -/
theorem symmetric_merger_profitable_iff (r m : ℕ) (hm : 1 < m)
    (a b k : ℝ) (hb : 0 < b) (hk : k < a)
    (coalition : Finset (Fin (r + m))) (hcard : coalition.card = m)
    (merged : Fin (r + 1)) :
    (∑ i ∈ coalition, profit a b k i (fun _ => symmetricQuantity (r + m) a b k)) <
      profit a b k merged (fun _ => symmetricQuantity (r + 1) a b k) ↔
        (r + 1) ^ 2 < m := by
  have hg := symmetric_merger_profit_gap r m a b k hb coalition hcard merged
  have hm' : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp : 0 < (a - k) ^ 2 * ((m : ℝ) - 1) :=
    mul_pos (pow_pos (sub_pos.mpr hk) 2) (sub_pos.mpr hm')
  have hd : 0 < b * ((r : ℝ) + (m : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) ^ 2 :=
    by positivity
  constructor
  · intro h
    have hpos := sub_pos.mpr h
    rw [hg] at hpos
    by_contra! hbad
    have hbad' : (m : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by exact_mod_cast hbad
    have hnonpos := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hbad')) hd.le
    exact (not_lt_of_ge hnonpos) hpos
  · intro h
    have h' : ((r : ℝ) + 1) ^ 2 < (m : ℝ) := by exact_mod_cast h
    apply sub_pos.mp
    rw [hg]
    exact div_pos (mul_pos hp (sub_pos.mpr h')) hd

/-- At the exact threshold, the participants' combined profit is unchanged. For a
genuine merger with positive demand margin this is also necessary for break-even. -/
theorem symmetric_merger_break_even_iff (r m : ℕ) (hm : 1 < m)
    (a b k : ℝ) (hb : 0 < b) (hk : k < a)
    (coalition : Finset (Fin (r + m))) (hcard : coalition.card = m)
    (merged : Fin (r + 1)) :
    profit a b k merged (fun _ => symmetricQuantity (r + 1) a b k) =
      (∑ i ∈ coalition, profit a b k i (fun _ => symmetricQuantity (r + m) a b k)) ↔
        m = (r + 1) ^ 2 := by
  have hg := symmetric_merger_profit_gap r m a b k hb coalition hcard merged
  have hm' : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp : 0 < (a - k) ^ 2 * ((m : ℝ) - 1) :=
    mul_pos (pow_pos (sub_pos.mpr hk) 2) (sub_pos.mpr hm')
  have hd : 0 < b * ((r : ℝ) + (m : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) ^ 2 :=
    by positivity
  constructor
  · intro h
    have hz := sub_eq_zero.mpr h
    rw [hg] at hz
    have hprod : (a - k) ^ 2 * ((m : ℝ) - 1) *
        ((m : ℝ) - ((r : ℝ) + 1) ^ 2) = 0 := by
      have hc := div_mul_cancel₀
        ((a - k) ^ 2 * ((m : ℝ) - 1) * ((m : ℝ) - ((r : ℝ) + 1) ^ 2))
        hd.ne'
      rw [hz, zero_mul] at hc
      exact hc.symm
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hp.ne')
    exact_mod_cast heq
  · intro h
    have h' : (m : ℝ) = ((r : ℝ) + 1) ^ 2 := by exact_mod_cast h
    apply sub_eq_zero.mp
    rw [hg, sub_eq_zero.mpr h', mul_zero, zero_div]

/-- Comparing `symmetricNashProfile` before and after a merger of at least two firms,
the participants' combined profit rises exactly when the demand margin is positive and the
coalition size exceeds the square of one plus the number of outsiders. Inverse demand and
marginal cost are the same in both markets. -/
theorem symmetricNashProfile_merger_profitable_iff (r m : ℕ) (hm : 1 < m)
    (a b k : ℝ) (hb : 0 < b) (coalition : Finset (Fin (r + m))) (hcard : coalition.card = m)
    (merged : Fin (r + 1)) :
    (∑ i ∈ coalition, (game (r + m) a b k).payoff i (symmetricNashProfile (r + m) a b k hb)) <
      (game (r + 1) a b k).payoff merged (symmetricNashProfile (r + 1) a b k hb) ↔
        k < a ∧ (r + 1) ^ 2 < m := by
  by_cases hk : k < a
  · simpa [game, unconstrainedGame, symmetricNashProfile_val, symmetricQuantity,
      max_eq_left (sub_nonneg.mpr hk.le), hk] using
      symmetric_merger_profitable_iff r m hm a b k hb hk coalition hcard merged
  · have hmargin : a - k ≤ 0 := sub_nonpos.mpr (le_of_not_gt hk)
    simp [game, unconstrainedGame, profit, symmetricNashProfile_val, max_eq_right hmargin, hk]

end MathEconLib.Competition.Cournot
