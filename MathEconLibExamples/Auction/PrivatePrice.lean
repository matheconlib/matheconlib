/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.GameTheory.Strategic.Basic
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A private-price response game in a first-price auction

Bidders A and C see the same finite price signal; B sees an independent fair
binary type. Their values are 1, either 0 or 2, and 0, respectively. Ties favor
B over A over C. The strategy spaces allow all nonnegative real bids, including
losing overbids. This is the ex ante game of signal-contingent responses.

The prescribed profile is Nash iff the high type's gains pass a finite test
at the signal prices. The two-price example also computes a statistic of the
winner and price. This does not prove separation from every Bayes–Nash mixture.

## References

* Feldman, Lucier and Nisan (2016), *Correlated and Coarse Equilibria of
  Single-Item Auctions*, WINE, 131–144, [DOI](https://doi.org/10.1007/978-3-662-54110-4_10).
* Wang (2026), [A private price in a first-price auction](https://github.com/zianyan233/wine-private-price-beyond-bayes-nash),
  finite construction. Here deviations are expressed using the strategic-game API.
-/

@[expose] public noncomputable section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibExamples.Auction.PrivatePrice

/-- Nonnegative real bids, not restricted to the finite set of signal prices. -/
abbrev Bid := {x : ℝ // 0 ≤ x}

/-- The zero bid. -/
def zero : Bid := ⟨0, le_rfl⟩

/-- The unit bid. -/
def one : Bid := ⟨1, zero_le_one⟩

/-- B bids zero at the low type and one at the high type. -/
def enter (t : Bool) : Bid := if t then one else zero

/-- The two values of B. -/
def val (t : Bool) : ℝ := if t then 2 else 0

variable {S : Type} [Fintype S]

/-- Only B observes the type. The other two bidders observe the seed. -/
def plan (S : Type) (i : Fin 3) : Type := if i = 1 then Bool → Bid else S → Bid

/-- State payoff with deterministic tie priority B, then A, then C. -/
def pay (i : Fin 3) (v a b c : ℝ) : ℝ :=
  if i = 0 then (if b < a ∧ c ≤ a then 1 - a else 0)
  else if i = 1 then (if a ≤ b ∧ c ≤ b then v - b else 0)
  else if a < c ∧ b < c then -c else 0

/-- Strategic form before the independent type and seed are drawn. -/
def game (d : FinDist S) : StrategicGame (Fin 3) (plan S) ℝ where
  payoff i f := FinDist.uniform.expect fun t : Bool ↦
    d.expect fun s ↦ pay i (val t) ((f 0 : S → Bid) s).val
      ((f 1 : Bool → Bid) t).val ((f 2 : S → Bid) s).val

/-- A and C bid the recommended price, while B follows the type plan. -/
def follow (x : S → Bid) : (i : Fin 3) → plan S i
  | 0 => x
  | 1 => enter
  | 2 => x

/-- Expected payoff to B from bidding y against both price followers. -/
def gain (d : FinDist S) (x : S → Bid) (v : ℝ) (y : Bid) :=
  d.expect fun s ↦ if (x s).val ≤ y.val then v - y.val else 0

private lemma bool_mean (f : Bool → ℝ) :
    FinDist.uniform.expect f = (f false + f true) / 2 := by
  simp only [FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.card_bool, Fintype.sum_bool,
    smul_eq_mul, Nat.cast_ofNat]
  ring

variable (d : FinDist S) (x : S → Bid)

private lemma entrant (r : Bool → Bid) :
    (game d).payoff 1 (Function.update (follow x) 1 r) =
      (gain d x 0 (r false) + gain d x 2 (r true)) / 2 := by
  have a : Function.update (follow x) 1 r 0 = x := rfl
  have b : Function.update (follow x) 1 r 1 = r := Function.update_self _ _ _
  have c : Function.update (follow x) 1 r 2 = x := rfl
  simp only [game, bool_mean, a, b, c, pay, val, gain]
  norm_num

private lemma standard (h : ∀ s, (x s).val ≤ 1) :
    (game d).payoff 1 (follow x) = (1 : ℝ) / 2 := by
  have h1 : ∀ s, x s ≤ one := h
  simp [game, bool_mean, pay, follow, val, enter, h1, zero, FinDist.expect_const]
  norm_num [one]

/-- A cutoff test for the entire response game, with an arbitrary finite seed law. -/
theorem isNash_iff_cutoff (lo : ∀ s, 0 < (x s).val) (hi : ∀ s, (x s).val ≤ 1) :
    (game d).IsNash (follow x) ↔ ∀ y : Bid, gain d x 2 y ≤ 1 := by
  rw [StrategicGame.isNash_iff]
  have z : gain d x 0 zero = 0 := by simp [gain, zero, FinDist.expect_const]
  constructor
  · intro hn y
    have t := hn 1 (fun b : Bool => if b then y else zero)
    rw [entrant, standard d x hi] at t
    simp only [Bool.false_eq_true, ite_false, ite_true, z] at t
    linarith
  intro test i r
  fin_cases i
  · change S → Bid at r
    simp only [game]
    apply FinDist.expect_mono
    intro t
    apply FinDist.expect_mono
    intro s
    have l := lo s
    have h := hi s
    change pay 0 (val t) (r s).val (enter t).val (x s).val ≤
      pay 0 (val t) (x s).val (enter t).val (x s).val
    cases t <;> simp only [pay, enter, Bool.false_eq_true, ite_false, ite_true, one, zero]
    all_goals split_ifs <;> grind
  · change Bool → Bid at r
    change (game d).payoff 1 (Function.update (follow x) 1 r) ≤ (game d).payoff 1 (follow x)
    rw [entrant, standard d x hi]
    have b : gain d x 0 (r false) ≤ 0 := by
      calc
        _ ≤ d.expect (fun _ => (0:ℝ)) := by
          apply FinDist.expect_mono
          intro s
          split <;> linarith [(r false).property]
        _ = 0 := d.expect_const _
    linarith [test (r true)]
  · change S → Bid at r
    simp only [game]
    apply FinDist.expect_mono
    intro t
    apply FinDist.expect_mono
    intro s
    change pay 2 (val t) (x s).val (enter t).val (r s).val ≤
      pay 2 (val t) (x s).val (enter t).val (x s).val
    simp only [pay, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      ite_false, lt_self_iff_false, false_and]
    split <;> linarith [(r s).property]

/-- Checking every seed price suffices even when deviations range over all real bids.
Round a bid down to the largest price it beats or ties. If there is none it loses. -/
theorem isNash_iff_seed_bids (lo : ∀ s, 0 < (x s).val) (hi : ∀ s, (x s).val ≤ 1) :
    (game d).IsNash (follow x) ↔ ∀ s, gain d x 2 (x s) ≤ 1 := by
  rw [isNash_iff_cutoff d x lo hi]
  refine ⟨fun h s ↦ h (x s), fun h y ↦ ?_⟩
  let winners := Finset.univ.filter fun s ↦ (x s).val ≤ y.val
  by_cases hw : winners.Nonempty
  · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image winners (fun s ↦ (x s).val) hw
    have hy := (Finset.mem_filter.mp hj).2
    refine le_trans ?_ (h j)
    apply FinDist.expect_mono
    intro s
    have iff : (x s).val ≤ y.val ↔ (x s).val ≤ (x j).val :=
      ⟨fun hs ↦ hmax s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩), fun hs ↦ hs.trans hy⟩
    simp only [iff]
    split
    · exact sub_le_sub_left hy _
    · exact le_rfl
  · have lose (s : S) : ¬ (x s).val ≤ y.val :=
      fun hs ↦ hw ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
    simp [gain, lose, FinDist.expect_const]

/-- A two-price signal with prices one half and one. -/
def coin (r : Bool) : Bid := if r then one else ⟨1 / 2, by norm_num⟩

/-- A fair signal on the two prices passes the cutoff test. -/
theorem example_nash : (game FinDist.uniform).IsNash (follow coin) := by
  apply (isNash_iff_seed_bids _ _ (by intro s; cases s <;> norm_num [coin, one])
    (by intro s; cases s <;> norm_num [coin, one])).mpr
  intro s
  cases s <;> norm_num [gain, bool_mean, coin, one]

/-- A winner-price statistic. Evaluate B's surplus at value two regardless of type.
Neither the losing bids nor the private type are needed once winner and price are known. -/
def statistic (a b c : ℝ) : ℝ :=
  2 * max (pay 1 2 a b c) 0 - max (pay 0 2 a b c) 0

/-- The expected statistic at the fair two-price equilibrium. -/
theorem coin_statistic :
    (FinDist.uniform.expect fun t : Bool ↦ FinDist.uniform.expect fun s : Bool ↦
      statistic (coin s).val (enter t).val (coin s).val) = 7 / 8 := by
  norm_num [bool_mean, statistic, pay, coin, enter, zero, one]

end MathEconLibExamples.Auction.PrivatePrice
