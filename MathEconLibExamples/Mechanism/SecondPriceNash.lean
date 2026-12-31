/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Mechanism.SecondPricePivot
public import MathEconLib.Mechanism.Core.Strategic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact Nash conditions in the native two-bidder second-price auction

At fixed true values, the existing Clarke-pivot mechanism induces the native
strategic bidding game. Its tie rule awards the object to bidder zero.
Truthful bidding already follows from the native DSIC theorem. We instead
compute the exact unilateral improvement available at any bid profile,
characterize all Nash profiles, and transfer the characterization to finite
integer bid menus containing the true values. In particular, a Nash
equilibrium need not allocate efficiently.
-/

@[expose] public section

namespace MathEconLib.Examples.Mechanism.SecondPriceNash

open MathEconLib.Mechanism
open MathEconLib.GameTheory
open SecondPricePivot
open scoped NNReal

/-- The native utility game of the existing pivot auction at fixed types. -/
noncomputable def biddingGame (θ : Fin 2 → ℝ≥0) :
    StrategicGame (Fin 2) (fun _ => ℝ≥0) ℝ :=
  environment.utilityGame auction θ

private theorem other_ne_self (i : Fin 2) : other i ≠ i := by
  fin_cases i <;> decide

private theorem winner_eq_other (i : Fin 2) (b : Fin 2 → ℝ≥0)
    (h : winner b ≠ i) : winner b = other i := by
  generalize hw : winner b = w at h ⊢
  fin_cases i <;> fin_cases w <;> simp_all [other]

/-- The native tie rule always selects a weakly highest bid. -/
theorem winner_bid_ge (b : Fin 2 → ℝ≥0) (i : Fin 2) : b i ≤ b (winner b) := by
  by_cases h : b 1 ≤ b 0
  · rw [winner, ite_eq_left h]
    fin_cases i
    · exact le_rfl
    · exact h
  · rw [winner, ite_eq_right h]
    fin_cases i
    · exact (lt_of_not_ge h).le
    · exact le_rfl

/-- Native quasilinear payoff: winning yields true value minus the opposing bid;
losing yields zero, also at ties. -/
theorem bidding_payoff (θ b : Fin 2 → ℝ≥0) (i : Fin 2) :
    (biddingGame θ).payoff i b =
      if winner b = i then (θ i : ℝ) - (b (other i) : ℝ) else 0 := by
  change environment.utility auction i θ b = _
  rw [environment.utility_eq_value_sub_payment, SecondPricePivot.payment]
  change (if winner b = i then (θ i : ℝ) else 0) -
    (if winner b = i then (b (other i) : ℝ) else 0) = _
  split <;> simp_all

/-- A truthful unilateral action attains the best possible payoff, exactly the positive
part of true value minus the opponent's bid; no generic strictness assumption is needed. -/
theorem truthful_payoff_max (θ b : Fin 2 → ℝ≥0) (i : Fin 2) :
    (biddingGame θ).payoff i (Function.update b i (θ i)) =
      max 0 ((θ i : ℝ) - (b (other i) : ℝ)) := by
  let r := Function.update b i (θ i)
  have hi : r i = θ i := Function.update_self ..
  have ho : r (other i) = b (other i) := Function.update_of_ne (other_ne_self i) ..
  rw [bidding_payoff]
  change (if winner r = i then (θ i : ℝ) - (r (other i) : ℝ) else 0) = _
  by_cases hw : winner r = i
  · have h := winner_bid_ge r (other i)
    rw [hw, hi, ho] at h
    rw [ite_eq_left hw, ho, max_eq_right]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · have h := winner_bid_ge r i
    rw [winner_eq_other i r hw, hi, ho] at h
    rw [ite_eq_right hw, max_eq_left]
    exact sub_nonpos.mpr (by exact_mod_cast h)

/-- No action can improve on the truthful unilateral payoff (using the native
pivot DSIC certificate, not a fresh truthfulness proof). -/
theorem payoff_le_truthful (θ b : Fin 2 → ℝ≥0) (i : Fin 2) (s : ℝ≥0) :
    (biddingGame θ).payoff i (Function.update b i s) ≤
      (biddingGame θ).payoff i (Function.update b i (θ i)) := by
  have h := isDSIC i θ (Function.update b i s)
  simpa only [Function.update_idem, biddingGame, QuasilinearEnvironment.utilityGame_payoff]
    using h

/-- The best-response regret is attained by truth and is exactly the difference
between the positive-part payoff and the current native payoff. -/
theorem exact_regret (θ b : Fin 2 → ℝ≥0) (i : Fin 2) :
    IsGreatest (Set.range fun s : ℝ≥0 =>
      (biddingGame θ).payoff i (Function.update b i s) - (biddingGame θ).payoff i b)
      (max 0 ((θ i : ℝ) - (b (other i) : ℝ)) - (biddingGame θ).payoff i b) := by
  refine ⟨⟨θ i, by simp only [truthful_payoff_max]⟩, ?_⟩
  rintro _ ⟨s, rfl⟩
  rw [← truthful_payoff_max]
  exact sub_le_sub_right (payoff_le_truthful θ b i s) _

/-- It is enough to test one unilateral deviation per bidder, namely the truthful bid. -/
theorem nash_iff_truthful_test (θ b : Fin 2 → ℝ≥0) :
    (biddingGame θ).IsNash b ↔ ∀ i,
      (biddingGame θ).payoff i (Function.update b i (θ i)) ≤ (biddingGame θ).payoff i b := by
  rw [StrategicGame.isNash_iff]
  constructor
  · intro h i
    exact h i (θ i)
  · intro h i s
    exact (payoff_le_truthful θ b i s).trans (h i)

/-- Exact classification of *all* pure Nash bid profiles. Winners must not
overpay their true values, and losers must not value the good above the
winning bid. Weak inequalities include ties and zero values. -/
theorem nash_iff_price_thresholds (θ b : Fin 2 → ℝ≥0) :
    (biddingGame θ).IsNash b ↔ ∀ i,
      (winner b = i → b (other i) ≤ θ i) ∧ (winner b ≠ i → θ i ≤ b (other i)) := by
  rw [nash_iff_truthful_test]
  constructor
  · intro h i
    have hi := h i
    rw [truthful_payoff_max, bidding_payoff] at hi
    constructor
    · intro hw
      rw [ite_eq_left hw] at hi
      have hz := (le_max_left 0 ((θ i : ℝ) - (b (other i) : ℝ))).trans hi
      exact_mod_cast (sub_nonneg.mp hz)
    · intro hw
      rw [ite_eq_right hw] at hi
      have hz := (le_max_right 0 ((θ i : ℝ) - (b (other i) : ℝ))).trans hi
      exact_mod_cast (sub_nonpos.mp hz)
  · intro h i
    rw [truthful_payoff_max, bidding_payoff]
    by_cases hw : winner b = i
    · have hz : 0 ≤ (θ i : ℝ) - (b (other i) : ℝ) := sub_nonneg.mpr (by
        exact_mod_cast (h i).1 hw)
      rw [ite_eq_left hw, max_eq_right hz]
    · have hz : (θ i : ℝ) - (b (other i) : ℝ) ≤ 0 := sub_nonpos.mpr (by
        exact_mod_cast (h i).2 hw)
      rw [ite_eq_right hw, max_eq_left hz]

/-- Truth is a Nash profile by the existing DSIC-to-Nash bridge. -/
theorem truthful_nash (θ : Fin 2 → ℝ≥0) : (biddingGame θ).IsNash θ :=
  DirectMechanism.IsDSIC.isNash environment auction isDSIC θ

/-- Restrict the native bidding game to the finite menu of integer bids
0 through (B), with truthful integer values in that same menu. -/
noncomputable def finiteGame (B : ℕ) (θ : Fin 2 → Fin (B + 1)) :
    StrategicGame (Fin 2) (fun _ => Fin (B + 1)) ℝ :=
  (biddingGame (fun i => (θ i).val)).comapActions (fun _ s => (s.val : ℝ≥0))

private theorem cast_update {B : ℕ} (b : Fin 2 → Fin (B + 1)) (i : Fin 2)
    (s : Fin (B + 1)) :
    (fun j => ((Function.update b i s j).val : ℝ≥0)) =
      Function.update (fun j => ((b j).val : ℝ≥0)) i (s.val : ℝ≥0) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h]

/-- Since the truthful best response is available in the finite menu,
restriction creates no additional Nash profiles beyond the unrestricted game. -/
theorem finite_nash_iff (B : ℕ) (θ b : Fin 2 → Fin (B + 1)) :
    (finiteGame B θ).IsNash b ↔
      (biddingGame (fun i => (θ i).val)).IsNash (fun i => (b i).val) := by
  constructor
  · intro h
    apply (nash_iff_truthful_test _ _).2
    intro i
    have hi := (StrategicGame.isNash_iff _ _).1 h i (θ i)
    simpa only [finiteGame, StrategicGame.comapActions_payoff, cast_update] using hi
  · intro h
    exact h.comapActions (fun _ (s : Fin (B + 1)) => (s.val : ℝ≥0))

/-- Both players can bid their actual finite-menu values in equilibrium. -/
theorem finite_truthful_nash (B : ℕ) (θ : Fin 2 → Fin (B + 1)) :
    (finiteGame B θ).IsNash θ :=
  (finite_nash_iff B θ θ).2 (truthful_nash _)

/-- True values two and one; bids zero and three. The low-value bidder wins. -/
theorem inefficient_finite_nash :
    (finiteGame 3 (![2, 1] : Fin 2 → Fin 4)).IsNash (![0, 3] : Fin 2 → Fin 4) := by
  apply (finite_nash_iff 3 _ _).2
  rw [nash_iff_price_thresholds]
  intro i
  fin_cases i <;> norm_num [winner, other]

/-- In the preceding equilibrium, the wrong bidder receives the good and
the realized welfare is strictly below the truthful allocation. -/
theorem inefficient_finite_nash_welfare :
    winner (fun i => ((![0, 3] : Fin 2 → Fin 4) i).val) = 1 ∧
    environment.totalValue (fun i => ((![2, 1] : Fin 2 → Fin 4) i).val) 1 <
      environment.totalValue (fun i => ((![2, 1] : Fin 2 → Fin 4) i).val) 0 := by
  rw [totalValue_eq, totalValue_eq]
  norm_num [winner]

/-- Distinct truthful and inefficient pure equilibria coexist in the finite game. -/
theorem finite_nash_not_unique :
    ∃ a b : Fin 2 → Fin 4, a ≠ b ∧
      (finiteGame 3 (![2, 1] : Fin 2 → Fin 4)).IsNash a ∧
      (finiteGame 3 (![2, 1] : Fin 2 → Fin 4)).IsNash b := by
  refine ⟨![2, 1], ![0, 3], ?_, finite_truthful_nash _ _, inefficient_finite_nash⟩
  intro h
  have h₀ := congrFun h (0 : Fin 2)
  norm_num at h₀

/-- A top tie may be a Nash equilibrium; bidder zero wins by the actual native tie rule. -/
theorem tie_nash :
    (finiteGame 3 (![3, 2] : Fin 2 → Fin 4)).IsNash (![2, 2] : Fin 2 → Fin 4) ∧
    winner (fun i => ((![2, 2] : Fin 2 → Fin 4) i).val) = 0 := by
  constructor
  · apply (finite_nash_iff 3 _ _).2
    rw [nash_iff_price_thresholds]
    intro i
    fin_cases i <;> norm_num [winner, other]
  · norm_num [winner]

end MathEconLib.Examples.Mechanism.SecondPriceNash
