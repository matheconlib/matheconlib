/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz, Bo Cowgill
-/
module

public import MathEconLib.Mechanism.FullSurplusExtraction
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.NormNum

/-!
# Full surplus extraction with two correlated bidders and no sale

Two bidders, `false` (bidder 0) and `true` (bidder 1), each have a binary type, `false` for 0 and
`true` for 1. Under `agreePrior q` the two types agree with probability `q`, with each type of
each bidder having probability one half. The main example takes `q = 3 / 4`, so the profile
weights are `(3, 1, 1, 3) / 8`.

Bidder 0 values the object at `-1` when bidder 1's type is 0 and at `1 + t₀` otherwise, so its
value depends on the opponent's type. Bidder 1 values it at `-2`. The efficient outcome keeps the
object when bidder 1's type is 0 and sells it to bidder 0 otherwise, for expected welfare `7 / 8`.
The public theorem `exists_fullSurplusExtraction_optionalSale` gives an efficient, Bayesian
incentive compatible mechanism with zero interim utility and expected revenue `7 / 8`.

The explicit mechanism charges each bidder its reported value of the efficient outcome plus `K`
times the lottery `1[report ≠ opponent type] - 1 / 4`. The unscaled charge has mean zero after a
truthful report and one half after a misreport. The mechanism is Bayesian incentive compatible
exactly when `K ≥ 3 / 2`. The largest base interim gain is `3 / 4`, from bidder 0 of type 1
reporting type 0, and the expected charge from each misreport is `K / 2`. At `K = 1` this bidder
gains exactly `1 / 4`.

Two checks on the hypotheses: under a product prior a bidder with two positive-mass types has two
equal conditional rows, so convex independence fails; and the diagonal prior `agreePrior 1` has
positive marginals and zero off-diagonal atoms, is convexly independent, and satisfies the
theorem without full support.

## References

Jacques Crémer and Richard P. McLean (1988), *Full Extraction of the Surplus in Bayesian and
Dominant Strategy Auctions*, *Econometrica* **56**(6), 1247–1257,
[JSTOR 1913096](https://www.jstor.org/stable/1913096).
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory.BayesianPrior
open MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

namespace MathEconLib.Examples.Mechanism.FullSurplusExtraction

/-- Each bidder has a binary type. -/
abbrev Θ : Bool → Type := fun _ ↦ Bool

/-! ### Binary priors with agreement probability `q` -/

/-- Agreeing profiles have mass `q / 2` each and disagreeing profiles `(1 - q) / 2`. -/
def agreeMass (q : ℝ) (θ : Profile Θ) : ℝ := if θ true = θ false then q / 2 else (1 - q) / 2

/-- The binary prior under which the two types agree with probability `q`. -/
def agreePrior (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : FinDist (Profile Θ) :=
  ⟨agreeMass q, fun θ ↦ by unfold agreeMass; split_ifs <;> linarith, by
    rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp [agreeMass, Equiv.boolArrowEquivProd]
    ring⟩

/-- Inserting a type into a constant opponent profile. -/
lemma insert_const_apply (i s b j : Bool) :
    insert (Θ := Θ) i s (fun _ ↦ b) j = if j = i then s else b := by
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- The one opponent of bidder `i`. -/
def other (i : Bool) : {j : Bool // j ≠ i} := ⟨!i, by cases i <;> decide⟩

/-- Each bidder has exactly one opponent. -/
instance (i : Bool) : Unique {j : Bool // j ≠ i} where
  default := other i
  uniq j := Subtype.ext (by obtain ⟨j, hj⟩ := j; cases i <;> cases j <;> simp_all [other])

/-- An opponent profile is the constant profile at the one opponent's type. -/
lemma opp_eq_const {i : Bool} (θo : OpponentProfile Θ i) : θo = fun _ ↦ θo (other i) := by
  funext j
  rw [Subsingleton.elim j (other i)]

/-- A sum over opponent profiles is a sum over the opponent's two types. -/
lemma sum_opponent {i : Bool} (g : OpponentProfile Θ i → ℝ) :
    ∑ θo, g θo = g (fun _ ↦ true) + g (fun _ ↦ false) := by
  rw [Fintype.sum_equiv (Equiv.funUnique {j : Bool // j ≠ i} Bool) g (fun b ↦ g (fun _ ↦ b))
    fun θo ↦ congrArg g (opp_eq_const θo), Fintype.sum_bool]

/-- A sum over profiles is a sum over bidder 0's and bidder 1's types. -/
lemma sum_profile (g : Profile Θ → ℝ) :
    ∑ θ, g θ = ∑ a : Bool, ∑ b : Bool, g (fun j ↦ if j then b else a) := by
  rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ congrArg g ?_
  funext j
  cases j <;> simp [Equiv.boolArrowEquivProd]

section Agree

variable {q : ℝ} {h0 : 0 ≤ q} {h1 : q ≤ 1}

/-- The mass of a profile under `agreePrior q`. -/
lemma agreePrior_apply (θ : Profile Θ) : agreePrior q h0 h1 θ = agreeMass q θ := rfl

/-- The mass of a profile with own type `s` and opponent type `b`. -/
lemma agreePrior_insert_const (i s b : Bool) :
    agreePrior q h0 h1 (insert i s (fun _ ↦ b)) = if s = b then q / 2 else (1 - q) / 2 := by
  change agreeMass q _ = _
  simp only [agreeMass, insert_const_apply]
  cases i <;> cases s <;> cases b <;> simp

/-- Each own type has marginal probability one half. -/
lemma marginalD_agreePrior (i s : Bool) : (agreePrior q h0 h1).marginalD i s = 1 / 2 := by
  rw [marginalD_eq_sum_insert, sum_opponent, agreePrior_insert_const, agreePrior_insert_const]
  cases s <;> simp <;> ring

/-- Every type of every bidder has positive marginal probability. -/
lemma marginalD_agreePrior_pos (i s : Bool) : 0 < (agreePrior q h0 h1).marginalD i s := by
  rw [marginalD_agreePrior]
  norm_num

/-- A bidder believes with probability `q` that the opponent shares its type. -/
lemma condBelief_agreePrior_const (i s b : Bool) :
    condBelief (agreePrior q h0 h1) i s (fun _ ↦ b) = if s = b then q else 1 - q := by
  rw [condBelief_apply_eq_div (agreePrior q h0 h1) i s (marginalD_agreePrior_pos i s)
      (fun _ ↦ b),
    agreePrior_insert_const, marginalD_agreePrior]
  split_ifs <;> ring

/-- Conditional expectations are two-term sums. -/
lemma expect_condBelief_agreePrior (i t : Bool) (g : OpponentProfile Θ i → ℝ) :
    (condBelief (agreePrior q h0 h1) i t).expect g =
      (if t = true then q else 1 - q) * g (fun _ ↦ true) +
        (if t = false then q else 1 - q) * g (fun _ ↦ false) := by
  rw [FinDist.expect_eq_sum, sum_opponent]
  simp only [smul_eq_mul, FinDist.pmf_eq_coe, condBelief_agreePrior_const]

/-- The lottery `1[report ≠ opponent type] - c` for bidder `i` and report `r`. -/
def lottery (c : ℝ) (i r : Bool) (θo : OpponentProfile Θ i) : ℝ :=
  (if θo (other i) = r then 0 else 1) - c

/-- With `c = 1 - q`, the lottery has mean zero at the reported type and mean `2 * q - 1` at the
other type. -/
theorem expect_lottery_agreePrior (i t r : Bool) :
    (condBelief (agreePrior q h0 h1) i t).expect (lottery (1 - q) i r) =
      if t = r then 0 else 2 * q - 1 := by
  rw [expect_condBelief_agreePrior]
  simp only [lottery]
  cases t <;> cases r <;> simp <;> ring

/-- Agreement with probability above one half makes the prior convexly independent: the lottery
`1[report ≠ opponent type] - (1 - q)` separates each type from the other. -/
theorem agreePrior_isConvexlyIndependent (hq : 1 / 2 < q) :
    IsConvexlyIndependent (agreePrior q h0 h1) := by
  intro i s
  have h := (FiniteMixture.not_isMixture_iff_exists_centered
    (fun t : {t : Bool // t ≠ s} ↦ condBelief (agreePrior q h0 h1) i t)
    (condBelief (agreePrior q h0 h1) i s)).mpr
    ⟨lottery (1 - q) i s, by simp [expect_lottery_agreePrior], fun t ↦ by
      simp only [expect_lottery_agreePrior, t.2, ↓reduceIte]
      linarith⟩
  simpa only [condBelief_pmf_of_pos _ i _ (marginalD_agreePrior_pos i _)] using h

end Agree

/-! ### Values, efficient outcome and the public theorem -/

/-- The correlated prior with weights `(3, 1, 1, 3) / 8`. -/
abbrev prior : FinDist (Profile Θ) := agreePrior (3 / 4) (by norm_num) (by norm_num)

/-- Bidder 0's value is `-1` when bidder 1's type is 0 and `1 + t₀` otherwise; bidder 1's value is
`-2`. -/
def value (i : Bool) (θ : Profile Θ) : ℝ :=
  if i then -2 else if θ true then 1 + (if θ false then 1 else 0) else -1

/-- Bidder 0's value depends on bidder 1's type. -/
example : value false (fun _ ↦ true) ≠ value false (fun j ↦ !j) := by
  norm_num [value]

/-- The single-object environment in which the seller may keep the object. -/
abbrev env : QuasilinearEnvironment Bool Θ (Option Bool) :=
  QuasilinearEnvironment.optionalSale value

/-- The efficient outcome: sell to bidder 0 when bidder 1's type is 1, and keep the object
otherwise. -/
def efficient (θ : Profile Θ) : Option Bool := if θ true then some false else none

/-- The efficient welfare: `1 + t₀` when bidder 1's type is 1, and zero otherwise. -/
def welfare (θ : Profile Θ) : ℝ := if θ true then 1 + (if θ false then 1 else 0) else 0

/-- The efficient outcome attains the efficient welfare. -/
theorem totalValue_efficient (θ : Profile Θ) : env.totalValue θ (efficient θ) = welfare θ := by
  rw [QuasilinearEnvironment.totalValue_optionalSale]
  unfold efficient welfare value
  cases θ true <;> simp

/-- Expected efficient welfare is `7 / 8`. -/
theorem expect_welfare : prior.expect welfare = 7 / 8 := by
  rw [FinDist.expect_eq_sum, sum_profile]
  simp only [FinDist.pmf_eq_coe, agreePrior_apply, agreeMass, welfare, Fintype.sum_bool,
    smul_eq_mul]
  norm_num

/-- Any outcome that weakly beats keeping the object and every sale has the efficient welfare. -/
theorem elim_eq_welfare {θ : Profile Θ} {o : Option Bool} (h0 : 0 ≤ o.elim 0 (value · θ))
    (hj : ∀ j, value j θ ≤ o.elim 0 (value · θ)) : o.elim 0 (value · θ) = welfare θ := by
  have hf := hj false
  unfold welfare
  rcases o with _ | _ | _ <;> cases ht : θ true <;> cases hs : θ false <;>
    simp [value, ht, hs] at hf h0 ⊢ <;> linarith

/-- Crémer–McLean in the example: the public theorem gives an efficient, Bayesian incentive
compatible mechanism with zero interim utility and expected revenue `7 / 8`. -/
theorem exists_fullSurplusExtraction_example :
    ∃ M : DirectMechanism Bool Θ (Option Bool),
      IsTotalValueMaximizingOn env M Set.univ ∧
      IsBIC env M prior.toMeasure (finDistBeliefs prior) ∧
      (∀ i s, interimUtility env M prior.toMeasure (finDistBeliefs prior) i s s = 0) ∧
      prior.expect M.revenue = 7 / 8 := by
  obtain ⟨M, hmax, h0, hj, hbic, hzero, hrev⟩ :=
    exists_fullSurplusExtraction_optionalSale value (d := prior) marginalD_agreePrior_pos
      (agreePrior_isConvexlyIndependent (by norm_num))
  refine ⟨M, hmax, hbic, hzero, ?_⟩
  rw [hrev, ← expect_welfare]
  exact congrArg prior.expect (funext fun θ ↦ elim_eq_welfare (h0 θ) (hj θ))

/-! ### Explicit charges and the scale -/

/-- Bo's lottery `1[report ≠ opponent type] - 1 / 4`. -/
abbrev charge : ∀ i, Θ i → OpponentProfile Θ i → ℝ := lottery (1 - 3 / 4)

/-- The charge at report `r` has mean zero under the belief of type `r` and mean one half under
the belief of the other type. -/
theorem expect_charge (i t r : Bool) :
    (condBelief prior i t).expect (charge i r) = if t = r then 0 else 1 / 2 := by
  rw [expect_lottery_agreePrior]
  norm_num

/-- Every charge has mean zero at its own type. -/
theorem expect_charge_self (i s : Bool) : (condBelief prior i s).expect (charge i s) = 0 := by
  simp [expect_charge]

/-- The base mechanism selects the efficient outcome and charges each bidder its reported value. -/
abbrev baseMechanism : DirectMechanism Bool Θ (Option Bool) := chargeReportedValue env efficient

/-- Under the base mechanism, bidder 0 gains `t₀ - r` from report `r` when bidder 1's type is 1,
and bidder 1 gains nothing; so no misreport gains more than one. -/
theorem utility_baseMechanism_le (i s r : Bool) (θo : OpponentProfile Θ i) :
    env.utility baseMechanism i (insert i s θo) (insert i r θo) ≤
      env.utility baseMechanism i (insert i s θo) (insert i s θo) + 1 := by
  rw [utility_chargeReportedValue_self, zero_add, opp_eq_const θo]
  generalize θo (other i) = b
  simp only [QuasilinearEnvironment.utility, chargeReportedValue,
    QuasilinearEnvironment.optionalSale, efficient, value, insert_const_apply]
  cases i <;> cases s <;> cases r <;> cases b <;> norm_num

/-- Bidder 0's base interim utility is its gain on sale times the sale probability.
Bidder 1 has zero utility under every report. -/
private theorem interimUtility_baseMechanism (i s r : Bool) :
    interimUtility env baseMechanism prior.toMeasure (finDistBeliefs prior) i s r =
      if i then 0
      else (if s then 3 / 4 else 1 / 4) * ((if s then 1 else 0) - (if r then 1 else 0)) := by
  rw [interimUtility_finDistBeliefs, expect_condBelief_agreePrior]
  simp only [QuasilinearEnvironment.utility, chargeReportedValue,
    QuasilinearEnvironment.optionalSale, efficient, value, insert_const_apply]
  cases i <;> cases s <;> cases r <;> norm_num

/-- The explicit mechanism: the base mechanism with the charges scaled by `K`. -/
abbrev lotteryMechanism (K : ℝ) : DirectMechanism Bool Θ (Option Bool) :=
  withLotteries baseMechanism K charge

/-- The explicit mechanism is Bayesian incentive compatible exactly when the scale is at least
`3 / 2`, enough to offset the largest base interim gain of `3 / 4`. -/
theorem isBIC_lotteryMechanism_iff (K : ℝ) :
    IsBIC env (lotteryMechanism K) prior.toMeasure (finDistBeliefs prior) ↔ 3 / 2 ≤ K := by
  rw [lotteryMechanism, isBIC_withLotteries_iff expect_charge_self]
  constructor
  · intro h
    have hgain := h false true false (by decide)
    norm_num [interimUtility_baseMechanism, expect_charge] at hgain
    linarith
  · intro hK i s r hsr
    rw [expect_charge, if_neg hsr]
    calc
      _ ≤ (3 / 4 : ℝ) := by
        cases i <;> cases s <;> cases r <;> norm_num [interimUtility_baseMechanism]
      _ ≤ _ := by linarith

/-- At scale 2, gain bound one against margin one half, the explicit mechanism is Bayesian
incentive compatible. -/
theorem isBIC_lotteryMechanism_two :
    IsBIC env (lotteryMechanism 2) prior.toMeasure (finDistBeliefs prior) :=
  isBIC_withLotteries utility_baseMechanism_le expect_charge_self fun i r s hsr ↦ by
    simp only [expect_charge, hsr, ↓reduceIte]
    norm_num

/-- Every type of the explicit mechanism has zero interim utility. -/
theorem interimUtility_lotteryMechanism_self (K : ℝ) (i s : Bool) :
    interimUtility env (lotteryMechanism K) prior.toMeasure (finDistBeliefs prior) i s s = 0 := by
  rw [interimUtility_withLotteries_self expect_charge_self, interimUtility_finDistBeliefs]
  simp only [utility_chargeReportedValue_self, FinDist.expect_const]

/-- The explicit mechanism's expected revenue is the expected efficient welfare `7 / 8`. -/
theorem expect_revenue_lotteryMechanism (K : ℝ) :
    prior.expect (lotteryMechanism K).revenue = 7 / 8 := by
  rw [expect_revenue_withLotteries expect_charge_self, ← expect_welfare]
  exact congrArg prior.expect (funext fun θ ↦ (revenue_chargeReportedValue env efficient θ).trans
    (totalValue_efficient θ))

/-- At scale 1, bidder 0 of type 1 reporting type 0 gets interim utility `1 / 4`: it expects to
save one on the three-quarter event that bidder 1's type is 1, and pays one half in charges. -/
theorem interimUtility_lotteryMechanism_one_deviation :
    interimUtility env (lotteryMechanism 1) prior.toMeasure (finDistBeliefs prior)
      false true false = 1 / 4 := by
  rw [interimUtility_withLotteries, interimUtility_baseMechanism, expect_charge]
  norm_num

/-- So scale 1 is too small: the explicit mechanism is not Bayesian incentive compatible. -/
theorem not_isBIC_lotteryMechanism_one :
    ¬ IsBIC env (lotteryMechanism 1) prior.toMeasure (finDistBeliefs prior) := by
  intro h
  have hbic := h.bic false true (Set.mem_univ _) false (Set.mem_univ _)
  rw [interimUtility_lotteryMechanism_self, interimUtility_lotteryMechanism_one_deviation] at hbic
  norm_num at hbic

/-! ### Product and diagonal checks -/

/-- Under the independent uniform prior, a bidder's two types have positive mass and equal
conditional rows, so the product prior is not convexly independent. -/
theorem not_isConvexlyIndependent_uniform :
    ¬ IsConvexlyIndependent (FinDist.productD fun _ : Bool ↦ (FinDist.uniform : FinDist Bool)) :=
  not_isConvexlyIndependent_productD _ (i := false) (s := true) (t := false) (by decide)
    (by simp) (by simp)

/-- The diagonal prior: the two types are equal with probability one. -/
abbrev diagonal : FinDist (Profile Θ) := agreePrior 1 zero_le_one le_rfl

/-- The diagonal prior has positive marginals. -/
example (i s : Bool) : 0 < diagonal.marginalD i s := marginalD_agreePrior_pos i s

/-- The diagonal prior has zero mass on disagreeing profiles, so it lacks full support. -/
example : diagonal (fun j ↦ j) = 0 := by
  rw [agreePrior_apply]
  norm_num [agreeMass]

/-- The diagonal prior is convexly independent. -/
theorem diagonal_isConvexlyIndependent : IsConvexlyIndependent diagonal :=
  agreePrior_isConvexlyIndependent (by norm_num)

/-- The public theorem applies to the diagonal prior although it lacks full support. -/
example : ∃ M : DirectMechanism Bool Θ (Option Bool),
    IsTotalValueMaximizingOn env M Set.univ ∧
    IsBIC env M diagonal.toMeasure (finDistBeliefs diagonal) ∧
    (∀ i s, interimUtility env M diagonal.toMeasure (finDistBeliefs diagonal) i s s = 0) ∧
    diagonal.expect M.revenue = diagonal.expect welfare := by
  obtain ⟨M, hmax, h0, hj, hbic, hzero, hrev⟩ :=
    exists_fullSurplusExtraction_optionalSale value marginalD_agreePrior_pos
      diagonal_isConvexlyIndependent
  refine ⟨M, hmax, hbic, hzero, ?_⟩
  rw [hrev]
  exact congrArg diagonal.expect (funext fun θ ↦ elim_eq_welfare (h0 θ) (hj θ))

end MathEconLib.Examples.Mechanism.FullSurplusExtraction
