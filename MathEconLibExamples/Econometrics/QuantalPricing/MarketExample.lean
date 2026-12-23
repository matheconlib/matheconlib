/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.MixedLogit
public import MathEconLibExamples.Econometrics.QuantalPricing.Lambert
public import MathEconLibExamples.Econometrics.QuantalPricing.BranchCount
public import MathEconLibExamples.Econometrics.QuantalPricing.TurningPoint
import Mathlib.Tactic

/-!
# The same automobile demand evaluator under different supply rules

A one-draw specialization of the mixed-logit evaluator has two firms and a unit
outside attraction. With price coefficient log 2 and intercept 5 log 2 the two
feasible prices induce attractions 4 and 2. All results below use this market.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing.Duopoly

/-- Each firm sells a single product and chooses 3 or 4. -/
def market : Market Bool Unit Unit (fun _ ↦ Bool) where
  price _ a _ := actionPrice a
  base _ := 5 * Real.log 2
  taste _ _ := 0
  alpha _ := Real.log 2
  weight _ := 1
  size := 1
  alpha_pos _ := Real.log_pos (by norm_num)
  weight_nonneg _ := zero_le_one
  weight_sum := by simp
  size_pos := one_pos

private theorem attraction_eq (s : Bool → Bool) (i : Bool) :
    Real.exp (market.base (i, ()) + market.adjustment s () (i, ())) = actionAttraction (s i) := by
  simp only [market, Market.adjustment]
  cases h : s i
  · norm_num [actionPrice, actionAttraction]
    rw [show 5 * Real.log 2 + -(Real.log 2 * 3) = Real.log 2 + Real.log 2 by ring,
      Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · norm_num [actionPrice, actionAttraction]
    rw [show 5 * Real.log 2 + -(Real.log 2 * 4) = Real.log 2 by ring,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- Evaluating BLP demand at all four portfolios gives exactly the duopoly profit table. -/
theorem market_earnings :
    market.earnings (fun _ _ ↦ 1) = fun i s ↦ profit (s i) (s (!i)) := by
  funext i s
  rw [Market.earnings_eq]
  simp only [Fintype.sum_unique, Market.quantity_eq, Fintype.sum_prod_type,
    Fintype.sum_bool, show (default : Unit) = () by rfl, attraction_eq]
  change ((actionPrice (s i) : ℝ) - 1) *
    (1 * (1 * actionAttraction (s i) / (1 + (actionAttraction (s true) +
      actionAttraction (s false))))) = _
  cases i <;> simp [profit, add_assoc, add_comm, mul_div_assoc, add_left_comm]

/-- The two constant price profiles are each optimal under exact grid pricing. -/
theorem two_bertrand (a : Bool) :
    (market.bertrand (fun _ _ ↦ 1)).Equilibrium (fun _ ↦ a) := by
  rw [Market.bertrand_iff, market_earnings]
  intro i b
  cases i <;> cases b <;> cases a <;>
    norm_num [profit, actionAttraction, actionPrice, Function.update]

/-- Joint control uniquely selects two high prices. Independent firms also
sustain the two low prices. Both claims use the same sales and costs. -/
theorem joint_high_iff (s : Bool → Bool) :
    (market.joint (fun _ _ ↦ 1)).Equilibrium s ↔ s = fun _ ↦ true := by
  rw [Market.joint_iff, market_earnings]
  constructor
  · intro h
    specialize h (fun _ ↦ true)
    cases h₀ : s false <;> cases h₁ : s true <;>
      norm_num [Fintype.sum_bool, h₀, h₁, profit, actionAttraction, actionPrice] at h
    funext i
    cases i <;> assumption
  · rintro rfl y
    cases h₀ : y false <;> cases h₁ : y true <;>
      norm_num [Fintype.sum_bool, h₀, h₁, profit, actionAttraction, actionPrice]

/-- Reuse precisely the same profit table under entropy regularization. -/
theorem market_qre_iff {τ : ℝ} (ht : 0 < τ) (p : Profile (fun _ : Bool ↦ Bool)) :
    (market.pricing (fun _ _ ↦ 1) (fun _ ↦ τ)).Equilibrium p ↔
      reply duopolyPayoff (fun _ ↦ τ) p = p := by
  rw [Market.qre_iff _ _ (fun _ ↦ ht), market_earnings, duopolyPayoff_eq_deviations]

/-- A single scalar equation describes all equilibrium *profiles* of this pricing game. -/
theorem market_pair_iff {τ : ℝ} (ht : 0 < τ) (p : Profile (fun _ : Bool ↦ Bool)) :
    (market.pricing (fun _ _ ↦ 1) (fun _ ↦ τ)).Equilibrium p ↔
      ∃ x, IsQREPair τ x x ∧ p = duopolyProfile x x := by
  rw [market_qre_iff ht]
  constructor
  · intro hp
    have hs : ∀ i, Simplex (p i) := by rw [← hp]; exact reply_simplex _ _ _
    have h := reply_fixed_isQREPair hp
    have he := ((pair_iff_lambert ht _ _).mp h).1
    refine ⟨p false true, ?_, (profile_eq_duopolyProfile hs).trans ?_⟩
    · exact he.symm ▸ h
    · rw [he]
  · rintro ⟨x, hx, rfl⟩
    exact (isQREPair_iff_reply _ _ _).mp hx

/-- Analytical correspondence. Each real branch gives an equilibrium and every
equilibrium is obtained, without selecting a root or assuming contraction. -/
theorem market_qre_lambert_iff {τ : ℝ} (ht : 0 < τ) (p : Profile (fun _ : Bool ↦ Bool)) :
    (market.pricing (fun _ _ ↦ 1) (fun _ ↦ τ)).Equilibrium p ↔
      ∃ z ∈ rLambert (Real.exp (intercept τ)) (-(Real.exp (intercept τ)) * slope τ),
        p = duopolyProfile (-z / slope τ) (-z / slope τ) := by
  rw [market_pair_iff ht]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨_, z, hz, h⟩ := (pair_iff_lambert ht _ _).mp hx
    exact ⟨z, hz, by rw [h]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, (pair_iff_lambert ht _ _).mpr ⟨rfl, z, hz, rfl⟩, rfl⟩

/-- No probability profile is lost when testing uniqueness in two scalar coordinates. -/
theorem market_unique_iff_pair {τ : ℝ} (ht : 0 < τ) :
    (∃! p, (market.pricing (fun _ _ ↦ 1) (fun _ ↦ τ)).Equilibrium p) ↔
      ∃! v : ℝ × ℝ, IsQREPair τ v.1 v.2 := by
  obtain ⟨x, hx⟩ := exists_symmetric_qre τ
  have hm := (market_pair_iff ht _).mpr ⟨x, hx, rfl⟩
  constructor
  · rintro ⟨p, _, hp⟩
    refine ⟨(x, x), hx, ?_⟩
    rintro ⟨a, b⟩ h
    change IsQREPair τ a b at h
    have hab := qre_pair_symmetric ht h
    subst b
    have eq := (hp _ ((market_pair_iff ht _).mpr ⟨a, h, rfl⟩)).trans (hp _ hm).symm
    have ha : a = x := congrFun (congrFun eq false) true
    rw [ha]
  · rintro ⟨w, _, hw⟩
    refine ⟨duopolyProfile x x, hm, ?_⟩
    intro p hp
    obtain ⟨y, hy, rfl⟩ := (market_pair_iff ht p).mp hp
    have h := (hw (y, y) hy).trans (hw (x, x) hx).symm
    rw [show y = x from congrArg Prod.fst h]

/-- Uniqueness beyond the sufficient region for the global contraction test. -/
theorem market_unique {τ : ℝ} (ht : 1 / 63 < τ) :
    ∃! p, (market.pricing (fun _ _ ↦ 1) (fun _ ↦ τ)).Equilibrium p :=
  (market_unique_iff_pair (by linarith : 0 < τ)).mpr (unique_pair_via_lambert ht)

/-- At this positive noise level the very same market has three distinct profiles. -/
theorem market_exactly_three : ∃ x y z : ℝ, x < y ∧ y < z ∧
    ∀ p, (market.pricing (fun _ _ ↦ 1) (fun _ ↦ 1 / 100)).Equilibrium p ↔
      p = duopolyProfile x x ∨ p = duopolyProfile y y ∨ p = duopolyProfile z z := by
  obtain ⟨x, y, z, hxy, hyz, he⟩ := exactly_three_low_noise_pairs
  refine ⟨x, y, z, hxy, hyz, fun p ↦ ?_⟩
  rw [market_pair_iff (by norm_num : (0 : ℝ) < 1 / 100)]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases ((he _ _).mp ha).2 with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨x, (he x x).mpr (by simp), rfl⟩
    · exact ⟨y, (he y y).mpr (by simp), rfl⟩
    · exact ⟨z, (he z z).mpr (by simp), rfl⟩

/-- Lower stationary point of the log-odds residual in the low-noise region. -/
def turning (τ : ℝ) : ℝ := (1 - Real.sqrt (1 - 45 * τ)) / 2

/-- An exact one-evaluation test for uniqueness at every positive noise level.
At a tangency the strict inequality fails and the equilibrium is multiple. -/
theorem market_unique_iff {τ : ℝ} (ht : 0 < τ) :
    (∃! p, (market.pricing (fun _ _ ↦ 1) (fun _ ↦ τ)).Equilibrium p) ↔
      1 / 45 ≤ τ ∨ turning τ < highResponse τ (turning τ) := by
  by_cases h : 1 / 45 ≤ τ
  · exact iff_of_true (market_unique (by linarith : 1 / 63 < τ)) (.inl h)
  have hd : 0 < 1 - 45 * τ := by linarith
  have hs := Real.sq_sqrt hd.le
  have hp := Real.sqrt_pos.mpr hd
  have hu : turning τ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    unfold turning
    constructor <;> nlinarith
  rw [or_iff_right h, market_unique_iff_pair ht]
  apply unique_pair_iff_turning_response ht hu
  unfold turning slope
  rw [one_div, inv_div]
  nlinarith

end MathEconLib.Examples.Econometrics.QuantalPricing.Duopoly
