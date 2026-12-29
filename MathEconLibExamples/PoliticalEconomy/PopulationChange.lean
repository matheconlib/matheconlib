/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.PoliticalEconomy.Economy
public import MathEconLib.ValueDistribution.Uniform
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Changing the population share with both group income laws fixed

Edward L. Glaeser (2005), *The Political Economy of Hatred*, QJE 120(1), 45–86,
[DOI: 10.1162/0033553053327434](https://doi.org/10.1162/0033553053327434).
Section III.A, Proposition 3(a), pp. 58–61 and appendix pp. 80–82.

The comparative static in `Election.compare_equilibria` holds the ordinary voting
threshold fixed. Here we change the population share and give each citizen one vote.
The two income laws stay fixed. The new mean moves the switching interval down the
income distribution, and the shorter interval can attract more voters.

These examples test this demographic interpretation of the comparison. They use
the paper's protection regime, independent income and search costs and atomless
cost distributions. The illustrative parameters and the reversals are ours.
-/

@[expose] public section
noncomputable section

open MathEconLib MathEconLib.ValueDistribution Set MeasureTheory

namespace MathEconLibExamples.Hatred.PopulationChange

/-- The equiprobable mixture used to give the two income bands equal mass. -/
def halfMix (D E : ValueDistribution) : ValueDistribution :=
  ⟨(2 : ENNReal)⁻¹ • (D : Measure ℝ) + (2 : ENNReal)⁻¹ • (E : Measure ℝ), by
    constructor
    simp [ENNReal.inv_two_add_inv_two]⟩

private lemma below_mix (D E : ValueDistribution) (t : ℝ) :
    (halfMix D E).probBelow t = 2⁻¹ * D.probBelow t + 2⁻¹ * E.probBelow t := by
  simp only [probBelow_eq_measure_Iio]
  change ((2 : ENNReal)⁻¹ • (D : Measure ℝ) + (2 : ENNReal)⁻¹ •
    (E : Measure ℝ)).real (Iio t) = _
  rw [measureReal_add_apply (by simp only [smul_apply, smul_eq_mul]; finiteness)
    (by simp only [smul_apply, smul_eq_mul]; finiteness)]
  simp [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_inv]

private lemma below_left {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    (uniformInterval a b hab).probBelow t = 0 := by
  apply le_antisymm _ ((uniformInterval a b hab).probBelow_mem t).1
  refine ((uniformInterval a b hab).monotone_probBelow ht).trans ?_
  rw [probBelow, uniformInterval_probAtLeast _ _ _ _ (left_mem_Icc.mpr hab.le),
    div_self (sub_pos.mpr hab).ne']
  simp

private lemma below_right {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    (uniformInterval a b hab).probBelow t = 1 := by
  apply le_antisymm ((uniformInterval a b hab).probBelow_mem t).2
  refine le_trans ?_ ((uniformInterval a b hab).monotone_probBelow ht)
  rw [probBelow, uniformInterval_probAtLeast _ _ _ _ (right_mem_Icc.mpr hab.le)]
  simp

/-- Two equiprobable income bands centered at 3 and 7. -/
def inside : ValueDistribution :=
  halfMix (uniformInterval (59 / 20) (61 / 20) (by norm_num))
    (uniformInterval (139 / 20) (141 / 20) (by norm_num))

/-- The out-group has mean income 1. -/
def outside : ValueDistribution := uniformInterval 0 2 (by norm_num)

/-- The endowment gap is four at every population share. -/
theorem group_means :
    (∫ t : ℝ, t ∂(inside : Measure ℝ)) = 5 ∧ (∫ t : ℝ, t ∂(outside : Measure ℝ)) = 1 := by
  constructor
  · let D := uniformInterval (59 / 20) (61 / 20) (by norm_num)
    let E := uniformInterval (139 / 20) (141 / 20) (by norm_num)
    change (∫ t : ℝ, t ∂((2 : ENNReal)⁻¹ • (D : Measure ℝ) +
      (2 : ENNReal)⁻¹ • (E : Measure ℝ))) = 5
    rw [integral_add_measure ((uniformInterval_integrable_id _).smul_measure (by norm_num))
      ((uniformInterval_integrable_id _).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure,
      uniformInterval_integral_id, uniformInterval_integral_id]
    norm_num
  · rw [outside, uniformInterval_integral_id]
    norm_num

/-- Neither income band has a point mass. -/
theorem atomless : NullSingletonClass (inside : Measure ℝ) := by
  constructor
  intro x
  change ((2 : ENNReal)⁻¹ • (uniformInterval (59 / 20) (61 / 20) (by norm_num) : Measure ℝ) +
    (2 : ENNReal)⁻¹ • (uniformInterval (139 / 20) (141 / 20) (by norm_num) : Measure ℝ)) {x} = 0
  simp

private lemma gap {t : ℝ} (low : 61 / 20 ≤ t) (high : t ≤ 139 / 20) :
    inside.probBelow t = 1 / 2 := by
  rw [inside, below_mix, below_right _ low, below_left _ high]
  norm_num

private lemma band {t : ℝ} (h : t ∈ Icc (59 / 20 : ℝ) (61 / 20)) :
    inside.probBelow t = 2⁻¹ * (1 - (61 / 20 - t) / (61 / 20 - 59 / 20)) := by
  rw [inside, below_mix, below_left (a := 139 / 20) _ (by linarith [h.2]),
    probBelow, uniformInterval_probAtLeast _ _ _ _ h]
  simp

/-- The counterexample's income laws have finite first moments. -/
theorem inside_integrable : Integrable (fun y ↦ y) (inside : Measure ℝ) := by
  let D := uniformInterval (59 / 20) (61 / 20) (by norm_num)
  let E := uniformInterval (139 / 20) (141 / 20) (by norm_num)
  change Integrable (fun y ↦ y) ((2 : ENNReal)⁻¹ • (D : Measure ℝ) +
    (2 : ENNReal)⁻¹ • (E : Measure ℝ))
  exact integrable_add_measure.mpr ⟨(uniformInterval_integrable_id _).smul_measure (by norm_num),
    (uniformInterval_integrable_id _).smul_measure (by norm_num)⟩

/-- Both group distributions stay fixed. The out-group holds its population
share of the votes. At the prior, protection saves at least 21 / 16 and costs one.
The marginal cost of funds is one, so the cutoff equals the gain in votes. -/
def model (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) : Economy where
  inside := inside
  outside := outside
  inside_integrable := inside_integrable
  outside_integrable := uniformInterval_integrable_id _
  p := p
  votes := p
  population := hp
  electorate := ⟨hp.1.le, hp.2.le⟩
  q := 3 / 4
  prior := by norm_num [mem_Ioo]
  r := 1
  protection := by norm_num
  d := 2
  damage := by norm_num
  δ := 1 / 8
  fraction := by norm_num [mem_Icc]
  price := 1
  funds := by norm_num
  search := uniformInterval 0 1 (by norm_num)
  cost := uniformInterval 0 (9 / 40) (by norm_num)

variable {p : ℝ}

/-- The examples move along the population path used in the derivative calculation. -/
theorem perCapita_model (hp : p ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (model p hp).perCapita x = (model x hx).election := rfl

private lemma regular (hp : p ∈ Ioo (0 : ℝ) 1) : (model p hp).election.Regular := by
  apply Economy.regular
  norm_num [Economy.insideMean, Economy.outsideMean, model, group_means.1, group_means.2]

/-- Protection is strictly profitable at the prior for both platforms, 0 and 1 / 2,
and for every nonnegative reference rate. -/
theorem protects (hp : p ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) : (model p hp).Protects t := by
  have hr : 1 ≤ (model p hp).resources t := by
    have hm : (model p hp).outsideMean = 1 := group_means.2
    rw [Economy.resources, ← hm]
    exact le_add_of_nonneg_right (mul_nonneg ht (regular hp).transfer)
  change (1 : ℝ) < 3 / 4 * (2 * (model p hp).resources t -
    (1 / 8 * 2) * (model p hp).resources t)
  linarith

private lemma unique_iff {g : ℝ} {hp : p ∈ Ioo (0 : ℝ) 1}
    (hg : (model p hp).election.Equilibrium g) (f : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (model p hp).Consistent t (1 / 2) f ↔ f = g := by
  rw [Economy.consistent_iff _ (protects hp ht) (by norm_num)]
  exact ⟨fun hf ↦ (model p hp).election.unique (regular hp) hf hg, fun h ↦ h.symm ▸ hg⟩

/-- The upper voting cutoff moves from 4 to 17 / 5. At the two respective
equilibria the lower cutoff moves from 13 / 4 to 59 / 20. The first interval
misses both income bands and the second includes the entire lower band. -/
theorem cutoff_reversal :
    let a := (model (1 / 4) (by norm_num [mem_Ioo])).election
    let b := (model (2 / 5) (by norm_num [mem_Ioo])).election
    a.ordinary = 4 ∧ b.ordinary = 17 / 5 ∧
    a.threshold 0 = 13 / 4 ∧ b.threshold 1 = 59 / 20 ∧
    b.base < a.base ∧ b.weight < a.weight ∧
    a.cutoff 0 = 0 ∧ b.cutoff 1 = 9 / 40 := by
  norm_num [Election.cutoff, Election.gain, Election.threshold, Election.accepts, searchCutoff,
    model, Economy.election, Economy.mean, Economy.insideMean, Economy.outsideMean,
    group_means.1, group_means.2, posterior]
  rw [gap (by norm_num) (by norm_num), gap (by norm_num) (by norm_num),
    gap (by norm_num) (by norm_num), band (by norm_num [mem_Icc])]
  rw [uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc]),
    uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc])]
  norm_num

/-- Equilibrium from the private decisions at each population share. A tie at the
upper endpoint of the campaign cost distribution has zero probability. -/
theorem reversal (f : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    ((model (1 / 4) (by norm_num [mem_Ioo])).Consistent t₁ (1 / 2) f ↔ f = 0) ∧
    ((model (2 / 5) (by norm_num [mem_Ioo])).Consistent t₂ (1 / 2) f ↔ f = 1) := by
  obtain ⟨_, _, _, _, _, _, ha, hb⟩ := cutoff_reversal
  constructor
  · refine unique_iff ⟨by norm_num [mem_Icc], ?_⟩ f ht₁
    rw [Election.response, ha]
    exact below_left (show (0 : ℝ) < 9 / 40 by norm_num) le_rfl
  · refine unique_iff ⟨by norm_num [mem_Icc], ?_⟩ f ht₂
    rw [Election.response, hb]
    exact below_right (show (0 : ℝ) < 9 / 40 by norm_num) le_rfl

private lemma between (hp : p ∈ Ioo (0 : ℝ) 1) {l u : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (a : l < (model p hp).election.response l) (b : (model p hp).election.response u < u) :
    ∃ f, (model p hp).election.Equilibrium f ∧ l < f ∧ f < u := by
  let e := (model p hp).election
  have : NullSingletonClass (e.search : Measure ℝ) := uniformInterval_noAtoms 0 1 (by norm_num)
  have : NullSingletonClass (e.income : Measure ℝ) := atomless
  have : NullSingletonClass (e.cost : Measure ℝ) :=
    uniformInterval_noAtoms 0 (9 / 40) (by norm_num)
  obtain ⟨f, hf, _⟩ := e.existsUnique_equilibrium (regular hp)
  have ha : AntitoneOn e.response (Icc 0 1) := fun _ hx _ hy hxy ↦
    e.cost.monotone_probBelow (e.cutoff_antitone (regular hp) hx hy hxy)
  exact ⟨f, hf, lt_of_not_ge fun h ↦ a.not_ge ((ha hf.1 hl h).trans (hf.2.le.trans h)),
    lt_of_not_ge fun h ↦ b.not_ge (h.trans (hf.2.symm.le.trans (ha hu hf.1 h)))⟩

/-- Four evaluations bracket the equilibrium frequencies without solving for them.
At the common conjecture 1/2, the first response is zero and the second is one. -/
theorem brackets :
    let a := (model (1 / 3) (by norm_num [mem_Ioo])).election
    let b := (model (3 / 8) (by norm_num [mem_Ioo])).election
    a.response 0 = 20 / 27 ∧ a.response (1 / 2) = 0 ∧
    b.response (1 / 2) = 1 ∧ b.response 1 = 25 / 128 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [Election.response, Election.cutoff, Election.gain, Election.threshold,
      Election.accepts, searchCutoff, model, Economy.election, Economy.mean,
      Economy.insideMean, Economy.outsideMean, group_means.1, group_means.2, posterior]
    rw [gap (by norm_num) (by norm_num)]
  · rw [band (by norm_num [mem_Icc]), uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc]),
      probBelow, uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc])]
    norm_num
  · rw [gap (by norm_num) (by norm_num)]
    norm_num
    exact below_left _ le_rfl
  · rw [band (by norm_num [mem_Icc]), uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc])]
    exact below_right _ (by norm_num)
  · rw [band (by norm_num [mem_Icc]), uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc]),
      probBelow, uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc])]
    norm_num

/-- The population comparison also reverses when both equilibria are interior.
The unique equilibrium frequency crosses 1/2 and the spending cutoff strictly rises. -/
theorem interior_reversal {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    let a := model (1 / 3) (by norm_num [mem_Ioo])
    let b := model (3 / 8) (by norm_num [mem_Ioo])
    ∃ f g, 0 < f ∧ f < 1 / 2 ∧ 1 / 2 < g ∧ g < 1 ∧
      a.election.cutoff f < b.election.cutoff g ∧
      (∀ x, a.Consistent t₁ (1 / 2) x ↔ x = f) ∧ (∀ x, b.Consistent t₂ (1 / 2) x ↔ x = g) := by
  obtain ⟨ha, hb, hc, hd⟩ := brackets
  obtain ⟨f, hf, h₀, hf'⟩ := between (p := 1 / 3) (by norm_num [mem_Ioo])
    (l := 0) (u := 1 / 2) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by rw [ha]; norm_num) (by rw [hb]; norm_num)
  obtain ⟨g, hg, hg', h₁⟩ := between (p := 3 / 8) (by norm_num [mem_Ioo])
    (l := 1 / 2) (u := 1) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by rw [hc]; norm_num) (by rw [hd]; norm_num)
  refine ⟨f, g, h₀, hf', hg', h₁, ?_, fun x ↦ unique_iff hf x ht₁, fun x ↦ unique_iff hg x ht₂⟩
  by_contra! h
  have hcost := (uniformInterval 0 (9 / 40) (by norm_num)).monotone_probBelow h
  exact (hf'.trans hg').not_ge (hg.2.symm.le.trans (hcost.trans hf.2.le))

/-- At the first interior equilibrium the direct derivative in the appendix
is strictly positive. The lower threshold is inside the first band, with
density five, and the upper threshold is in the gap, with density zero. -/
theorem positive_direct_effect {f : ℝ}
    (hf : (model (1 / 3) (by norm_num [mem_Ioo])).election.Equilibrium f) :
    ∃ a > 0, HasDerivAt (fun x ↦
      ((model (1 / 3) (by norm_num [mem_Ioo])).perCapita x).cutoff f) a (1 / 3) := by
  let E := model (1 / 3) (by norm_num [mem_Ioo])
  let e := E.election
  have h : e.Regular := regular _
  have hm : e.ordinary = 11 / 3 := by
    norm_num [e, E, Economy.election, Economy.mean, Economy.insideMean, Economy.outsideMean,
      model, group_means.1, group_means.2]
  have hgap : inside.probBelow e.ordinary = 1 / 2 :=
    gap (by rw [hm]; norm_num) (by rw [hm]; norm_num)
  have hu : HasDerivAt inside.probBelow 0 e.ordinary := by
    apply (hasDerivAt_const e.ordinary ((1 : ℝ) / 2)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds (show 61 / 20 < e.ordinary by rw [hm]; norm_num)
      (show e.ordinary < 139 / 20 by rw [hm]; norm_num)] with y hy
    exact gap hy.1 hy.2
  have hl : 59 / 20 < e.threshold f := by
    refine lt_of_lt_of_le ?_ (e.threshold_mono h.prior h.harm h.transfer
      (left_mem_Icc.mpr zero_le_one) hf.1 hf.1.1)
    norm_num [e, E, Election.threshold, posterior, Economy.election, Economy.mean,
      Economy.insideMean, Economy.outsideMean, model, group_means.1, group_means.2]
  have hr : e.threshold f < 61 / 20 := by
    by_contra! hn
    have he := gap hn ((e.threshold_le h.prior h.harm h.transfer hf.1).trans
      (by rw [hm]; norm_num))
    have hc : e.cutoff f = 0 := by
      change e.weight * e.accepts f * (inside.probBelow e.ordinary -
        inside.probBelow (e.threshold f)) / e.price = 0
      rw [hgap, he, sub_self, mul_zero, zero_div]
    have hz : f = 0 := by
      rw [← hf.2, Election.response, hc]
      exact below_left (show (0 : ℝ) < 9 / 40 by norm_num) le_rfl
    have hf₀ := hf.2
    rw [hz, brackets.1] at hf₀
    norm_num at hf₀
  have hb : HasDerivAt inside.probBelow 5 (e.threshold f) := by
    have ha := (((((hasDerivAt_id' (e.threshold f)).const_sub (61 / 20)).div_const
      (61 / 20 - 59 / 20)).const_sub 1).const_mul (2 : ℝ)⁻¹)
    norm_num at ha
    apply ha.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hl hr] with y hy
    have hband := band hy
    norm_num at hband
    exact hband
  refine ⟨_, ?_, E.perCapita_cutoff_deriv (1 / 3) f 0 5 hu hb⟩
  apply div_pos _ E.funds
  apply mul_pos
  · refine lt_of_lt_of_le ?_ (Election.accepts_antitone h.prior h.protection hf.1
      (right_mem_Icc.mpr zero_le_one) hf.1.2)
    norm_num [e, E, Economy.election, model, Election.accepts, searchCutoff, posterior]
    rw [uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc])]
    norm_num
  · have hπ : posterior E.q f ≤ 1 := by
      exact (posterior_antitone h.prior (left_mem_Icc.mpr zero_le_one) hf.1 hf.1.1).trans
        (by norm_num [e, E, Economy.election, model, posterior])
    change 0 < (1 - 1 / 3) * (E.insideMean - E.outsideMean) *
      ((1 - posterior E.q f * (1 / 8 * 2)) * 5 - 0) -
        (inside.probBelow e.ordinary - inside.probBelow (e.threshold f))
    rw [show E.insideMean = 5 from group_means.1, show E.outsideMean = 1 from group_means.2, hgap]
    linarith [(inside.probBelow_mem (e.threshold f)).1]

end MathEconLibExamples.Hatred.PopulationChange
