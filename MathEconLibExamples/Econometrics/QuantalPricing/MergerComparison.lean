/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.MergerPrecision
public import MathEconLibExamples.Econometrics.QuantalPricing.BinaryComparison
import Mathlib.Tactic

/-!
# Can greater precision offset common ownership?

Each independent firm chooses one price with noise σ. The owner of both
products chooses a complete price vector with noise τ. Operating profits
use the same monetary units. Comparing σ with τ is a model restriction.
All comparisons apply to each selected independent equilibrium.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing.Merger

/-- On the independent side, each product is a separate one-product firm. -/
def Independent (h σ : ℝ) (p : Bool → Bool → ℝ) : Prop :=
  ((industry h).pricing (fun _ _ ↦ 1) (fun _ ↦ σ)).Equilibrium p

/-- Firm i's expected profit conditional on its own price. -/
def privateValue (h : ℝ) (p : Bool → Bool → ℝ) (i a : Bool) : ℝ :=
  mean p (deviations ((industry h).earnings (fun _ _ ↦ 1)) i a)

variable {h σ τ : ℝ} {p : Bool → Bool → ℝ}

theorem exists_independent (h : ℝ) (hσ : 0 < σ) : ∃ p, Independent h σ p :=
  (industry h).exists_qre (fun _ _ ↦ 1) (fun _ ↦ hσ)

theorem Independent.fit (hp : Independent h σ p) (hσ : 0 < σ) (i : Bool) :
    p i = response σ (privateValue h p i) := by
  have he := ((industry h).qre_iff (fun _ _ ↦ 1) (fun _ ↦ hσ) p).mp hp
  exact (congrFun he i).symm

theorem Independent.simplex (hp : Independent h σ p) (hσ : 0 < σ) (i : Bool) :
    Simplex (p i) :=
  (hp.fit hσ i).symm ▸ response_simplex σ (privateValue h p i)

/-- Averaging unilateral incentives preserves strict inequalities on every profile. -/
private theorem mean_strict (hp : Independent h σ p) (hσ : 0 < σ)
    {f g : (Bool → Bool) → ℝ} (he : ∀ s, f s < g s) : mean p f < mean p g := by
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro s _
  apply mul_lt_mul_of_pos_left (he s)
  refine Finset.prod_pos fun i _ ↦ ?_
  rw [hp.fit hσ i]
  exact response_pos _ _ _

private theorem mean_constant (hp : Independent h σ p) (hσ : 0 < σ) (c : ℝ) :
    mean p (fun _ ↦ c) = c := by
  rw [mean, ← Finset.sum_mul, ← Fintype.prod_sum (fun i ↦ p i)]
  rw [Finset.prod_eq_one (fun i _ ↦ (hp.simplex hσ i).2), one_mul]

private theorem mean_scale (p : Bool → Bool → ℝ) (c : ℝ) (f : (Bool → Bool) → ℝ) :
    mean p (fun s ↦ c * f s) = c * mean p f := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ mul_left_comm _ _ _

/-- A unilateral move to the lower price always benefits consumers. -/
theorem lower_price (hh : 0 < h) (i : Bool) (s : Bool → Bool) :
    surplus h (Function.update s i true) < surplus h (Function.update s i false) := by
  rw [surplus_eq hh, surplus_eq hh]
  have hv := value_order hh
  cases i <;> cases h₀ : s false <;> cases h₁ : s true <;>
    simp [Function.update, h₀, h₁, hv.1, hv.2]

/-- Holding the noise parameter fixed, the change of ownership strictly reduces
consumer surplus at every h, whatever independent equilibrium was selected. -/
theorem ownership_loss (hh : 0 < h) (hσ : 0 < σ) (hp : Independent h σ p) :
    consumers h σ < mean p (surplus h) := by
  apply joint_lt_independent (hp.simplex hσ) (response_simplex σ (profit h)) _
    (lower_price hh)
  intro i s
  rw [hp.fit hσ i]
  apply (odds_tilt_iff (profit h) (privateValue h p i) σ σ
    (Function.update s i false) (Function.update s i true) false true).mpr
  apply (div_lt_div_iff_of_pos_right hσ).mpr
  have hm := mean_strict hp hσ (fun y ↦ joint_lt_private hh i s y)
  rw [mean_constant hp hσ, mean_sub] at hm
  exact hm

/-- Explicit reduction in noise that suffices even against the largest private
incentive and the smallest joint incentive to offer the lower price. -/
def fraction (h : ℝ) := (1 - 2 * h) / (1 + 2 * h)

theorem fraction_mem (hh : 0 < h) (ht : h < 1 / 2) :
    fraction h ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold fraction
  exact ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- At this explicit noise level the joint owner offers the low price more
often even conditionally on the price of the other product. -/
private theorem low_odds (hh : 0 < h) (ht : h < 1 / 2) (hσ : 0 < σ) (hp : Independent h σ p)
    (i : Bool) (s : Bool → Bool) :
    p i false * policy h (fraction h * σ) (Function.update s i true) <
      policy h (fraction h * σ) (Function.update s i false) * p i true := by
  rw [hp.fit hσ i]
  apply (odds_tilt_iff (privateValue h p i) (profit h) σ (fraction h * σ)
    false true (Function.update s i false) (Function.update s i true)).mpr
  have hm := mean_strict hp hσ (fun y ↦ private_joint_gain_bound hh ht i s y)
  rw [mean_constant hp hσ, mean_scale, mean_sub] at hm
  rw [div_lt_div_iff₀ hσ (mul_pos (fraction_mem hh ht).1 hσ)]
  rw [← mul_assoc, mul_comm (_ - _) (fraction h)]
  exact mul_lt_mul_of_pos_right hm hσ

/-- The sufficient noise bound delivers strict consumer and joint operating
profit gains relative to the selected independent equilibrium. -/
theorem simultaneous_gains (hh : 0 < h) (ht : h < 1 / 2) (hσ : 0 < σ)
    (hp : Independent h σ p) :
    mean p (surplus h) < consumers h (fraction h * σ) ∧
    mean p (profit h) < average (policy h (fraction h * σ)) (profit h) := by
  have hs := response_simplex (fraction h * σ) (profit h)
  exact ⟨independent_lt_joint (hp.simplex hσ) hs _ (lower_price hh) (low_odds hh ht hσ hp),
    independent_lt_joint (hp.simplex hσ) hs _
      (fun i s ↦ profit_strict_mono hh ht (lower_price hh i s)) (low_odds hh ht hσ hp)⟩

/-- For an arbitrary pre-merger equilibrium and h below one half, the exact
consumer break-even noise lies strictly between the sufficient bound and
the original noise. Strictly smaller noise wins and strictly larger loses. -/
theorem merger_cutoff (hh : 0 < h) (ht : h < 1 / 2) (hσ : 0 < σ) (hp : Independent h σ p) :
    ∃ c ∈ Set.Ioo (fraction h * σ) σ, consumers h c = mean p (surplus h) ∧
      ∀ τ : ℝ, 0 < τ →
        (mean p (surplus h) < consumers h τ ↔ τ < c) ∧
        (consumers h τ < mean p (surplus h) ↔ c < τ) := by
  have hf := fraction_mem hh ht
  exact cutoff (profit h) (surplus h) (mean p (surplus h)) (mul_pos hf.1 hσ)
    (mul_lt_of_lt_one_left hσ hf.2) (fun _ _ hx hxy ↦ consumers_gain hh ht hx hxy)
    (simultaneous_gains hh ht hσ hp).1 (ownership_loss hh hσ hp)

/-- At or above the threshold, every weak reduction in noise leaves consumers
strictly worse off than under separate ownership. -/
theorem no_rescue (hh : 0 < h) (ht : 1 / 2 ≤ h) (hσ : 0 < σ) (hp : Independent h σ p)
    (hτ : 0 < τ) (hle : τ ≤ σ) : consumers h τ < mean p (surplus h) := by
  refine lt_of_le_of_lt ?_ (ownership_loss hh hσ hp)
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  exact le_of_not_gt (fun hg ↦ ht.not_gt ((consumers_gain_iff hh hτ hlt).mp hg))

/-- A merger with the same costs and demand can strictly benefit both sides
through better pricing precisely on the low-attraction side of the threshold. -/
theorem merger_rescue_iff (hh : 0 < h) (hσ : 0 < σ) (hp : Independent h σ p) :
    (∃ τ ∈ Set.Ioo (0 : ℝ) σ, mean p (surplus h) < consumers h τ ∧
      mean p (profit h) < average (policy h τ) (profit h)) ↔ h < 1 / 2 := by
  constructor
  · rintro ⟨τ, hτ, hg, _⟩
    exact lt_of_not_ge fun hf ↦ (no_rescue hh hf hσ hp hτ.1 hτ.2.le).not_gt hg
  · intro ht
    have hf := fraction_mem hh ht
    exact ⟨fraction h * σ, ⟨mul_pos hf.1 hσ, mul_lt_of_lt_one_left hσ hf.2⟩,
      simultaneous_gains hh ht hσ hp⟩

/-- Fraction buying neither product conditional on both prices being 3.
The market has mass one, so we subtract actual sales from one. -/
def outsideAtLow (h : ℝ) : ℝ :=
  1 - ∑ i, (industry h).quantity i low ()

theorem outsideAtLow_eq (hh : 0 < h) : outsideAtLow h = 1 / (1 + 2 * h) := by
  unfold outsideAtLow
  simp only [Market.quantity_eq, Fintype.sum_bool, Fintype.sum_unique,
    Fintype.sum_prod_type, show (default : Unit) = () by rfl, attraction_eq hh,
    low, Bool.false_eq_true, ↓reduceIte]
  change 1 - (1 * (1 * h / (1 + (h + h))) + 1 * (1 * h / (1 + (h + h)))) = _
  field_simp
  ring

/-- The sufficient fraction of the original noise is determined by the
outside share at the low price vector. It is positive in the gain region. -/
theorem fraction_eq_outside (hh : 0 < h) : fraction h = 2 * outsideAtLow h - 1 := by
  rw [outsideAtLow_eq hh, fraction]
  field_simp
  ring

/-- Consumers can gain from some reduction in pricing noise after the merger
exactly when a majority still buy neither product at the two low prices. -/
theorem consumer_rescue_iff_outside (hh : 0 < h) (hσ : 0 < σ) (hp : Independent h σ p) :
    (∃ τ ∈ Set.Ioo (0 : ℝ) σ, mean p (surplus h) < consumers h τ) ↔
      1 / 2 < outsideAtLow h := by
  rw [outsideAtLow_eq hh, lt_div_iff₀ (show 0 < 1 + 2 * h by positivity)]
  constructor
  · rintro ⟨τ, hτ, hg⟩
    have ht : h < 1 / 2 := lt_of_not_ge fun hf ↦ (no_rescue hh hf hσ hp hτ.1 hτ.2.le).not_gt hg
    linarith
  · intro hshare
    obtain ⟨τ, hτ, hg, _⟩ := (merger_rescue_iff hh hσ hp).mpr (by linarith)
    exact ⟨τ, hτ, hg⟩

/-- If the firms can improve separately to the same noise, every such
independent equilibrium beats common ownership at that noise for consumers.
The first inequality uses an improvement large enough to beat the old market. -/
theorem independent_alternative (hh : 0 < h) (ht : h < 1 / 2)
    (hσ : 0 < σ) (hp : Independent h σ p) :
    let τ := fraction h * σ
    mean p (surplus h) < consumers h τ ∧
    (∃ q, Independent h τ q) ∧
    ∀ q, Independent h τ q → consumers h τ < mean q (surplus h) := by
  have hτ := mul_pos (fraction_mem hh ht).1 hσ
  exact ⟨(simultaneous_gains hh ht hσ hp).1, exists_independent h hτ,
    fun _ hq ↦ ownership_loss hh hτ hq⟩

/-- Given the fitted laws, known common profit units, costs and demand,
the sign of the precision change can be read from two observed odds ratios.
The joint contrast compares two low prices with two high prices. -/
theorem noise_fell_iff (hh : 0 < h) (ht : h < 1 / 2) (hσ : 0 < σ) (hp : Independent h σ p)
    (hτ : 0 < τ) {q : (Bool → Bool) → ℝ} (hq : q = policy h τ) (i : Bool) :
    τ < σ ↔
      (profit h low - profit h high) * (Real.log (p i false) - Real.log (p i true)) <
        (privateValue h p i false - privateValue h p i true) *
          (Real.log (q low) - Real.log (q high)) := by
  have hm := mean_strict hp hσ (fun y ↦ private_gain_gt_jointGap hh i y)
  rw [mean_constant hp hσ, mean_sub] at hm
  have hj : 0 < jointGap h :=
    div_pos (mul_pos hh (by linarith)) (by positivity)
  have hg : privateValue h p i true < privateValue h p i false :=
    sub_pos.mp (hj.trans hm)
  have hne : high ≠ low := by intro e; have := congrFun e false; contradiction
  exact noise_decrease_iff_observed_cross_product hσ hτ (privateValue h p i) (p i)
    (profit h) q (hp.fit hσ i) hq false true low high hg (profit_lt_low hh ht hne)

end MathEconLib.Examples.Econometrics.QuantalPricing.Merger
