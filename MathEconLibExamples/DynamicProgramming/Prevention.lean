/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pricing recurring protection against failure

A live asset can operate normally or pay a common per-use fee for protection.
Net flows before the fee and survival probabilities can depend on the action and state.
Conditional on survival the next state has the same distribution under both actions.
Failure ends all cash flows. A negative fee is a subsidy.

The operator reoptimizes after every transition. Raising the fee reduces the value
of future survival, so the advantage of protection falls by at least the price increase
wherever protection weakly increases survival. This gives a unique break-even fee.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.Examples.Prevention

open MathEconLib.DynamicProgramming.StochasticBellman

/-- True selects protection. Flows include all costs except the common recurring fee. -/
structure Asset (S : Type*) [Fintype S] where
  flow : S → Bool → ℝ
  survival : S → Bool → unitInterval
  next : S → FinDist S

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (F : Asset S) (β : ℝ≥0) (hβ : β < 1)

/-- Both actions are inert after failure. -/
def model (p : ℝ) : Model (Option S) Bool where
  menu _ := Finset.univ
  available _ := ⟨true, Finset.mem_univ _⟩
  reward x a := x.elim 0 (fun s ↦ F.flow s a - if a then p else 0)
  row x a := x.elim (FinDist.pure none) fun s ↦
    FinDist.mixture (F.survival s a)
      (FinDist.finMixture (F.next s) (fun t ↦ FinDist.pure (some t))) (FinDist.pure none)

/-- Optimal discounted cash flow when every future use is priced at p. -/
def value (p : ℝ) := valueFunction (model F p) β hβ

private theorem score_le (p : ℝ) (i : Option S) (a : Bool) :
    score (model F p) β (value F β hβ p) i a ≤ value F β hβ p i :=
  (score_le_bellman _ _ _ _ (Finset.mem_univ _)).trans_eq (congrFun (fixed _ _ hβ) i)

private theorem some_score (p : ℝ) (i : Option S) :
    ∃ a, value F β hβ p i = score (model F p) β (value F β hβ p) i a := by
  obtain ⟨a, _, ha⟩ := attained (model F p) β (value F β hβ p) i
  exact ⟨a, (congrFun (fixed _ _ hβ) i).symm.trans ha⟩

theorem value_none (p : ℝ) : value F β hβ p none = 0 := by
  obtain ⟨a, ha⟩ := some_score F β hβ p none
  simp only [score, model, Option.elim_none, FinDist.expect_pure, zero_add] at ha
  have hb : (β : ℝ) < 1 := by exact_mod_cast hβ
  exact (mul_eq_zero.mp (show (1 - (β : ℝ)) * value F β hβ p none = 0 by linarith)).resolve_left
    (sub_pos.mpr hb).ne'

private theorem value_diff (p r c : ℝ) (hc : 0 ≤ c) (h : r - p ≤ c) (x : Option S) :
    value F β hβ p x - value F β hβ r x ≤ c / (1 - (β : ℝ)) := by
  let d := fun i ↦ value F β hβ p i - value F β hβ r i
  obtain ⟨i, _, hm⟩ := Finset.univ.exists_max_image d ⟨x, Finset.mem_univ _⟩
  obtain ⟨a, ha⟩ := some_score F β hβ p i
  have hr := score_le F β hβ r i a
  have he : ((model F p).row i a).expect (value F β hβ p) -
      ((model F r).row i a).expect (value F β hβ r) ≤ d i := by
    change ((model F p).row i a).expect _ - ((model F p).row i a).expect _ ≤ _
    rw [← FinDist.expect_sub]
    exact (((model F p).row i a).expect_mono d (fun _ ↦ d i)
      (fun j ↦ hm j (Finset.mem_univ _))).trans_eq (FinDist.expect_const _ _)
  have hw : (model F p).reward i a - (model F r).reward i a ≤ c := by
    cases i <;> cases a <;> simp [model] <;> linarith
  have hb : (β : ℝ) < 1 := by exact_mod_cast hβ
  refine (hm x (Finset.mem_univ _)).trans ((le_div_iff₀ (sub_pos.mpr hb)).mpr ?_)
  unfold score at ha hr
  have hd : d i = value F β hβ p i - value F β hβ r i := rfl
  linarith only [ha, hr, hw, hd, mul_le_mul_of_nonneg_left he β.coe_nonneg]

/-- Reoptimization cannot raise the asset value when the fee rises. -/
theorem value_antitone {p r : ℝ} (h : p ≤ r) : value F β hβ r ≤ value F β hβ p := by
  intro i
  have hu := value_diff F β hβ r p 0 le_rfl (sub_nonpos.mpr h) i
  rw [zero_div] at hu
  exact sub_nonpos.mp hu

/-- Current protection advantage including the effect of optimal future decisions. -/
def advantage (s : S) (p : ℝ) :=
  gap (model F p) β (value F β hβ p) (some s) true false

theorem advantage_eq (s : S) (p : ℝ) :
    advantage F β hβ s p = F.flow s true - F.flow s false - p +
      (β : ℝ) * ((F.survival s true : ℝ) - (F.survival s false : ℝ)) *
        (F.next s).expect (fun t ↦ value F β hβ p (some t)) := by
  simp only [advantage, gap, score, model, Option.elim_some, ite_true, Bool.false_eq_true,
    ite_false, FinDist.expect_mixture, FinDist.expect_finMixture, FinDist.expect_pure,
    value_none, smul_eq_mul]
  ring

/-- The maximum change in optimal value is the perpetuity value of the fee change. -/
theorem value_sensitivity (p r : ℝ) (i : Option S) :
    |value F β hβ p i - value F β hβ r i| ≤ |p - r| / (1 - (β : ℝ)) := by
  rw [abs_le]
  constructor
  · rw [neg_le, neg_sub]
    exact value_diff F β hβ r p _ (abs_nonneg _) (le_abs_self _) i
  · exact value_diff F β hβ p r _ (abs_nonneg _) (by rw [abs_sub_comm]; exact le_abs_self _) i

theorem advantage_continuous (s : S) : Continuous (advantage F β hβ s) := by
  have hb : (β : ℝ) < 1 := by exact_mod_cast hβ
  let g := fun p ↦ (F.next s).expect (fun t ↦ value F β hβ p (some t))
  have lip : LipschitzWith ⟨(1 - (β : ℝ))⁻¹, inv_nonneg.mpr (sub_pos.mpr hb).le⟩ g := by
    refine LipschitzWith.of_dist_le_mul fun p r ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    change |g p - g r| ≤ (1 - (β : ℝ))⁻¹ * |p - r|
    rw [← div_eq_inv_mul]
    exact (F.next s).abs_expect_sub_le_of_forall _ _ (fun t ↦ value_sensitivity F β hβ p r (some t))
  simp_rw [funext (advantage_eq F β hβ s)]
  exact (continuous_const.sub continuous_id).add (continuous_const.mul lip.continuous)

variable (s : S) (safe : F.survival s false ≤ F.survival s true)

include safe in
/-- At this state, the loss in advantage is at least the price increase.
No survival ordering at other states is needed. -/
theorem advantage_drop {p r : ℝ} (h : p ≤ r) :
    advantage F β hβ s r + (r - p) ≤ advantage F β hβ s p := by
  have he := (F.next s).expect_mono (fun t ↦ value F β hβ r (some t))
    (fun t ↦ value F β hβ p (some t)) (fun t ↦ value_antitone F β hβ h (some t))
  have hn : 0 ≤ (β : ℝ) * ((F.survival s true : ℝ) - (F.survival s false : ℝ)) :=
    mul_nonneg β.coe_nonneg (sub_nonneg.mpr safe)
  rw [advantage_eq, advantage_eq]
  linarith only [mul_le_mul_of_nonneg_left he hn]

include safe in
/-- A unique signed fee ties the actions, even at zero discount or equal survival.
The advantage at zero brackets the fee together with zero. -/
theorem existsUnique_breakEven : ∃! p, advantage F β hβ s p = 0 := by
  let g := advantage F β hβ s
  have hl : min 0 (g 0) ≤ 0 := min_le_left _ _
  have hu : 0 ≤ max 0 (g 0) := le_max_left _ _
  have lo : 0 ≤ g (min 0 (g 0)) := by
    have h : g 0 + (0 - min 0 (g 0)) ≤ g (min 0 (g 0)) := advantage_drop F β hβ s safe hl
    linarith only [h, min_le_right (0 : ℝ) (g 0)]
  have hi : g (max 0 (g 0)) ≤ 0 := by
    have h : g (max 0 (g 0)) + (max 0 (g 0) - 0) ≤ g 0 := advantage_drop F β hβ s safe hu
    linarith only [h, le_max_right (0 : ℝ) (g 0)]
  obtain ⟨p, _, hp⟩ := intermediate_value_Icc' (hl.trans hu)
    (advantage_continuous F β hβ s).continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hi, lo⟩)
  refine ⟨p, hp, fun r hr ↦ ?_⟩
  change advantage F β hβ s r = 0 at hr
  rcases le_total p r with h | h <;> linarith only [hp, hr, h, advantage_drop F β hβ s safe h]

include safe in
/-- At any fee, the cutoff determines both optimal actions, retaining the tie. -/
theorem optimal_iff_fee {k : ℝ} (hk : advantage F β hβ s k = 0) (p : ℝ) :
    (score (model F p) β (value F β hβ p) (some s) true = value F β hβ p (some s) ↔ p ≤ k) ∧
    (score (model F p) β (value F β hβ p) (some s) false = value F β hβ p (some s) ↔ k ≤ p) := by
  have pos : 0 ≤ advantage F β hβ s p ↔ p ≤ k := by
    constructor
    · intro h
      by_contra! hn
      linarith only [h, hk, advantage_drop F β hβ s safe hn.le, hn]
    · intro h
      linarith only [h, hk, advantage_drop F β hβ s safe h]
  have neg : advantage F β hβ s p ≤ 0 ↔ k ≤ p := by
    constructor
    · intro h
      by_contra! hn
      linarith only [h, hk, advantage_drop F β hβ s safe hn.le, hn]
    · intro h
      linarith only [h, hk, advantage_drop F β hβ s safe h]
  rw [← pos, ← neg]
  unfold advantage gap
  have ht := score_le F β hβ p (some s) true
  have hf := score_le F β hβ p (some s) false
  obtain ⟨a, ha⟩ := some_score F β hβ p (some s)
  cases a <;> constructor <;> constructor <;> intro h <;> linarith only [ht, hf, ha, h]

include safe in
/-- A score calculation at a trial fee bounds the distance to the true cutoff. -/
theorem fee_error_le {k : ℝ} (hk : advantage F β hβ s k = 0) (p : ℝ) :
    |p - k| ≤ |advantage F β hβ s p| := by
  rcases le_total p k with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact le_trans (by linarith only [hk, advantage_drop F β hβ s safe h])
      (le_abs_self (advantage F β hβ s p))
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact le_trans (by linarith only [hk, advantage_drop F β hβ s safe h])
      (neg_le_abs (advantage F β hβ s p))

end MathEconLib.Examples.Prevention
