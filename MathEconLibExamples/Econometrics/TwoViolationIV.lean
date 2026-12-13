/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The local average treatment effect with defiers and a direct effect at once

A finite population has a binary instrument `Z`, potential treatments `D(z)`, potential
outcomes `Y_d ∈ [0, 1]`, and a unit-level direct effect `g` of the instrument on the outcome, so
that the outcome under instrument `z` and treatment `d` is `Y_d + z * g`. The instrument is
randomized, so instrument-group means are population means of the corresponding potential
quantities. Two identifying assumptions are relaxed simultaneously:

* **monotonicity**: the defier share is at most `ε` (instead of zero);
* **exclusion**: the average direct effect `E[g]` lies in `[-δ, δ]` (instead of being zero).

The target is the complier effect `E[Y_1 - Y_0 ∣ complier]`.

Write `p₀ = E[D ∣ Z = 0]`, `p₁ = E[D ∣ Z = 1]`, `F = p₁ - p₀ > 0` for the first stage, `RF` for
the reduced form, and `ē = min ε (min p₀ (1 - p₁))` for the largest defier share compatible with
both the bound and the data. The identified set of complier effects is the interval
`[max (-1) ((RF - δ - ē) / (F + ē)), min 1 ((RF + δ + ē) / (F + ē))]`.

* Every population compatible with the data and both bounds has its complier effect in the
  interval (`late_mem_bounds`).
* Every point of the interval, in particular each endpoint, is the complier effect of an explicit
  four-type population with exactly `ē` defiers that reproduces `p₀`, `p₁` and `RF` and satisfies
  both bounds (`exists_population_of_mem_bounds`).
* The data refute the pair `(ε, δ)` exactly when `|RF| > F + δ + 2ē`
  (`bounds_nonempty_iff`, `not_exists_population_of_refuted`): one unit of defier share buys
  two units of direct effect.
* The sign of the complier effect is robust exactly when `δ + ē < RF` (`lowerBound_pos_iff`).
* Adding the one-violation-at-a-time worst cases overstates the joint upward deviation from the
  Wald ratio by exactly `δ ē / (F (F + ē))` (`naive_sum_excess`), because defiers enlarge the
  complier share and so dilute the direct effect.

## Scope

Sharpness is relative to the first-stage and reduced-form moments `(p₀, p₁, RF)`, which is the
information used by a Wald-ratio sensitivity analysis. Sharpness with respect to the full
distribution of `(Z, D, Y)` can be strictly tighter (outcome levels then constrain the strata)
and is not formalized here. Outcomes are real-valued in `[0, 1]`; binary outcomes are the
extreme points of this range.
-/

@[expose] public section

namespace MathEconLib.Econometrics.TwoViolationIV

open Finset

/-- The indicator `1` for `true` and `0` for `false`. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- A finite population with a randomized binary instrument, potential treatments, potential
outcomes in `[0, 1]`, and a unit-level direct effect of the instrument on the outcome. -/
structure Population (Ω : Type*) [Fintype Ω] where
  /-- Population weights. -/
  w : Ω → ℝ
  w_nonneg : ∀ ω, 0 ≤ w ω
  w_sum : ∑ ω, w ω = 1
  /-- Potential treatment `D(z)`. -/
  D : Bool → Ω → Bool
  /-- Potential outcome `Y_d` with the instrument switched off. -/
  Y : Bool → Ω → ℝ
  Y_nonneg : ∀ d ω, 0 ≤ Y d ω
  Y_le_one : ∀ d ω, Y d ω ≤ 1
  /-- Direct effect of switching the instrument on. -/
  g : Ω → ℝ

namespace Population

variable {Ω : Type*} [Fintype Ω] (P : Population Ω)

/-- `E[D ∣ Z = z]`, the take-up rate in instrument group `z`. -/
def takeUp (z : Bool) : ℝ := ∑ ω, P.w ω * ind (P.D z ω)

/-- `E[Y ∣ Z = z]`, where the observed outcome is `Y_{D(z)} + z * g`. -/
def meanOutcome (z : Bool) : ℝ := ∑ ω, P.w ω * (P.Y (P.D z ω) ω + ind z * P.g ω)

/-- The first stage `E[D ∣ Z = 1] - E[D ∣ Z = 0]`. -/
def firstStage : ℝ := P.takeUp true - P.takeUp false

/-- The reduced form `E[Y ∣ Z = 1] - E[Y ∣ Z = 0]`. -/
def reducedForm : ℝ := P.meanOutcome true - P.meanOutcome false

/-- Complier indicator: `D(0) = 0` and `D(1) = 1`. -/
def complier (ω : Ω) : ℝ := ind (!P.D false ω && P.D true ω)

/-- Defier indicator: `D(0) = 1` and `D(1) = 0`. -/
def defier (ω : Ω) : ℝ := ind (P.D false ω && !P.D true ω)

/-- The complier share. -/
def complierShare : ℝ := ∑ ω, P.w ω * P.complier ω

/-- The defier share. -/
def defierShare : ℝ := ∑ ω, P.w ω * P.defier ω

/-- The complier-weighted treatment effect `E[(Y_1 - Y_0) 1{complier}]`. -/
def complierGain : ℝ := ∑ ω, P.w ω * P.complier ω * (P.Y true ω - P.Y false ω)

/-- The defier-weighted treatment effect `E[(Y_1 - Y_0) 1{defier}]`. -/
def defierGain : ℝ := ∑ ω, P.w ω * P.defier ω * (P.Y true ω - P.Y false ω)

/-- The average direct effect `E[g]`. -/
def directEffect : ℝ := ∑ ω, P.w ω * P.g ω

/-- The complier effect `E[Y_1 - Y_0 ∣ complier]` (zero if there are no compliers). -/
noncomputable def late : ℝ := P.complierGain / P.complierShare

theorem complier_nonneg (ω : Ω) : 0 ≤ P.complier ω := by
  unfold complier ind; split_ifs <;> norm_num

theorem defier_nonneg (ω : Ω) : 0 ≤ P.defier ω := by
  unfold defier ind; split_ifs <;> norm_num

theorem defierShare_nonneg : 0 ≤ P.defierShare :=
  sum_nonneg fun ω _ => mul_nonneg (P.w_nonneg ω) (P.defier_nonneg ω)

/-- **The first stage counts compliers net of defiers.** -/
theorem firstStage_eq : P.firstStage = P.complierShare - P.defierShare := by
  unfold firstStage takeUp complierShare defierShare
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  unfold complier defier
  cases P.D false ω <;> cases P.D true ω <;> simp [ind]

/-- **The reduced form decomposes into complier gain, defier loss and direct effect.**
Always-takers and never-takers contribute only their direct effect. -/
theorem reducedForm_eq :
    P.reducedForm = P.complierGain - P.defierGain + P.directEffect := by
  unfold reducedForm meanOutcome complierGain defierGain directEffect
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  unfold complier defier
  cases P.D false ω <;> cases P.D true ω <;> simp [ind] <;> ring

/-- Defiers take treatment at `Z = 0`. -/
theorem defierShare_le_takeUp_false : P.defierShare ≤ P.takeUp false := by
  unfold defierShare takeUp
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (P.w_nonneg ω)
  unfold defier
  cases P.D false ω <;> cases P.D true ω <;> simp [ind]

/-- Defiers refuse treatment at `Z = 1`. -/
theorem defierShare_le_one_sub_takeUp_true : P.defierShare ≤ 1 - P.takeUp true := by
  have h : 1 - P.takeUp true = ∑ ω, P.w ω * (1 - ind (P.D true ω)) := by
    unfold takeUp
    simp only [mul_sub, mul_one, sum_sub_distrib, P.w_sum]
  rw [h]; unfold defierShare
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (P.w_nonneg ω)
  unfold defier
  cases P.D false ω <;> cases P.D true ω <;> simp [ind]

private theorem gain_le (c : Ω → ℝ) (hc : ∀ ω, 0 ≤ c ω) :
    ∑ ω, P.w ω * c ω * (P.Y true ω - P.Y false ω) ≤ ∑ ω, P.w ω * c ω := by
  refine sum_le_sum fun ω _ => ?_
  have h1 := P.Y_le_one true ω
  have h0 := P.Y_nonneg false ω
  have hwc := mul_nonneg (P.w_nonneg ω) (hc ω)
  nlinarith

private theorem neg_le_gain (c : Ω → ℝ) (hc : ∀ ω, 0 ≤ c ω) :
    -∑ ω, P.w ω * c ω ≤ ∑ ω, P.w ω * c ω * (P.Y true ω - P.Y false ω) := by
  rw [← sum_neg_distrib]
  refine sum_le_sum fun ω _ => ?_
  have h1 := P.Y_le_one false ω
  have h0 := P.Y_nonneg true ω
  have hwc := mul_nonneg (P.w_nonneg ω) (hc ω)
  nlinarith

theorem complierGain_le : P.complierGain ≤ P.complierShare :=
  P.gain_le _ P.complier_nonneg

theorem neg_complierShare_le : -P.complierShare ≤ P.complierGain :=
  P.neg_le_gain _ P.complier_nonneg

theorem defierGain_le : P.defierGain ≤ P.defierShare :=
  P.gain_le _ P.defier_nonneg

theorem neg_defierShare_le : -P.defierShare ≤ P.defierGain :=
  P.neg_le_gain _ P.defier_nonneg

end Population

/-! ### The bounds as functions of the observed moments -/

/-- The largest defier share compatible with the bound `ε` and the data `p₀`, `p₁`. -/
noncomputable def maxDefiers (p₀ p₁ ε : ℝ) : ℝ := min ε (min p₀ (1 - p₁))

/-- The sharp upper bound on the complier effect. -/
noncomputable def upperBound (p₀ p₁ rf ε δ : ℝ) : ℝ :=
  min 1 ((rf + δ + maxDefiers p₀ p₁ ε) / (p₁ - p₀ + maxDefiers p₀ p₁ ε))

/-- The sharp lower bound on the complier effect. -/
noncomputable def lowerBound (p₀ p₁ rf ε δ : ℝ) : ℝ :=
  max (-1) ((rf - δ - maxDefiers p₀ p₁ ε) / (p₁ - p₀ + maxDefiers p₀ p₁ ε))

theorem maxDefiers_nonneg {p₀ p₁ ε : ℝ} (hε : 0 ≤ ε) (hp₀ : 0 ≤ p₀) (hp₁ : p₁ ≤ 1) :
    0 ≤ maxDefiers p₀ p₁ ε :=
  le_min hε (le_min hp₀ (by linarith))

namespace Population

variable {Ω : Type*} [Fintype Ω] (P : Population Ω)

theorem defierShare_le_maxDefiers {ε : ℝ} (hε : P.defierShare ≤ ε) :
    P.defierShare ≤ maxDefiers (P.takeUp false) (P.takeUp true) ε :=
  le_min hε (le_min P.defierShare_le_takeUp_false P.defierShare_le_one_sub_takeUp_true)

/-- **Validity.** With a positive first stage, at most `ε` defiers and an average direct effect
of size at most `δ`, the complier effect lies in `[lowerBound, upperBound]`. -/
theorem late_mem_bounds {ε δ : ℝ} (hF : 0 < P.firstStage) (hε : P.defierShare ≤ ε)
    (hδ : |P.directEffect| ≤ δ) :
    lowerBound (P.takeUp false) (P.takeUp true) P.reducedForm ε δ ≤ P.late ∧
      P.late ≤ upperBound (P.takeUp false) (P.takeUp true) P.reducedForm ε δ := by
  set e := maxDefiers (P.takeUp false) (P.takeUp true) ε with he
  set F := P.takeUp true - P.takeUp false with hFdef
  have hF' : 0 < F := hF
  have hde : P.defierShare ≤ e := P.defierShare_le_maxDefiers hε
  have hd0 := P.defierShare_nonneg
  have hcs : P.complierShare = F + P.defierShare := by
    have := P.firstStage_eq; unfold firstStage at this; linarith
  have hcpos : 0 < P.complierShare := by rw [hcs]; linarith
  have hFe : 0 < F + e := by linarith
  have hrf := P.reducedForm_eq
  have hδ1 := (abs_le.mp hδ).1
  have hδ2 := (abs_le.mp hδ).2
  have hg1 := P.complierGain_le
  have hg2 := P.neg_complierShare_le
  have hd1 := P.defierGain_le
  have hd2 := P.neg_defierShare_le
  have hcgl : P.reducedForm - δ - P.defierShare ≤ P.complierGain := by linarith
  have hcgu : P.complierGain ≤ P.reducedForm + δ + P.defierShare := by linarith
  unfold late
  constructor
  · refine max_le ?_ ?_
    · rw [le_div_iff₀ hcpos]; linarith
    · rw [div_le_div_iff₀ hFe hcpos, hcs]
      by_cases hcase : -F ≤ P.reducedForm - δ
      · -- the lower endpoint function increases in the defier share
        nlinarith [mul_nonneg (sub_nonneg.mpr hde) (sub_nonneg.mpr hcase),
          mul_nonneg (sub_nonneg.mpr hcgl) hFe.le]
      · -- the lower endpoint lies below `-1`
        have hlt : P.reducedForm - δ < -F := not_le.mp hcase
        have h1 : (0:ℝ) ≤ P.complierGain + (F + P.defierShare) := by linarith
        have h2 : (0:ℝ) ≤ -F - (P.reducedForm - δ) := by linarith
        have h3 : (0:ℝ) ≤ F + P.defierShare := by linarith
        nlinarith [mul_nonneg h1 hFe.le, mul_nonneg h2 h3]
  · refine le_min ?_ ?_
    · rw [div_le_one hcpos]; linarith
    · rw [div_le_div_iff₀ hcpos hFe, hcs]
      by_cases hcase : P.reducedForm + δ ≤ F
      · nlinarith [mul_nonneg (sub_nonneg.mpr hde) (sub_nonneg.mpr hcase),
          mul_nonneg (sub_nonneg.mpr hcgu) hFe.le]
      · have hlt : F < P.reducedForm + δ := not_le.mp hcase
        have h1 : (0:ℝ) ≤ (F + P.defierShare) - P.complierGain := by linarith
        have h2 : (0:ℝ) ≤ P.reducedForm + δ - F := by linarith
        have h3 : (0:ℝ) ≤ F + P.defierShare := by linarith
        nlinarith [mul_nonneg h1 hFe.le, mul_nonneg h2 h3]

end Population

/-! ### Sharpness: an explicit four-type population -/

/-- Potential treatments of the four types: always-taker, never-taker, complier, defier. -/
def typeD (z : Bool) : Fin 4 → Bool := ![true, false, z, !z]

/-- The population attaining a target complier effect `b`: types weighted
`(p₀ - ē, 1 - p₁ - ē, F + ē, ē)`, compliers with gain `b`, defiers with gain `s`, and a common
direct effect `γ`. -/
noncomputable def attaining (p₀ p₁ e b s γ : ℝ) (hp₀ : e ≤ p₀) (hp₁ : e ≤ 1 - p₁)
    (hF : 0 < p₁ - p₀ + e) (he : 0 ≤ e) (hb : -1 ≤ b ∧ b ≤ 1) (hs : -1 ≤ s ∧ s ≤ 1) :
    Population (Fin 4) where
  w := ![p₀ - e, 1 - p₁ - e, p₁ - p₀ + e, e]
  w_nonneg := by
    intro i; fin_cases i <;> simp <;> linarith
  w_sum := by simp [Fin.sum_univ_four]; ring
  D := typeD
  Y d := ![0, 0, if d then max b 0 else max (-b) 0, if d then max s 0 else max (-s) 0]
  Y_nonneg := by
    intro d i; fin_cases i <;> cases d <;> simp
  Y_le_one := by
    intro d i
    fin_cases i <;> cases d <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Fin.reduceFinMk, Matrix.cons_val, sup_le_iff,
        zero_le_one, and_true] <;>
      linarith [hb.1, hb.2, hs.1, hs.2]
  g := fun _ => γ

/-- **Sharpness.** Every point of `[lowerBound, upperBound]` is the complier effect of a
population that reproduces `p₀`, `p₁`, `RF`, has at most `ε` defiers, and has average direct
effect of size at most `δ`. -/
theorem exists_population_of_mem_bounds {p₀ p₁ rf ε δ b : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : p₁ ≤ 1)
    (hF : p₀ < p₁) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hlo : lowerBound p₀ p₁ rf ε δ ≤ b) (hhi : b ≤ upperBound p₀ p₁ rf ε δ) :
    ∃ P : Population (Fin 4), P.takeUp false = p₀ ∧ P.takeUp true = p₁ ∧
      P.reducedForm = rf ∧ P.defierShare ≤ ε ∧ |P.directEffect| ≤ δ ∧ P.late = b := by
  set e := maxDefiers p₀ p₁ ε with he
  have he0 : 0 ≤ e := maxDefiers_nonneg hε hp₀ hp₁
  have hep₀ : e ≤ p₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hep₁ : e ≤ 1 - p₁ := (min_le_right _ _).trans (min_le_right _ _)
  have heε : e ≤ ε := min_le_left _ _
  have hFe : 0 < p₁ - p₀ + e := by linarith
  have hb1 : b ≤ 1 := hhi.trans (min_le_left _ _)
  have hb0 : -1 ≤ b := (le_max_left _ _).trans hlo
  have hbu : b * (p₁ - p₀ + e) ≤ rf + δ + e :=
    (le_div_iff₀ hFe).mp (hhi.trans (min_le_right _ _))
  have hbl : rf - δ - e ≤ b * (p₁ - p₀ + e) :=
    (div_le_iff₀ hFe).mp ((le_max_right _ _).trans hlo)
  -- the gap the defiers and the direct effect must absorb
  set t := (p₁ - p₀ + e) * b - rf with ht
  have ht1 : t ≤ e + δ := by linarith
  have ht2 : -(e + δ) ≤ t := by linarith
  set s := t / (e + δ) with hs
  set γ := -(δ * t / (e + δ)) with hγ
  have hsγ : e * s - γ = t := by
    rcases eq_or_lt_of_le (add_nonneg he0 hδ) with h0 | hpos
    · have he' : e = 0 := by linarith
      have hδ' : δ = 0 := by linarith
      have : t = 0 := by linarith
      simp [hs, hγ, he', hδ', this]
    · rw [hs, hγ]; field_simp; ring
  have hsb : -1 ≤ s ∧ s ≤ 1 := by
    rcases eq_or_lt_of_le (add_nonneg he0 hδ) with h0 | hpos
    · simp [hs, ← h0]
    · rw [hs]; constructor
      · rw [le_div_iff₀ hpos]; linarith
      · rw [div_le_iff₀ hpos]; linarith
  have hγb : |γ| ≤ δ := by
    rcases eq_or_lt_of_le (add_nonneg he0 hδ) with h0 | hpos
    · simp [hγ, ← h0, hδ]
    · rw [hγ, abs_neg, abs_div, abs_mul, abs_of_nonneg hδ, abs_of_pos hpos,
        div_le_iff₀ hpos]
      have : |t| ≤ e + δ := abs_le.mpr ⟨ht2, ht1⟩
      nlinarith [mul_le_mul_of_nonneg_left this hδ]
  let P := attaining p₀ p₁ e b s γ hep₀ hep₁ hFe he0 ⟨hb0, hb1⟩ hsb
  have hcs : P.complierShare = p₁ - p₀ + e := by
    simp [P, attaining, Population.complierShare, Population.complier, typeD,
      Fin.sum_univ_four, ind]
  have hcg : P.complierGain = (p₁ - p₀ + e) * b := by
    simp [P, attaining, Population.complierGain, Population.complier, typeD,
      Fin.sum_univ_four, ind]
  have hdg : P.defierGain = e * s := by
    simp [P, attaining, Population.defierGain, Population.defier, typeD,
      Fin.sum_univ_four, ind]
  have hde : P.directEffect = γ := by
    change ∑ ω, P.w ω * γ = γ
    rw [← Finset.sum_mul, P.w_sum, one_mul]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [P, attaining, Population.takeUp, typeD, Fin.sum_univ_four, ind]
  · simp [P, attaining, Population.takeUp, typeD, Fin.sum_univ_four, ind]
  · rw [P.reducedForm_eq, hcg, hdg, hde]; linarith
  · have hds : P.defierShare = e := by
      simp [P, attaining, Population.defierShare, Population.defier, typeD,
        Fin.sum_univ_four, ind]
    rw [hds]; exact heε
  · rw [hde]; exact hγb
  · rw [Population.late, hcg, hcs]; field_simp

/-! ### Refutation, sign robustness, and the cost of adding the two bounds -/

/-- **Breakdown frontier.** The bounds are consistent exactly when `|RF| ≤ F + δ + 2ē`. -/
theorem bounds_nonempty_iff {p₀ p₁ rf ε δ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : p₁ ≤ 1)
    (hF : p₀ < p₁) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    lowerBound p₀ p₁ rf ε δ ≤ upperBound p₀ p₁ rf ε δ ↔
      |rf| ≤ p₁ - p₀ + δ + 2 * maxDefiers p₀ p₁ ε := by
  set e := maxDefiers p₀ p₁ ε
  have he0 : 0 ≤ e := maxDefiers_nonneg hε hp₀ hp₁
  have hFe : 0 < p₁ - p₀ + e := by linarith
  unfold lowerBound upperBound
  rw [abs_le]
  constructor
  · intro h
    have h1 := (le_max_left _ _).trans (h.trans (min_le_right _ _))
    have h2 := (le_max_right _ _).trans (h.trans (min_le_left _ _))
    rw [le_div_iff₀ hFe] at h1
    rw [div_le_iff₀ hFe] at h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine max_le (le_min (by norm_num) ?_) (le_min ?_ ?_)
    · rw [le_div_iff₀ hFe]; linarith
    · rw [div_le_iff₀ hFe]; linarith
    · rw [div_le_div_iff_of_pos_right hFe]; linarith

/-- **Refutation.** If `|RF| > F + δ + 2ē`, no population with a positive first stage, at most
`ε` defiers and average direct effect at most `δ` produces the data. -/
theorem not_exists_population_of_refuted {Ω : Type*} [Fintype Ω] (P : Population Ω)
    {ε δ : ℝ} (hF : 0 < P.firstStage) (hε : P.defierShare ≤ ε) (hδ : |P.directEffect| ≤ δ) :
    |P.reducedForm| ≤ P.takeUp true - P.takeUp false + δ +
      2 * maxDefiers (P.takeUp false) (P.takeUp true) ε := by
  have hε0 : 0 ≤ ε := P.defierShare_nonneg.trans hε
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  have hp₀ : 0 ≤ P.takeUp false := P.defierShare_nonneg.trans P.defierShare_le_takeUp_false
  have hp₁ : P.takeUp true ≤ 1 := by
    have := P.defierShare_le_one_sub_takeUp_true; linarith [P.defierShare_nonneg]
  have hF' : P.takeUp false < P.takeUp true := by unfold Population.firstStage at hF; linarith
  have h := P.late_mem_bounds hF hε hδ
  exact (bounds_nonempty_iff hp₀ hp₁ hF' hε0 hδ0).mp (h.1.trans h.2)

/-- **Sign robustness.** The sharp lower bound is positive exactly when `δ + ē < RF`. -/
theorem lowerBound_pos_iff {p₀ p₁ rf ε δ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : p₁ ≤ 1)
    (hF : p₀ < p₁) (hε : 0 ≤ ε) :
    0 < lowerBound p₀ p₁ rf ε δ ↔ δ + maxDefiers p₀ p₁ ε < rf := by
  have hFe : 0 < p₁ - p₀ + maxDefiers p₀ p₁ ε := by
    linarith [maxDefiers_nonneg hε hp₀ hp₁]
  unfold lowerBound
  rw [lt_max_iff]
  constructor
  · rintro (h | h)
    · norm_num at h
    · rw [lt_div_iff₀ hFe] at h; linarith
  · intro h; right; rw [lt_div_iff₀ hFe]; linarith

/-- **Adding the two one-at-a-time bounds overstates the joint bound.** With first stage `F`,
reduced form `RF`, direct-effect bound `δ` and defier share `ē`, the exclusion-only excess
`δ / F` plus the monotonicity-only excess `(RF + ē) / (F + ē) - RF / F` exceeds the joint excess
`(RF + δ + ē) / (F + ē) - RF / F` by exactly `δ ē / (F (F + ē))`. -/
theorem naive_sum_excess {F rf δ e : ℝ} (hF : 0 < F) (he : 0 ≤ e) :
    ((rf + δ) / F - rf / F) + ((rf + e) / (F + e) - rf / F) -
        ((rf + δ + e) / (F + e) - rf / F) = δ * e / (F * (F + e)) := by
  have hFe : 0 < F + e := by linarith
  field_simp
  ring

/-- The overstatement is strict when both violations are active. -/
theorem naive_sum_excess_pos {F rf δ e : ℝ} (hF : 0 < F) (he : 0 < e) (hδ : 0 < δ) :
    (rf + δ + e) / (F + e) - rf / F <
      ((rf + δ) / F - rf / F) + ((rf + e) / (F + e) - rf / F) := by
  have h := naive_sum_excess (rf := rf) (δ := δ) hF he.le
  have : 0 < δ * e / (F * (F + e)) := by positivity
  linarith

/-! ### A worked example

Take `p₀ = 1/5`, `p₁ = 7/10`, `RF = 1/5`, so `F = 1/2` and the Wald ratio is `2/5`. Allow
`ε = 1/10` defiers and a direct effect of `δ = 1/20`. Then `ē = 1/10` and the sharp interval is
`[1/12, 7/12]`. Exclusion alone gives `[3/10, 1/2]`, monotonicity alone `[1/6, 1/2]`; adding
their upward excesses gives `3/5`, which overstates the joint upper bound by `1/60`. -/

theorem example_maxDefiers : maxDefiers (1 / 5) (7 / 10) (1 / 10) = 1 / 10 := by
  unfold maxDefiers; norm_num

theorem example_upperBound : upperBound (1 / 5) (7 / 10) (1 / 5) (1 / 10) (1 / 20) = 7 / 12 := by
  unfold upperBound; rw [example_maxDefiers]; norm_num

theorem example_lowerBound : lowerBound (1 / 5) (7 / 10) (1 / 5) (1 / 10) (1 / 20) = 1 / 12 := by
  unfold lowerBound; rw [example_maxDefiers]; norm_num

theorem example_sign_robust : 0 < lowerBound (1 / 5) (7 / 10) (1 / 5) (1 / 10) (1 / 20) := by
  rw [example_lowerBound]; norm_num

theorem example_naive_excess :
    ((1 / 5 + 1 / 20) / (1 / 2) - (1 / 5) / (1 / 2) : ℝ) +
        ((1 / 5 + 1 / 10) / (1 / 2 + 1 / 10) - (1 / 5) / (1 / 2)) -
        ((1 / 5 + 1 / 20 + 1 / 10) / (1 / 2 + 1 / 10) - (1 / 5) / (1 / 2)) = 1 / 60 := by
  norm_num

end MathEconLib.Econometrics.TwoViolationIV
