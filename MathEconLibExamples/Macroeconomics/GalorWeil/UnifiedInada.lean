/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnResult
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An infinite right marginal return at zero and a temporary schooling reversal

Replace the education component only below 1/100, a range the historical
recursion never visits except at zero. The splice preserves the value and
matches the tangent at the join. Infinite marginal return means that every
finite bound on the right difference quotient is eventually exceeded.
This modification of the worked example is a theoretical construction.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth:
From Malthusian Stagnation to the Demographic Transition and Beyond*,
*American Economic Review* **90**(4), 806–828, Sections I–II.
[Paper](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Historical.Inada

def left (e : ℝ) := 42 * (9900 * e + 20 * Real.sqrt e) / 10201
def right (e : ℝ) := 42 * e / (1 + e)
def gain (e : ℝ) := if e < 1 / 100 then left e else right e
def Gstar (e L : ℝ) := 6 * L / (13 / 2 + L) + gain e
def model : Model := { P with innov := Gstar }

theorem join : left (1/100) = right (1/100) := by
  have he : Real.sqrt (1/100) = 1/10 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  norm_num [left, right, he]

theorem gain_zero : gain 0 = 0 := by norm_num [gain, left]

theorem left_mono : StrictMono left := by
  intro x y h
  unfold left
  linarith only [Real.sqrt_le_sqrt h.le, h]

theorem right_mono {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : right x < right y := by
  have hy := hx.trans h.le
  unfold right
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [h]

theorem gain_mono : StrictMonoOn gain (Set.Ici 0) := by
  intro x hx y _ h
  unfold gain
  split_ifs with h₁ h₂
  · exact left_mono h
  · refine (left_mono h₁).trans_le ?_
    rw [join]
    rcases (le_of_not_gt h₂).eq_or_lt with he|he
    · rw [he]
    · exact (right_mono (by norm_num) he).le
  · exfalso; linarith
  · exact right_mono hx h

theorem ordered_star : InnovationOrder model := by
  intro x y L K hx hxy hL hLK
  have hp := ordered 0 0 L K le_rfl le_rfl hL hLK
  change G 0 L ≤ G 0 K at hp
  simp only [G, mul_zero, zero_div, add_zero] at hp
  exact add_le_add hp (gain_mono.monotoneOn (show x ∈ Set.Ici (0:ℝ) from hx) (hx.trans hxy) hxy)

theorem regular_star : model.Regular := by
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh, hi, _⟩ := regular
  refine ⟨ha, hb, hc, hd, he, hf, hg, hh, hi, ?_⟩
  intro e L he hL
  have hg := gain_mono.monotoneOn
    (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) (show e ∈ Set.Ici 0 from he) he
  rw [gain_zero] at hg
  change 0 ≤ Gstar e L
  unfold Gstar
  exact add_nonneg (by positivity) hg

/-- Infinite right slope, with the same neighborhood for every population. -/
theorem infinite_origin (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L e : ℝ, 0 < e → e < δ →
      M < (model.innov e L - model.innov 0 L) / e := by
  let d := 1 / (100 * (|M| + 1))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min (1/100) (d^2), lt_min (by norm_num) (by positivity), ?_⟩
  intro L e he hes
  obtain ⟨hsmall, hsq⟩ := lt_min_iff.mp hes
  have hs : 0 < Real.sqrt e := Real.sqrt_pos.mpr he
  have hsd : Real.sqrt e < d := (Real.sqrt_lt' hd).mpr hsq
  have ha := (lt_div_iff₀ (by positivity : 0 < 100 * (|M| + 1))).mp hsd
  have hms : M * Real.sqrt e < 1 / 100 := by
    nlinarith only [ha, mul_le_mul_of_nonneg_right (le_abs_self M) hs.le, hs]
  have hm := mul_lt_mul_of_pos_right hms hs
  rw [mul_assoc, ← sq, Real.sq_sqrt he.le] at hm
  rw [lt_div_iff₀ he]
  change M * e < Gstar e L - Gstar 0 L
  unfold Gstar
  rw [gain_zero, gain, ite_eq_left hsmall, left]
  linarith only [hm, hs, he]

attribute [local irreducible] history

private theorem gap_of_high {a : Box} {s : State} (h : Inside a s)
    (ha : 21 / 20 ≤ a.gl) : 1 / 100 ≤ s.e := by
  have hg := ha.trans h.2.1
  rw [h.1, Return.E]
  apply le_trans _ (le_max_right _ _)
  rw [le_div_iff₀ (by linarith : 0 < s.g + 3)]
  linarith

/-- Every positive realized investment is outside the modified region. -/
theorem education_gap (t : ℕ) : (history t).e = 0 ∨ 1 / 100 ≤ (history t).e := by
  by_cases ht : t ≤ 2
  · exact Or.inl ((corner_calendar t).mpr (.inl ht)).2.1
  match t with
  | 0 | 1 | 2 => omega
  | 3 => exact .inl onset.1
  | 4 => exact .inr (gap_of_high inside4 (by norm_num [b4]))
  | 5 => exact .inl back.2.1
  | 6 => exact .inl restarted.1
  | 7 => exact .inr (gap_of_high inside7 (by norm_num [b7]))
  | 8 => exact .inr (gap_of_high inside8 (by norm_num [b8]))
  | t + 9 => exact .inr (le_trans (by norm_num) (permanent _ (by omega)).1)

theorem same_rate (t : ℕ) : rate model (history t) = rate P (history t) := by
  change Gstar _ _ = G _ _
  unfold Gstar G
  rcases education_gap t with he|he
  · rw [he, gain_zero]
    simp
  · rw [gain, ite_eq_right he.not_gt, right]

theorem same_school (t : ℕ) : school model (history t) = school P (history t) := by
  rw [school, same_rate]
  rfl

theorem same_step (t : ℕ) : step model (history t) = step P (history t) := by
  have hn : births model (history t) = births P (history t) := by
    rw [births, same_school]
    rfl
  rw [step, same_school, same_rate, hn, step]

theorem entire_path (t : ℕ) : path model start t = history t := by
  induction t with
  | zero => rw [history_zero]; rfl
  | succ t ih => rw [path_step, ih, same_step, advance]

theorem same_corner (t : ℕ) :
    AtMalthusianCorner model (path model start t) ↔ t ≤ 2 ∨ t = 5 := by
  rw [entire_path, ← corner_calendar, AtMalthusianCorner, same_school]
  have hn : births model (history t) = births P (history t) := by
    rw [births, same_school]; rfl
  simp only [AtMalthusianCorner, consumption, hn, same_school]
  rfl

theorem same_modern : ModernGrowth model (path model start) := by
  rw [show path model start = history from funext entire_path]
  exact ⟨modern.aggregate, modern.resources, modern.income, modern.population,
    modern.child_time, modern.education, modern.above_frontier⟩

end MathEconLibExamples.Macroeconomics.GalorWeil.Historical.Inada
end
