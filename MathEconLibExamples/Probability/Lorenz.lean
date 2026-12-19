/-
Copyright (c) 2026 Michel Hua, Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua, Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Gini
public import MathEconLib.Probability.FinDist.Lorenz
import Mathlib.Tactic.IntervalCases

/-!
# Top shares of inference energy, water and emissions from three reported statistics

For each resource used per ChatGPT or Codex query, the report cited below gives only three numbers
(Table 1): the median, the 90th percentile and the mean. Queries are weighted to match traffic, so
the setting is a weighted finite distribution `d : FinDist α` with a resource `x : α → ℝ`.

From a median `m`, a 90th percentile `r` and a mean `μ > 0` alone, the bottom 90% of queries use
at most `(m / 2 + 2 r / 5) / μ` of the total (`topDecile_ge_of_stats`), and the bottom half at most
`(m / 2) / μ` (`topHalf_ge_of_stats`). When `m ≤ r` and the top value `(μ - m / 2 - 2 r / 5) / 0.1`
is at least `r`, the top-decile bound is attained by a distribution on three points
(`exists_topDecile_eq`, an instance of `FinDist.exists_one_sub_lorenz_eq_of_quantiles`).

The rows of Table 1, with the top decile's guaranteed share. Each bound assumes that at least 50%
and 90% of the same query weight lie at or below the displayed thresholds, and a weighted mean equal
to the displayed mean:

* energy: median `0.33` Wh, p90 `2.7` Wh, mean `2.9` Wh; top 10% holds at least 57%
  (`energy_topDecile_share_ge`);
* direct (onsite) water: `0.002`, `1.0`, `0.97` mL; at least 58.6%
  (`directWater_topDecile_share_ge`);
* indirect water (U.S. only): `0.91`, `11`, `11` mL; at least 55.8%
  (`indirectWater_topDecile_share_ge`);
* indirect water excluding hydropower (U.S. only): `0.55`, `4.9`, `5.7` mL; at least 60.7%
  (`indirectWaterExHydro_topDecile_share_ge`);
* emissions (U.S. only): `0.15`, `1.5`, `1.5` g CO2e; at least 55%
  (`emissions_topDecile_share_ge`).

The bounds are sharp: the `_topDecile_sharp` theorems exhibit a distribution with the row's mean
and at least 50% and 90% of its weight at or below the row's thresholds, whose top decile holds
exactly `1 - (m / 2 + 2 r / 5) / μ` (for energy,
`331/580 ≈ 57.07%`). The top half
of queries uses at least 94% of the energy (`energy_topHalf_share_ge`). The decimals of the report
are written as fractions. The report states that the means are skewed by heavy users but gives no
share.

The guarantees use the displayed values exactly. If each figure is only correct to half a unit in
its last displayed digit, the worst case (medians and 90th percentiles at the top of their
rounding intervals, means at the bottom) gives top-decile shares of at least 55.5% (energy), 56.3%
(direct water), 51.8% (indirect water), 60.0% (excluding hydropower) and 51.8% (emissions), so the
headline shares should not be quoted as robust to rounding.

## References

Chun, Donnelly, Mohammad, Gaubert (2026), *Inference Water and Energy Use*, OpenAI, Table 1.
<https://cdn.openai.com/pdf/inference-energy-and-water-use.pdf>.
-/

@[expose] public section

namespace MathEconLib.Probability.LorenzExamples

open FinDist

variable {α : Type*} [Fintype α]

/-! ### Bounds from a median, a 90th percentile and a mean -/

/-- **Top decile from three statistics.** If half of the mass has `x ≤ m`, nine tenths has
`x ≤ r`, and the mean is `μ > 0`, the top tenth holds at least `1 - (m / 2 + 2 r / 5) / μ` of the
total. -/
theorem topDecile_ge_of_stats (d : FinDist α) (x : α → ℝ) {m r μ : ℝ} (hμ : 0 < μ)
    (hmedian : 1 / 2 ≤ d.probEvent {a | x a ≤ m}) (hp90 : 9 / 10 ≤ d.probEvent {a | x a ≤ r})
    (hmean : d.expect x = μ) :
    1 - (m / 2 + 2 * r / 5) / μ ≤ 1 - d.lorenz x (9 / 10) := by
  have h₁ : d.bottomMass x (1 / 2) ≤ 1 / 2 * m :=
    d.bottomMass_le_of_quantile x (by norm_num) hmedian
  have h₂ : d.bottomMass x (9 / 10) ≤ d.bottomMass x (1 / 2) + (9 / 10 - 1 / 2) * r :=
    d.bottomMass_le_add x (by norm_num) (by norm_num) hp90
  have h₃ : d.lorenz x (9 / 10) ≤ (m / 2 + 2 * r / 5) / μ := by
    rw [lorenz, hmean]
    exact div_le_div_of_nonneg_right (by linarith) hμ.le
  linarith

/-- **Top half from two statistics.** If half of the mass has `x ≤ m` and the mean is `μ > 0`, the
top half holds at least `1 - (m / 2) / μ` of the total. -/
theorem topHalf_ge_of_stats (d : FinDist α) (x : α → ℝ) {m μ : ℝ} (hμ : 0 < μ)
    (hmedian : 1 / 2 ≤ d.probEvent {a | x a ≤ m}) (hmean : d.expect x = μ) :
    1 - (m / 2) / μ ≤ 1 - d.lorenz x (1 / 2) := by
  have h₁ : d.bottomMass x (1 / 2) ≤ 1 / 2 * m :=
    d.bottomMass_le_of_quantile x (by norm_num) hmedian
  have h₂ : d.lorenz x (1 / 2) ≤ (m / 2) / μ := by
    rw [lorenz, hmean]
    exact div_le_div_of_nonneg_right (by linarith) hμ.le
  linarith

/-- The levels `0`, `1/2` and `9/10`. -/
noncomputable def decileLevel : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | _ + 2 => 9 / 10

/-- The quantiles: the median `m` at level `1/2` and the 90th percentile `r` at level `9/10`. -/
def decileQuantile (m r : ℝ) : ℕ → ℝ
  | 0 => m
  | _ + 1 => r

/-- The stacked bound at the levels `1/2` and `9/10` is `m / 2 + 2 r / 5`. -/
theorem sum_decile (m r : ℝ) :
    ∑ i ∈ Finset.range 2, (decileLevel (i + 1) - decileLevel i) * decileQuantile m r i =
      m / 2 + 2 * r / 5 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  change ((1 / 2 : ℝ) - 0) * m + (9 / 10 - 1 / 2) * r = m / 2 + 2 * r / 5
  ring

/-- **Sharpness of the top-decile bound.** If `m ≤ r` and the top value `(μ - m/2 - 2r/5) / 0.1` is
at least `r`, some distribution on three points has mean `μ`, `1 / 2 ≤ P(x ≤ m)`,
`9 / 10 ≤ P(x ≤ r)`, and `1 - lorenz` at `9 / 10` equal to `1 - (m / 2 + 2 r / 5) / μ`. When
`0 < μ`, this is the share held by its top decile. The distribution puts mass `1 / 2` at `m`,
`2 / 5` at `r` and `1 / 10` at the top value, so also `P(x ≥ m) = 1` and `P(x ≥ r) ≥ 1 / 2`, with
equality when `m < r` (when `m = r`, all the mass is at or above `r`). So `m` is a median and `r` a
90th percentile in the usual two-sided sense, and the bound is sharp for the reported statistics
read as quantiles, not only for the one-sided hypotheses. -/
theorem exists_topDecile_eq {m r μ : ℝ} (hmr : m ≤ r)
    (hr : r ≤ (μ - (m / 2 + 2 * r / 5)) / (1 / 10)) :
    ∃ (d : FinDist (Fin 3)) (x : Fin 3 → ℝ), d.expect x = μ ∧
      1 / 2 ≤ d.probEvent {a | x a ≤ m} ∧ 9 / 10 ≤ d.probEvent {a | x a ≤ r} ∧
      1 - d.lorenz x (9 / 10) = 1 - (m / 2 + 2 * r / 5) / μ := by
  have h2 : decileLevel 2 = 9 / 10 := rfl
  have hp : ∀ i < 2, decileLevel i ≤ decileLevel (i + 1) := by
    intro i hi
    interval_cases i
    · change (0 : ℝ) ≤ 1 / 2
      norm_num
    · change (1 / 2 : ℝ) ≤ 9 / 10
      norm_num
  have hpn : decileLevel 2 < 1 := by
    rw [h2]
    norm_num
  have hq : ∀ i j, i ≤ j → j < 2 → decileQuantile m r i ≤ decileQuantile m r j := by
    intro i j hij hj
    interval_cases j <;> interval_cases i
    · exact le_rfl
    · exact hmr
    · exact le_rfl
  have hμ : ∀ j < 2, decileQuantile m r j ≤
      (μ - ∑ i ∈ Finset.range 2, (decileLevel (i + 1) - decileLevel i) * decileQuantile m r i) /
        (1 - decileLevel 2) := by
    intro j hj
    rw [sum_decile, h2, show (1 : ℝ) - 9 / 10 = 1 / 10 by norm_num]
    interval_cases j
    · exact hmr.trans hr
    · exact hr
  obtain ⟨d, x, hmean, hquant, -, hL⟩ :=
    FinDist.exists_one_sub_lorenz_eq_of_quantiles (p := decileLevel)
      (q := decileQuantile m r) (μ := μ) rfl 2 hp hpn hq hμ
  rw [h2, sum_decile] at hL
  exact ⟨d, x, hmean, hquant 0 (by norm_num), hquant 1 (by norm_num), hL⟩

/-! ### Energy -/

/-- **Energy, top decile.** With median `0.33` Wh, 90th percentile `2.7` Wh and mean `2.9` Wh,
the top 10% of queries use at least 57% of the energy. -/
theorem energy_topDecile_share_ge (d : FinDist α) (energy : α → ℝ)
    (hmedian : 1 / 2 ≤ d.probEvent {a | energy a ≤ 33 / 100})
    (hp90 : 9 / 10 ≤ d.probEvent {a | energy a ≤ 27 / 10})
    (hmean : d.expect energy = 29 / 10) :
    57 / 100 ≤ 1 - d.lorenz energy (9 / 10) := by
  refine le_trans ?_ (topDecile_ge_of_stats d energy (by norm_num) hmedian hp90 hmean)
  norm_num

/-- **Energy, top half.** With median `0.33` Wh and mean `2.9` Wh, the top half of queries use at
least 94% of the energy. -/
theorem energy_topHalf_share_ge (d : FinDist α) (energy : α → ℝ)
    (hmedian : 1 / 2 ≤ d.probEvent {a | energy a ≤ 33 / 100})
    (hmean : d.expect energy = 29 / 10) :
    47 / 50 ≤ 1 - d.lorenz energy (1 / 2) := by
  refine le_trans ?_ (topHalf_ge_of_stats d energy (by norm_num) hmedian hmean)
  norm_num

/-- **Energy, sharpness.** Some distribution with the reported energy statistics has a top decile
using exactly `331/580 ≈ 57.07%` of the energy. -/
theorem energy_topDecile_sharp :
    ∃ (d : FinDist (Fin 3)) (x : Fin 3 → ℝ), d.expect x = 29 / 10 ∧
      1 / 2 ≤ d.probEvent {a | x a ≤ 33 / 100} ∧ 9 / 10 ≤ d.probEvent {a | x a ≤ 27 / 10} ∧
      1 - d.lorenz x (9 / 10) = 331 / 580 := by
  obtain ⟨d, x, h₁, h₂, h₃, h₄⟩ :=
    exists_topDecile_eq (m := 33 / 100) (r := 27 / 10) (μ := 29 / 10) (by norm_num) (by norm_num)
  exact ⟨d, x, h₁, h₂, h₃, h₄.trans (by norm_num)⟩

/-! ### Direct (onsite) water -/

/-- **Direct water, top decile.** With median `0.002` mL, 90th percentile `1.0` mL and mean
`0.97` mL, the top 10% of queries use at least 58.6% of the onsite water. -/
theorem directWater_topDecile_share_ge (d : FinDist α) (water : α → ℝ)
    (hmedian : 1 / 2 ≤ d.probEvent {a | water a ≤ 1 / 500})
    (hp90 : 9 / 10 ≤ d.probEvent {a | water a ≤ 1})
    (hmean : d.expect water = 97 / 100) :
    293 / 500 ≤ 1 - d.lorenz water (9 / 10) := by
  refine le_trans ?_ (topDecile_ge_of_stats d water (by norm_num) hmedian hp90 hmean)
  norm_num

/-- **Direct water, sharpness.** Some distribution with these statistics has a top decile using
exactly `1 - 0.401 / 0.97 = 569/970 ≈ 58.66%` of the onsite water. -/
theorem directWater_topDecile_sharp :
    ∃ (d : FinDist (Fin 3)) (x : Fin 3 → ℝ), d.expect x = 97 / 100 ∧
      1 / 2 ≤ d.probEvent {a | x a ≤ 1 / 500} ∧ 9 / 10 ≤ d.probEvent {a | x a ≤ 1} ∧
      1 - d.lorenz x (9 / 10) = 569 / 970 := by
  obtain ⟨d, x, h₁, h₂, h₃, h₄⟩ :=
    exists_topDecile_eq (m := 1 / 500) (r := 1) (μ := 97 / 100) (by norm_num) (by norm_num)
  exact ⟨d, x, h₁, h₂, h₃, h₄.trans (by norm_num)⟩

/-! ### Indirect water (U.S. only) -/

/-- **Indirect water, top decile.** With median `0.91` mL, 90th percentile `11` mL and mean
`11` mL, the top 10% of queries use at least 55.8% of the indirect water. -/
theorem indirectWater_topDecile_share_ge (d : FinDist α) (water : α → ℝ)
    (hmedian : 1 / 2 ≤ d.probEvent {a | water a ≤ 91 / 100})
    (hp90 : 9 / 10 ≤ d.probEvent {a | water a ≤ 11})
    (hmean : d.expect water = 11) :
    279 / 500 ≤ 1 - d.lorenz water (9 / 10) := by
  refine le_trans ?_ (topDecile_ge_of_stats d water (by norm_num) hmedian hp90 hmean)
  norm_num

/-- **Indirect water, sharpness.** Some distribution with these statistics has a top decile using
exactly `1 - 4.855 / 11 = 1229/2200 ≈ 55.86%` of the indirect water. -/
theorem indirectWater_topDecile_sharp :
    ∃ (d : FinDist (Fin 3)) (x : Fin 3 → ℝ), d.expect x = 11 ∧
      1 / 2 ≤ d.probEvent {a | x a ≤ 91 / 100} ∧ 9 / 10 ≤ d.probEvent {a | x a ≤ 11} ∧
      1 - d.lorenz x (9 / 10) = 1229 / 2200 := by
  obtain ⟨d, x, h₁, h₂, h₃, h₄⟩ :=
    exists_topDecile_eq (m := 91 / 100) (r := 11) (μ := 11) (by norm_num) (by norm_num)
  exact ⟨d, x, h₁, h₂, h₃, h₄.trans (by norm_num)⟩

/-! ### Indirect water excluding hydropower (U.S. only) -/

/-- **Indirect water excluding hydropower, top decile.** With median `0.55` mL, 90th percentile
`4.9` mL and mean `5.7` mL, the top 10% of queries use at least 60.7% of this water. -/
theorem indirectWaterExHydro_topDecile_share_ge (d : FinDist α) (water : α → ℝ)
    (hmedian : 1 / 2 ≤ d.probEvent {a | water a ≤ 55 / 100})
    (hp90 : 9 / 10 ≤ d.probEvent {a | water a ≤ 49 / 10})
    (hmean : d.expect water = 57 / 10) :
    607 / 1000 ≤ 1 - d.lorenz water (9 / 10) := by
  refine le_trans ?_ (topDecile_ge_of_stats d water (by norm_num) hmedian hp90 hmean)
  norm_num

/-- **Indirect water excluding hydropower, sharpness.** Some distribution with these statistics
has a top decile using exactly `1 - 2.235 / 5.7 = 231/380 ≈ 60.79%` of this water. -/
theorem indirectWaterExHydro_topDecile_sharp :
    ∃ (d : FinDist (Fin 3)) (x : Fin 3 → ℝ), d.expect x = 57 / 10 ∧
      1 / 2 ≤ d.probEvent {a | x a ≤ 55 / 100} ∧ 9 / 10 ≤ d.probEvent {a | x a ≤ 49 / 10} ∧
      1 - d.lorenz x (9 / 10) = 231 / 380 := by
  obtain ⟨d, x, h₁, h₂, h₃, h₄⟩ :=
    exists_topDecile_eq (m := 55 / 100) (r := 49 / 10) (μ := 57 / 10) (by norm_num) (by norm_num)
  exact ⟨d, x, h₁, h₂, h₃, h₄.trans (by norm_num)⟩

/-! ### Emissions (U.S. only) -/

/-- **Emissions, top decile.** With median `0.15` g CO2e, 90th percentile `1.5` g and mean
`1.5` g, the top 10% of queries account for at least 55% of the emissions. -/
theorem emissions_topDecile_share_ge (d : FinDist α) (co2 : α → ℝ)
    (hmedian : 1 / 2 ≤ d.probEvent {a | co2 a ≤ 15 / 100})
    (hp90 : 9 / 10 ≤ d.probEvent {a | co2 a ≤ 3 / 2})
    (hmean : d.expect co2 = 3 / 2) :
    11 / 20 ≤ 1 - d.lorenz co2 (9 / 10) := by
  refine le_trans ?_ (topDecile_ge_of_stats d co2 (by norm_num) hmedian hp90 hmean)
  norm_num

/-- **Emissions, sharpness.** Some distribution with these statistics has a top decile accounting
for exactly 55% of the emissions. -/
theorem emissions_topDecile_sharp :
    ∃ (d : FinDist (Fin 3)) (x : Fin 3 → ℝ), d.expect x = 3 / 2 ∧
      1 / 2 ≤ d.probEvent {a | x a ≤ 15 / 100} ∧ 9 / 10 ≤ d.probEvent {a | x a ≤ 3 / 2} ∧
      1 - d.lorenz x (9 / 10) = 11 / 20 := by
  obtain ⟨d, x, h₁, h₂, h₃, h₄⟩ :=
    exists_topDecile_eq (m := 15 / 100) (r := 3 / 2) (μ := 3 / 2) (by norm_num) (by norm_num)
  exact ⟨d, x, h₁, h₂, h₃, h₄.trans (by norm_num)⟩

/-! ### Fractional cutoff at an atom (#590) -/

/-- Three quarters of the weight at outcome zero and one quarter at outcome one. -/
noncomputable def unequalCutoffLaw : FinDist (Fin 2) :=
  ⟨fun a ↦ if a = 0 then 3 / 4 else 1 / 4,
    fun a ↦ by
      change 0 ≤ (if a = 0 then (3 : ℝ) / 4 else 1 / 4)
      split_ifs <;> norm_num,
    by rw [Fin.sum_univ_two]; norm_num⟩

/-- The two outcomes carry values zero and four. -/
def unequalCutoffValue (a : Fin 2) : ℝ := if a = 0 then 0 else 4

/-- The bottom seven eighths includes one eighth of the mass at four,
so it carries exactly one half. -/
theorem unequalCutoff_bottomMass :
    unequalCutoffLaw.bottomMass unequalCutoffValue (7 / 8) = 1 / 2 := by
  have h₀ : unequalCutoffLaw 0 = (3 : ℝ) / 4 := rfl
  have h₁ : unequalCutoffLaw 1 = (1 : ℝ) / 4 := rfl
  have hl : unequalCutoffLaw.probEvent {a | unequalCutoffValue a < 4} ≤ 7 / 8 := by
    rw [probEvent_eq_sum_ite, Fin.sum_univ_two]
    norm_num [unequalCutoffValue, h₀, h₁]
  have hu : (7 : ℝ) / 8 ≤ unequalCutoffLaw.probEvent {a | unequalCutoffValue a ≤ 4} := by
    rw [probEvent_eq_sum_ite, Fin.sum_univ_two]
    norm_num [unequalCutoffValue, h₀, h₁]
  rw [unequalCutoffLaw.bottomMass_cutoff_eq unequalCutoffValue hl hu,
    expect_eq_sum, Fin.sum_univ_two]
  norm_num [unequalCutoffValue, smul_eq_mul, pmf_eq_coe, h₀, h₁]

/-- The unequal-weight example has mean one. -/
theorem unequalCutoff_mean : unequalCutoffLaw.expect unequalCutoffValue = 1 := by
  have h₀ : unequalCutoffLaw 0 = (3 : ℝ) / 4 := rfl
  have h₁ : unequalCutoffLaw 1 = (1 : ℝ) / 4 := rfl
  rw [expect_eq_sum, Fin.sum_univ_two]
  norm_num [unequalCutoffValue, smul_eq_mul, pmf_eq_coe, h₀, h₁]

/-- The unequal-weight example has Gini coefficient `3 / 4`: the two outcomes differ by four, the
pair carries weight `2 * (3 / 4) * (1 / 4)`, and the mean is one. -/
theorem unequalCutoff_gini : unequalCutoffLaw.gini unequalCutoffValue = 3 / 4 := by
  have h₀ : unequalCutoffLaw 0 = (3 : ℝ) / 4 := rfl
  have h₁ : unequalCutoffLaw 1 = (1 : ℝ) / 4 := rfl
  rw [unequalCutoffLaw.gini_eq_sum_abs unequalCutoffValue (by rw [unequalCutoff_mean]; norm_num),
    unequalCutoff_mean]
  simp only [Fin.sum_univ_two]
  norm_num [unequalCutoffValue, h₀, h₁]

/-- Giving both outcomes the mean payoff raises the Lorenz curve, so the Gini coefficient is at
most the original `3 / 4`. -/
theorem equalized_gini_le_unequalCutoff : unequalCutoffLaw.gini (fun _ ↦ 1) ≤ 3 / 4 := by
  rw [← unequalCutoff_gini]
  refine unequalCutoffLaw.gini_le_of_lorenz_ge (fun _ ↦ 1) unequalCutoffLaw unequalCutoffValue
    (fun _ ↦ zero_le_one) ?_ ?_
  · intro a
    unfold unequalCutoffValue
    split_ifs <;> norm_num
  · intro p hp
    have hl : unequalCutoffLaw.probEvent {a : Fin 2 | (1 : ℝ) < 1} ≤ p := by
      simpa [probEvent_eq_sum_ite] using hp.1
    have hu : p ≤ unequalCutoffLaw.probEvent {a : Fin 2 | (1 : ℝ) ≤ 1} := by
      simpa [probEvent_eq_sum_ite, unequalCutoffLaw.sum_one] using hp.2
    calc
      unequalCutoffLaw.lorenz unequalCutoffValue p ≤ p :=
        unequalCutoffLaw.lorenz_le_self unequalCutoffValue (by rw [unequalCutoff_mean]; norm_num) hp
      _ = unequalCutoffLaw.lorenz (fun _ ↦ 1) p := by
        rw [FinDist.lorenz, unequalCutoffLaw.bottomMass_cutoff_eq (fun _ ↦ 1) hl hu]
        simp [FinDist.expect_const]

end MathEconLib.Probability.LorenzExamples
