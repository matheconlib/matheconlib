/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Probability.FinDist.Lorenz

/-!
# Top shares of inference energy from three reported statistics

For the energy used per ChatGPT or Codex query, the report cited below gives only three numbers
(Table 1): a median of `0.33` Wh, a 90th percentile of `2.7` Wh and a mean of `2.9` Wh. Queries are
weighted to match traffic, so the setting is a weighted finite distribution `d : FinDist α` with
energy `energy : α → ℝ`.

* `topDecile_share_ge`: from these three numbers alone, the top 10% of queries use at least 57% of
  the energy, since the bottom 90% use at most `(0.5 · 0.33 + 0.4 · 2.7) / 2.9 ≈ 42.9%`.
* `topHalf_share_ge`: the top half of queries use at least 94% of the energy.
* `extremal_topDecile_share`: the bound is sharp. Mass `1/2` at `0.33` Wh, `2/5` at `2.7` Wh and
  `1/10` at `16.55` Wh has the reported median, 90th percentile and mean, and its top decile uses
  exactly `331/580 ≈ 57.07%` of the energy.

Both bounds apply `FinDist.bottomMass_le_of_quantile` and `FinDist.bottomMass_le_add`; sharpness
applies `FinDist.bottomMass_probEvent_eq`. The decimals of the report are written as fractions.
The report states that the means are skewed by heavy users but gives no share.

## References

Chun, Donnelly, Mohammad, Gaubert (2026), *Inference Water and Energy Use*, OpenAI, Table 1.
<https://cdn.openai.com/pdf/inference-energy-and-water-use.pdf>.
-/

@[expose] public section

namespace MathEconLib.Probability.LorenzExamples

open FinDist

variable {α : Type*} [Fintype α]

/-- **Top decile.** A weighted distribution of query energy with median at most `0.33`, 90th
percentile at most `2.7` and mean `2.9` puts at least `57%` of the energy in the top `10%` of
queries. -/
theorem topDecile_share_ge (d : FinDist α) (energy : α → ℝ)
    (hmedian : 1 / 2 ≤ d.probEvent {a | energy a ≤ 33 / 100})
    (hp90 : 9 / 10 ≤ d.probEvent {a | energy a ≤ 27 / 10})
    (hmean : d.expect energy = 29 / 10) :
    57 / 100 ≤ 1 - d.lorenz energy (9 / 10) := by
  have h₁ : d.bottomMass energy (1 / 2) ≤ 1 / 2 * (33 / 100) :=
    d.bottomMass_le_of_quantile energy (by norm_num) hmedian
  have h₂ : d.bottomMass energy (9 / 10) ≤
      d.bottomMass energy (1 / 2) + (9 / 10 - 1 / 2) * (27 / 10) :=
    d.bottomMass_le_add energy (by norm_num) (by norm_num) hp90
  have h₃ : d.lorenz energy (9 / 10) ≤ 43 / 100 := by
    rw [lorenz, hmean, div_le_iff₀ (by norm_num)]
    linarith
  linarith

/-- **Top half.** Under the same median and mean, the top half of queries use at least `94%` of
the energy. -/
theorem topHalf_share_ge (d : FinDist α) (energy : α → ℝ)
    (hmedian : 1 / 2 ≤ d.probEvent {a | energy a ≤ 33 / 100})
    (hmean : d.expect energy = 29 / 10) :
    47 / 50 ≤ 1 - d.lorenz energy (1 / 2) := by
  have h₁ : d.bottomMass energy (1 / 2) ≤ 1 / 2 * (33 / 100) :=
    d.bottomMass_le_of_quantile energy (by norm_num) hmedian
  have h₂ : d.lorenz energy (1 / 2) ≤ 3 / 50 := by
    rw [lorenz, hmean, div_le_iff₀ (by norm_num)]
    linarith
  linarith

/-! ### Sharpness -/

/-- Three classes of queries, with masses `1/2`, `2/5` and `1/10`. -/
noncomputable def extremal : FinDist (Fin 3) :=
  ⟨![1 / 2, 2 / 5, 1 / 10], by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_three]⟩

/-- The masses of `extremal`, read off its defining vector. -/
theorem extremal_apply (i : Fin 3) : extremal i = ![1 / 2, 2 / 5, 1 / 10] i := rfl

/-- Energy per query in each class: `0.33`, `2.7` and `16.55` Wh. -/
noncomputable def extremalEnergy : Fin 3 → ℝ := ![33 / 100, 27 / 10, 331 / 20]

/-- Half of the mass of `extremal` uses at most `0.33` Wh. -/
theorem extremal_median : extremal.probEvent {a | extremalEnergy a ≤ 33 / 100} = 1 / 2 := by
  norm_num [probEvent_eq_sum_ite, Fin.sum_univ_three, extremal_apply, extremalEnergy]

/-- Nine tenths of the mass of `extremal` use at most `2.7` Wh. -/
theorem extremal_p90 : extremal.probEvent {a | extremalEnergy a ≤ 27 / 10} = 9 / 10 := by
  norm_num [probEvent_eq_sum_ite, Fin.sum_univ_three, extremal_apply, extremalEnergy]

/-- The mean energy under `extremal` is `2.9` Wh. -/
theorem extremal_mean : extremal.expect extremalEnergy = 29 / 10 := by
  norm_num [expect_eq_sum, Fin.sum_univ_three, extremal_apply, extremalEnergy]

/-- **Sharpness.** The top decile of `extremal` uses exactly `331/580 ≈ 57.07%` of the energy, so
no better bound than `topDecile_share_ge` follows from the median, the 90th percentile and the
mean. -/
theorem extremal_topDecile_share : 1 - extremal.lorenz extremalEnergy (9 / 10) = 331 / 580 := by
  have h := extremal.bottomMass_probEvent_eq extremalEnergy (s := {a | extremalEnergy a ≤ 27 / 10})
    (t := 27 / 10) (fun _ h ↦ h) (fun _ h ↦ (not_le.1 h).le)
  rw [extremal_p90] at h
  rw [lorenz, h, extremal_mean]
  norm_num [Fin.sum_univ_three, extremal_apply, extremalEnergy]

end MathEconLib.Probability.LorenzExamples
