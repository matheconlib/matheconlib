/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnMechanism
import Mathlib.Tactic.Linarith

/-!
# A return to the conditional steady state

Section II, conditional steady states. The landing test adds the resource and innovation
equalities to the household conditions.

An exact landing on the conditional low steady state is a stronger event than
a return to the subsistence and schooling corner. We also distinguish a frozen
conditional equilibrium from repeated stationarity with endogenous population.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil
variable {P : Model} {b : ℝ} {s : State}

/-- The income required to keep resources per worker fixed on the low branch. -/
def lowStationaryIncome (P : Model) (g : ℝ) : ℝ := P.c / (1 - (1 + g) * P.q)

theorem corner_stationary_iff (hr : P.Regular) (hc : SchoolCutoff P b)
    (ha4 : b < P.γ / P.q - 1) (hs : AtMalthusianCorner P s) :
    conditionalFixed P s ↔ rate P s = s.g ∧ z P s = lowStationaryIncome P s.g := by
  obtain ⟨hv, he, _, hs0⟩ := hs
  have hg : 0 ≤ rate P s := hr.2.2.2.2.2.2.2.2.2 _ _ hv.1 hv.2.2.2.1
  have hb := (hc _ hg).mp hs0
  have hn : need P s = (1 + rate P s) * P.q := by
    rw [need, cost, hs0, mul_zero, add_zero]
  have hd : need P s < P.γ := by
    rw [hn]
    exact (lt_div_iff₀ hr.2.2.2.2.2.1).mp (by linarith)
  have hz : (step P s).e = s.e := hs0.trans he.symm
  rw [conditionalFixed, stationary_resources hr hv]
  simp only [hz, true_and, hd, hd.ne, false_and, or_false]
  change (rate P s = s.g ∧ _) ↔ _
  apply and_congr_right
  intro hf
  rw [hn, hf, lowStationaryIncome]

/-- In addition to the corner inequalities, two equalities are required:
innovation repeats and fertility puts resources exactly on the stationary locus. -/
theorem landing_iff (hr : P.Regular) (hc : SchoolCutoff P b)
    (ha4 : b < P.γ / P.q - 1) (hv : viable P s) :
    (AtMalthusianCorner P (step P s) ∧ conditionalFixed P (step P s)) ↔
      rate P s ≤ b ∧
      returnFertilityCutoff P s (frontier P) ≤ births P s ∧
      births P s < returnFertilityCutoff P s P.c ∧
      P.innov 0 (births P s * s.L) = rate P s ∧
      z P (step P s) = lowStationaryIncome P (rate P s) := by
  constructor
  · rintro ⟨hl, hf⟩
    obtain ⟨hrate, hlo, hhi, _⟩ := (corner_next_iff hr hc hv).mp hl
    obtain ⟨hrep, hz⟩ := (corner_stationary_iff hr hc ha4 hl).mp hf
    unfold rate at hrep
    rw [hl.2.1] at hrep
    exact ⟨hrate, hlo, hhi, hrep, hz⟩
  · rintro ⟨hrate, hlo, hhi, hrep, hz⟩
    have hl := (corner_next_iff hr hc hv).mpr ⟨hrate, hlo, hhi, hrep.trans_le hrate⟩
    refine ⟨hl, (corner_stationary_iff hr hc ha4 hl).mpr ⟨?_, hz⟩⟩
    unfold rate
    rw [hl.2.1]
    exact hrep

/-- With strictly positive progress and a strictly increasing scale effect
at zero education, a low conditional steady state cannot repeat next date.
Even at the fixed point, the population law still operates. -/
theorem no_repeated_low_fixed (hr : P.Regular)
    (hp : ∀ L, 0 < L → 0 < P.innov 0 L)
    (hL : ∀ L K, 0 < L → L < K → P.innov 0 L < P.innov 0 K)
    (hs : AtMalthusianCorner P s) (hf : conditionalFixed P s) :
    ¬ conditionalFixed P (step P s) := by
  have hg : 0 < rate P s := by rw [rate, hs.2.1]; exact hp _ hs.1.2.2.2.1
  have hl : s.L < (step P s).L := by
    change _ < births P s * s.L
    rw [replacement_at_conditional_fixed hr hs.1 hf]
    exact (lt_mul_iff_one_lt_left hs.1.2.2.2.1).mpr (by linarith)
  have hgt : rate P s < rate P (step P s) := by
    rw [rate, rate, hf.1, hs.2.1]
    exact hL _ _ hs.1.2.2.2.1 hl
  intro hf'
  exact hgt.ne hf'.2.1.symm

end MathEconLibExamples.Macroeconomics.GalorWeil
end
