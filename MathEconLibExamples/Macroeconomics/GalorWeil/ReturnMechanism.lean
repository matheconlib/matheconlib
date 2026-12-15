/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnEpoch
import Mathlib.Tactic.Linarith

/-!
# The demographic cost of a rapid reversal

The sharper bound in `fast_return` uses the first inequality in A4.

The size of the required contraction and the last possible date of a return.
A date of high income is separated from a permanently modern trajectory.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil

variable {P : Model} {b : ℝ} {a s : State}

/-- If adults are above both floors but the children return to the corner,
fertility today is at its uneducated maximum. The cohort contraction responsible
for the fall in innovation must therefore come earlier. -/
theorem rebound_fertility (hr : P.Regular) (hs : AboveBoth P s)
    (hd : AtMalthusianCorner P (step P s)) :
    births P s = P.γ / P.q := by
  have hz : frontier P < z P s :=
    lt_of_not_ge fun h => hs.2.2.ne (consumption_at_floor hr hs.1 h).symm
  have he : school P s = 0 := hd.2.1
  rw [births, time_eq_high hr (hr.2.2.2.2.1.trans hs.1.2.2.2.2) hz.le,
    cost, he, mul_zero, add_zero]

/-- A sharp necessary bound relative to any realized onset from uneducated
parents. The slack cohort must be smaller than q/γ times that onset cohort.
No population cutoff B needs to be computed. -/
theorem deep_contraction (hr : P.Regular) (hc : SchoolCutoff P b)
    (ho : InnovationOrder P) (va : viable P a) (he : a.e = 0)
    (hi : 0 < school P a) (hs : AboveBoth P s)
    (hd : AtMalthusianCorner P (step P s)) :
    s.L < P.q / P.γ * a.L := by
  have hL := school_relapse_requires_scale_loss hr ho hc va hd.1 he hi hd.2.2.2
  change births P s * s.L < a.L at hL
  rw [rebound_fertility hr hs hd, div_mul_eq_mul_div,
    div_lt_iff₀ hr.2.2.2.2.2.1] at hL
  rw [div_mul_eq_mul_div, lt_div_iff₀ hr.2.2.1]
  simpa only [mul_comm] using hL

/-- If the boom is the first educated cohort, the entire contraction must
occur in the onset generation. The left half of A4 makes it strictly larger
than the decline needed for fertility merely to dip below replacement. -/
theorem fast_return (hr : P.Regular) (hc : SchoolCutoff P b)
    (ho : InnovationOrder P) (hb : 0 < b) (ha4 : b < P.γ / P.q - 1)
    (va : viable P a) (he : a.e = 0) (hs : AboveBoth P (step P a))
    (hd : AtMalthusianCorner P (step P (step P a))) :
    births P a < P.q / P.γ ∧ P.q / P.γ < 1 / (1 + b) ∧ 1 < births P (step P a) := by
  have hL := deep_contraction hr hc ho va he hs.2.1 hs hd
  have hq := hr.2.2.2.2.2.1
  have hg := hr.2.2.1
  refine ⟨(mul_lt_mul_iff_left₀ va.2.2.2.1).mp hL, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hg (by linarith : 0 < 1 + b)]
    have := (lt_div_iff₀ hq).mp (show 1 + b < P.γ / P.q by linarith)
    linarith
  · rw [rebound_fertility hr hs hd]
    linarith

/-- Once a path has enough effective land, all future dates clear the same
bound. The argument uses technology accumulation, not population monotonicity. -/
theorem no_more_corners {r : ℕ → State} {i T : ℕ}
    (hr : P.Regular) (hb : 0 ≤ b) (hc : SchoolCutoff P b) (ho : InnovationOrder P)
    (hh : ∀ g : ℝ, 0 ≤ g → g ≤ b → P.h 0 b ≤ P.h 0 g)
    (hv : ∀ j, viable P (r j)) (hs : ∀ j, r (j + 1) = step P (r j))
    (hit : i < T) (he : (r i).e = 0) (hi : 0 < (r (i + 1)).e)
    (hA : lowResourceCeiling P b * (r i).L ≤ (r T).x * (r T).L) :
    ∀ t ≥ T, ¬ AtMalthusianCorner P (r t) := by
  have hm : Monotone (fun t => (r t).x * (r t).L) := by
    apply monotone_nat_of_le_succ
    intro t
    rw [hs t, accumulation hr (hv t)]
    have hg : 0 ≤ rate P (r t) :=
      hr.2.2.2.2.2.2.2.2.2 _ _ (hv t).1 (hv t).2.2.2.1
    exact (le_mul_iff_one_le_left (mul_pos (hv t).2.2.1 (hv t).2.2.2.1)).mpr
      (by linarith)
  intro t ht hd
  exact no_joint_low_at_effective_land_bound hr hb hc ho hh hv hs
    (hit.trans_le ht) he hi (hA.trans (hm ht))
    ⟨hd.2.1, hd.2.2.2, (consumption_at_floor_iff hr hd.1).mp hd.2.2.1⟩

end MathEconLibExamples.Macroeconomics.GalorWeil
end
