/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Composition
public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnBound
public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnCriterion
import Mathlib.Tactic.Linarith

/-!
# The exact test for a return to subsistence and zero schooling

This test is derived from equations (6)–(16). It treats the first crossing separately
from entry into a forward invariant region. Under the temporary simplification A3,
`schooling_irreversible_A3` rules out a subsequent return to zero schooling.

The income frontier, the education of adults and the education they buy
for their children are three different events. The last two are separated by
one cohort. Everything below uses the autonomous Galor–Weil recursion.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil

/-- A low state in which the current adults and their children both receive
zero education. This does not require a stationary level of resources. -/
def AtMalthusianCorner (P : Model) (s : State) : Prop :=
  viable P s ∧ s.e = 0 ∧ consumption P s = P.c ∧ school P s = 0

/-- Adult education and *actual* consumption both strictly above their floors.
No assumption about education purchased for the next cohort is built in. -/
def AboveBoth (P : Model) (s : State) : Prop :=
  viable P s ∧ 0 < s.e ∧ P.c < consumption P s

variable {P : Model} {s : State} {b : ℝ}

/-- The two resource cutoffs alone characterize a viable return to the
consumption floor. A return below the frontier can occur with schooling. -/
theorem child_floor_iff (hr : P.Regular) (hv : viable P s) :
    (viable P (step P s) ∧ consumption P (step P s) = P.c) ↔
    returnFertilityCutoff P s (frontier P) ≤ births P s ∧
    births P s < returnFertilityCutoff P s P.c := by
  have hc := hr.2.2.2.2.1
  have hF : 0 < frontier P := div_pos hc (sub_pos.mpr hr.2.2.2.1)
  have hg : 0 ≤ rate P s := hr.2.2.2.2.2.2.2.2.2 _ _ hv.1 hv.2.2.2.1
  have hn := (positive hr hv).2.2.1
  rw [← child_income_le_iff hr hv hF, ← child_income_gt_iff hr hv hc]
  constructor
  · exact fun ⟨v, c⟩ => ⟨(consumption_at_floor_iff hr v).mp c, v.2.2.2.2⟩
  · rintro ⟨hlo, hhi⟩
    have v : viable P (step P s) :=
      ⟨hr.2.2.2.2.2.2.2.2.1 _ hg, hg, mul_pos (div_pos (by linarith) hn) hv.2.2.1,
        mul_pos hn hv.2.2.2.1, hhi⟩
    exact ⟨v, consumption_at_floor hr v hlo⟩

/-- A sharp two-generation test at t. The last inequality asks whether
the prospective uneducated adults will educate their own children.
The test uses only the primitives, current state and current fertility. -/
theorem corner_next_iff (hr : P.Regular) (hc : SchoolCutoff P b) (hv : viable P s) :
    AtMalthusianCorner P (step P s) ↔
      rate P s ≤ b ∧
      returnFertilityCutoff P s (frontier P) ≤ births P s ∧
      births P s < returnFertilityCutoff P s P.c ∧
      P.innov 0 (births P s * s.L) ≤ b := by
  have hg : 0 ≤ rate P s := hr.2.2.2.2.2.2.2.2.2 _ _ hv.1 hv.2.2.2.1
  have hL := mul_pos (positive hr hv).2.2.1 hv.2.2.2.1
  have hg' := hr.2.2.2.2.2.2.2.2.2 0 _ le_rfl hL
  have next (he : school P s = 0) :
      school P (step P s) = 0 ↔ P.innov 0 (births P s * s.L) ≤ b := by
    change P.E (P.innov (school P s) (births P s * s.L)) = 0 ↔ _
    rw [he, hc _ hg']
  constructor
  · rintro ⟨v, he, hy, hs⟩
    have hn := (child_floor_iff hr hv).mp ⟨v, hy⟩
    exact ⟨(hc _ hg).mp he, hn.1, hn.2, (next he).mp hs⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have he := (hc _ hg).mpr h1
    obtain ⟨v, hy⟩ := (child_floor_iff hr hv).mpr ⟨h2, h3⟩
    exact ⟨v, he, hy, (next he).mpr h4⟩

/-- On the slack side, a zero-schooling choice fixes fertility at γ/q.
If B is the largest uneducated population that buys no schooling, there
is also a population ceiling. No optimization variable remains. -/
theorem corner_after_boom_iff {B : ℝ} (hr : P.Regular) (hc : SchoolCutoff P b)
    (hB : ∀ L : ℝ, 0 < L → (P.innov 0 L ≤ b ↔ L ≤ B))
    (hs : AboveBoth P s) :
    AtMalthusianCorner P (step P s) ↔
      rate P s ≤ b ∧
      returnFertilityCutoff P s (frontier P) ≤ P.γ / P.q ∧
      P.γ / P.q < returnFertilityCutoff P s P.c ∧ P.γ / P.q * s.L ≤ B := by
  have hv := hs.1
  have hg : 0 ≤ rate P s := hr.2.2.2.2.2.2.2.2.2 _ _ hv.1 hv.2.2.2.1
  have hz : frontier P < z P s :=
    lt_of_not_ge fun h => hs.2.2.ne (consumption_at_floor hr hv h).symm
  rw [corner_next_iff hr hc hv, hB _ (mul_pos (positive hr hv).2.2.1 hv.2.2.2.1)]
  apply and_congr_right
  intro hlow
  have hn : births P s = P.γ / P.q := by
    rw [births, time_eq_high hr (hr.2.2.2.2.1.trans hv.2.2.2.2) hz.le, cost,
      school, (hc _ hg).mpr hlow, mul_zero, add_zero]
  rw [hn]

/-- Use the decision supplied by the standalone optimization module
instead of assuming the researcher already knows the fertility policy. -/
theorem corner_of_optimal_quantity_iff {n v : ℝ} (hr : P.Regular) (hc : SchoolCutoff P b)
    (hv : viable P s) (hp : 0 < v)
    (hn : (P.period s).childProblem.IsChoice (z P s) v n) :
    AtMalthusianCorner P (step P s) ↔
      rate P s ≤ b ∧ returnFertilityCutoff P s (frontier P) ≤ n ∧
      n < returnFertilityCutoff P s P.c ∧ P.innov 0 (n * s.L) ≤ b := by
  rw [(Model.births_optimal_iff hr hv hp).mp hn]
  exact corner_next_iff hr hc hv

/-- In the scale-independent version (A3), after a zero-education adult has
chosen positive schooling, no viable parent can subsequently choose zero.
No population monotonicity or convergence assumption is needed. -/
theorem schooling_irreversible_A3 {a d : State} (hr : P.Regular)
    (hc : SchoolCutoff P b) (ho : InnovationOrder P)
    (hA3 : ∀ e L K : ℝ, 0 ≤ e → 0 < L → 0 < K → P.innov e L = P.innov e K)
    (va : viable P a) (vd : viable P d) (he : a.e = 0)
    (hi : 0 < school P a) : 0 < school P d := by
  have htr := onset_scale_is_trigger hr hc ho va he hi d.e a.L vd.1 le_rfl
  rw [hA3 _ _ _ vd.1 va.2.2.2.1 vd.2.2.2.1] at htr
  have hg : 0 ≤ rate P d := hr.2.2.2.2.2.2.2.2.2 _ _ vd.1 vd.2.2.2.1
  exact lt_of_le_of_ne (hr.2.2.2.2.2.2.2.2.1 _ hg) fun h => htr.not_ge ((hc _ hg).mp h.symm)

/-- Conditional low fixed points with no schooling and positive innovation
expand population. They cannot be the date of the necessary contraction. -/
theorem replacement_at_conditional_fixed (hr : P.Regular) (hv : viable P s)
    (hf : conditionalFixed P s) : births P s = 1 + rate P s := by
  have hx := hf.2.2
  change (1 + rate P s) / births P s * s.x = s.x at hx
  exact ((div_eq_one_iff_eq (positive hr hv).2.2.1.ne').mp
    ((mul_eq_right₀ hv.2.2.1.ne').mp hx)).symm

end MathEconLibExamples.Macroeconomics.GalorWeil
end
