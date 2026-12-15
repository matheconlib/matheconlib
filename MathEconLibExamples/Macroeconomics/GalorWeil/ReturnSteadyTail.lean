/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnSteady
public import MathEconLibExamples.Macroeconomics.GalorWeil.Transition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# An invariant modern tail

A forward invariant modern region for the historical-start economy.
Entry is separate from this theorem. Human capital need only be at least one
half on entry; optimal positive schooling makes it exactly one half thereafter.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
open Filter Topology
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Historical

def Safe (s : State) : Prop :=
  3 / 4 ≤ s.e ∧ 1 < s.g ∧ 1 / 2 ≤ Return.H s.e s.g ∧ 32 < s.x ∧ 10 ≤ s.L

theorem safe_income {s : State} (h : Safe s) : frontier P < z P s := by
  have he : 0 ≤ s.e := by linarith [h.1]
  have hg : 0 ≤ s.g := by linarith [h.2.1]
  have hx : 0 < s.x := by linarith [h.2.2.2.1]
  obtain ⟨hp, hs⟩ := income_sq he hg hx
  change 0 < z P s at hp
  change (z P s) ^ 2 = Return.H s.e s.g * s.x at hs
  have hm := mul_le_mul_of_nonneg_right h.2.2.1 hx.le
  have hz : 4 < z P s := by nlinarith [h.2.2.2.1]
  rw [show frontier P = 4 by norm_num [frontier, P]]
  exact hz

theorem safe_viable {s : State} (h : Safe s) : viable P s := by
  have hz := safe_income h
  rw [show frontier P = 4 by norm_num [frontier, P]] at hz
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.2.1],
    by linarith [h.2.2.2.2], by change (1 : ℝ) < z P s; linarith⟩

theorem safe_innovation {s : State} (h : Safe s) : 238 / 11 ≤ rate P s := by
  have he := h.1
  have hL := h.2.2.2.2
  have hb : 40 / 11 ≤ 6 * s.L / (13 / 2 + s.L) :=
    (le_div_iff₀ (by linarith : 0 < 13 / 2 + s.L)).mpr (by linarith)
  have hh : 18 ≤ 42 * s.e / (1 + s.e) :=
    (le_div_iff₀ (by linarith : 0 < 1 + s.e)).mpr (by linarith)
  change 238 / 11 ≤ G s.e s.L
  unfold G
  linarith

theorem safe_school {s : State} (h : Safe s) :
    3 / 4 ≤ school P s ∧ school P s < 1 := by
  have hg := safe_innovation h
  have hpos : 1 < rate P s := by linarith
  have he : 0 < (rate P s - 1) / (rate P s + 3) :=
    div_pos (by linarith) (by linarith)
  change 3 / 4 ≤ Return.E (rate P s) ∧ Return.E (rate P s) < 1
  refine ⟨?_, (Return.education_bounded (by linarith)).2⟩
  rw [Return.E, max_eq_right he.le]
  apply (le_div_iff₀ (by linarith : 0 < rate P s + 3)).mpr
  linarith

/-- Uniform growth factors are deliberately conservative rational bounds. -/
theorem safe_growth {s : State} (h : Safe s) :
    (4 / 3:ℝ) * s.x ≤ (step P s).x ∧ 8 * s.L ≤ (step P s).L := by
  have hv := safe_viable h
  have hg := safe_innovation h
  have he := safe_school h
  have hn : 1 ≤ need P s := by
    have hm := mul_nonneg (by linarith : 0 ≤ 1 + rate P s)
      (show 0 ≤ school P s by linarith)
    change 1 ≤ (1 + rate P s) * (453 / 10000 + 453 / 10000 * school P s)
    nlinarith
  have hquot : (4 / 3:ℝ) ≤ need P s / P.γ := by
    apply (le_div_iff₀ (by norm_num [P] : 0 < P.γ)).mpr
    norm_num [P]
    exact hn
  have hx := (mul_le_mul_of_nonneg_right hquot hv.2.2.1.le).trans
    (resource_step_lower regular hv)
  have ht : time P (z P s) = P.γ := min_eq_left
    ((frontier_iff regular (regular.2.2.2.2.1.trans hv.2.2.2.2)).mp (safe_income h).le)
  have hk := (positive regular hv).2.1
  have hb : 8 ≤ births P s := by
    rw [births, ht]
    apply (le_div_iff₀ hk).mpr
    change 8 * (453 / 10000 + 453 / 10000 * school P s) ≤ (3 / 4:ℝ)
    linarith
  exact ⟨hx, mul_le_mul_of_nonneg_right hb hv.2.2.2.1.le⟩

theorem safe_step {s : State} (h : Safe s) : Safe (step P s) := by
  have hg := safe_innovation h
  have hx := (safe_growth h).1
  have hL := (safe_growth h).2
  refine ⟨(safe_school h).1, by change 1 < rate P s; linarith, ?_, ?_, ?_⟩
  · change 1 / 2 ≤ Return.H (Return.E (rate P s)) (rate P s)
    exact (Return.human_capital_choice_high (by linarith)).ge
  · linarith [h.2.2.2.1]
  · linarith [h.2.2.2.2]

theorem eventual_Safe_of_entry {s : ℕ → State}
    (hs : ∀ t, s (t + 1) = step P (s t)) {N : ℕ} (hN : Safe (s N)) :
    ∀ᶠ t in atTop, Safe (s t) := by
  apply eventually_atTop.mpr
  refine ⟨N, ?_⟩
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hN
  | succ t ht ih => rw [hs]; exact safe_step ih

/-- Any viable recursive path that eventually enters the invariant region has
all seven modern-growth conclusions. No population-only trigger is assumed. -/
theorem safe_modern {s : ℕ → State}
    (hv : ∀ t, viable P (s t)) (hs : ∀ t, s (t + 1) = step P (s t))
    (hSafe : ∀ᶠ t in atTop, Safe (s t)) : ModernGrowth P s := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hSafe
  have hx : Tendsto (fun t => (s t).x) atTop atTop := by
    apply tendsto_of_eventual_expand_or_reset (fun t => (hv t).2.2.1)
      (show (1 : ℝ) < 4 / 3 by norm_num)
    intro B hB
    refine ⟨N, ?_⟩
    intro t ht
    rw [hs]
    exact (min_le_left _ _).trans (safe_growth (hN t ht)).1
  have hL : Tendsto (fun t => (s t).L) atTop atTop := by
    apply tendsto_of_eventual_expand_or_reset (fun t => (hv t).2.2.2.1)
      (show (1 : ℝ) < 8 by norm_num)
    intro B hB
    refine ⟨N, ?_⟩
    intro t ht
    rw [hs]
    exact (min_le_left _ _).trans (safe_growth (hN t ht)).2
  have hfloor : ∀ᶠ t in atTop, (1 / 2:ℝ) ≤ P.h (s t).e (s t).g :=
    hSafe.mono (fun _ ht => ht.2.2.1)
  have hz := income_tendsto_atTop regular hv hx (by norm_num : (0 : ℝ) < 1 / 2) hfloor
  refine ⟨hx.atTop_mul_atTop₀ hL, hx, hz, hL, eventually_time_eq_gamma regular hv hz, ?_, ?_⟩
  · exact hSafe.mono (fun _ ht => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) ht.1)
  · exact hSafe.mono (fun _ ht => safe_income ht)

end MathEconLibExamples.Macroeconomics.GalorWeil.Historical
end
