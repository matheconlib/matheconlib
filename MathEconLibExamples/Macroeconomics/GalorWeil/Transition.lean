/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Escape
public import MathEconLibExamples.Macroeconomics.GalorWeil.Modern
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-!
# Transition from the low regime

End-to-end transition and conditional long-run accounting.
The threshold, viability, human-capital floor, and schooling-cost bound are
explicit sufficient premises. Convergence of technology and education is not
inferred from these premises or from the phase diagrams.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
open Filter Topology
namespace MathEconLibExamples.Macroeconomics.GalorWeil

structure ModernGrowth (P : Model) (s : ℕ → State) : Prop where
  aggregate : Tendsto (fun t => (s t).x * (s t).L) atTop atTop
  resources : Tendsto (fun t => (s t).x) atTop atTop
  income : Tendsto (fun t => z P (s t)) atTop atTop
  population : Tendsto (fun t => (s t).L) atTop atTop
  child_time : ∀ᶠ t in atTop, time P (z P (s t)) = P.γ
  education : ∀ᶠ t in atTop, 0 < (s t).e
  above_frontier : ∀ᶠ t in atTop, frontier P < z P (s t)

/-- A sufficient end-to-end theorem for modern growth in the full endogenous
system. In particular, aggregate or population divergence is not an assumption. -/
theorem transition_to_modern {P : Model} {b : ℝ} {s : ℕ → State}
    (hlow : LowPhase P b) (hv : ∀ t, viable P (s t))
    (hs : ∀ t, s (t + 1) = step P (s t))
    {Lbar μ : ℝ} (hLbar : 0 < Lbar) (hμ : P.γ < μ)
    (hneed : ∀ a, viable P a → Lbar ≤ a.L → μ ≤ need P a)
    (hrate : ∀ a, viable P a → Lbar ≤ a.L → b < rate P a)
    (hactive : ∀ g, b < g → 0 < P.E g)
    {hMin : ℝ} (hMinPos : 0 < hMin)
    (hfloor : ∀ᶠ t in atTop, hMin ≤ P.h (s t).e (s t).g)
    {κ : ℝ} (hκγ : κ < P.γ)
    (hcost : ∀ᶠ t in atTop, cost P (school P (s t)) ≤ κ) : ModernGrowth P s := by
  have hA := effective_land_diverges hlow hv hs
  have hx := resources_tendsto_atTop hlow.regular hv hs hA hLbar hμ hneed
  have hz := income_tendsto_atTop hlow.regular hv hx hMinPos hfloor
  have ht := eventually_time_eq_gamma hlow.regular hv hz
  have hL := population_tendsto_atTop hlow.regular hv hs ht hκγ hcost
  have he := eventually_school_positive hv hL
    (fun a ha hLa => hactive _ (hrate a ha hLa))
  exact ⟨hA, hx, hz, hL, ht, eventually_state_education_positive hs he,
    hz.eventually (eventually_gt_atTop (frontier P))⟩

/-- The realized population growth factor equals the household fertility choice. -/
theorem population_growth_factor {P : Model} {s : ℕ → State}
    (hv : ∀ t, viable P (s t)) (hs : ∀ t, s (t + 1) = step P (s t)) (t : ℕ) :
    (s (t + 1)).L / (s t).L = births P (s t) := by
  rw [hs]
  change births P (s t) * (s t).L / (s t).L = _
  exact mul_div_cancel_right₀ _ (hv t).2.2.2.1.ne'

/-- Effective resources grow by the technological gross growth factor divided
by fertility, equivalently by required time divided by chosen child time. -/
theorem resource_growth_factor {P : Model} {s : ℕ → State}
    (hr : P.Regular) (hv : ∀ t, viable P (s t))
    (hs : ∀ t, s (t + 1) = step P (s t)) (t : ℕ) :
    (s (t + 1)).x / (s t).x = need P (s t) / time P (z P (s t)) := by
  rw [hs, step_resources hr (hv t)]
  exact mul_div_cancel_right₀ _ (hv t).2.2.1.ne'

/-- Potential income's exact gross growth accounting, with both the current
human-capital ratio and the effective-resource ratio retained. -/
theorem income_growth_factor {P : Model} {s : ℕ → State}
    (hr : P.Regular) (hv : ∀ t, viable P (s t)) (t : ℕ) :
    z P (s (t + 1)) / z P (s t) =
      (P.h (s (t + 1)).e (s (t + 1)).g / P.h (s t).e (s t).g) ^ P.α *
        ((s (t + 1)).x / (s t).x) ^ (1 - P.α) := by
  have hH (j : ℕ) : 0 < P.h (s j).e (s j).g :=
    hr.2.2.2.2.2.2.2.1 _ _ (hv j).1 (hv j).2.1
  rw [Real.div_rpow (hH (t + 1)).le (hH t).le,
    Real.div_rpow (hv (t + 1)).2.2.1.le (hv t).2.2.1.le]
  unfold z
  rw [div_mul_div_comm]

/-- Conditional long-run factors. Their inputs explicitly assume convergence
of innovation, chosen schooling, and a positive current human-capital limit.
The model's accounting then determines all four limits. -/
theorem long_run_growth_factors {P : Model} {s : ℕ → State}
    (hr : P.Regular) (hv : ∀ t, viable P (s t))
    (hs : ∀ t, s (t + 1) = step P (s t))
    (htime : ∀ᶠ t in atTop, time P (z P (s t)) = P.γ)
    {gInf eInf hInf : ℝ} (heInf : 0 ≤ eInf) (hhInf : 0 < hInf)
    (hg : Tendsto (fun t => rate P (s t)) atTop (𝓝 gInf))
    (he : Tendsto (fun t => school P (s t)) atTop (𝓝 eInf))
    (hh : Tendsto (fun t => P.h (s t).e (s t).g) atTop (𝓝 hInf)) :
    Tendsto (fun t => births P (s t)) atTop (𝓝 (P.γ / cost P eInf)) ∧
    Tendsto (fun t => (s (t + 1)).L / (s t).L) atTop (𝓝 (P.γ / cost P eInf)) ∧
    Tendsto (fun t => (s (t + 1)).x / (s t).x) atTop
      (𝓝 ((1 + gInf) * cost P eInf / P.γ)) ∧
    Tendsto (fun t => z P (s (t + 1)) / z P (s t)) atTop
      (𝓝 (((1 + gInf) * cost P eInf / P.γ) ^ (1 - P.α))) := by
  have hγ := hr.2.2.1
  have hk : 0 < cost P eInf := add_pos_of_pos_of_nonneg hr.2.2.2.2.2.1
    (mul_nonneg hr.2.2.2.2.2.2.1.le heInf)
  have hc : Tendsto (fun t => cost P (school P (s t))) atTop (𝓝 (cost P eInf)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul he)
  have ht : Tendsto (fun t => time P (z P (s t))) atTop (𝓝 P.γ) :=
    tendsto_const_nhds.congr' (htime.mono (fun _ ht => ht.symm))
  have hn : Tendsto (fun t => births P (s t)) atTop (𝓝 (P.γ / cost P eInf)) :=
    ht.div hc hk.ne'
  have hpop : Tendsto (fun t => (s (t + 1)).L / (s t).L) atTop (𝓝 (P.γ / cost P eInf)) :=
    hn.congr (fun t => (population_growth_factor hv hs t).symm)
  have hneed : Tendsto (fun t => need P (s t)) atTop (𝓝 ((1 + gInf) * cost P eInf)) :=
    (tendsto_const_nhds.add hg).mul hc
  have hx : Tendsto (fun t => (s (t + 1)).x / (s t).x) atTop
      (𝓝 ((1 + gInf) * cost P eInf / P.γ)) :=
    (hneed.div ht hγ.ne').congr (fun t => (resource_growth_factor hr hv hs t).symm)
  have hhratio : Tendsto (fun t => P.h (s (t + 1)).e (s (t + 1)).g /
      P.h (s t).e (s t).g) atTop (𝓝 1) := by
    have hhnext : Tendsto (fun t : ℕ => P.h (s (t + 1)).e (s (t + 1)).g)
        atTop (𝓝 hInf) := hh.comp (tendsto_add_atTop_nat 1)
    have hquot : Tendsto (fun t : ℕ => P.h (s (t + 1)).e (s (t + 1)).g /
        P.h (s t).e (s t).g) atTop (𝓝 (hInf / hInf)) := hhnext.div hh hhInf.ne'
    simpa only [div_self hhInf.ne'] using hquot
  have hz := (hhratio.rpow_const (p := P.α) (Or.inl one_ne_zero)).mul
    (hx.rpow_const (Or.inr (by have := hr.2.1; linarith : 0 ≤ 1 - P.α)))
  have hz' : Tendsto (fun t => z P (s (t + 1)) / z P (s t)) atTop
      (𝓝 (((1 + gInf) * cost P eInf / P.γ) ^ (1 - P.α))) := by
    simpa only [Real.one_rpow, one_mul] using
      hz.congr (fun t => (income_growth_factor hr hv t).symm)
  exact ⟨hn, hpop, hx, hz'⟩

end MathEconLibExamples.Macroeconomics.GalorWeil
end
