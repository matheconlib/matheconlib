/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thresholds and monotone choices

The marginal return in equation (9) decreases with education and increases with
technical change under the sign restrictions below. A separate crossing hypothesis
guarantees a finite cutoff. The result does not require a population path.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

namespace MathEconLibExamples.Macroeconomics.GalorWeil.Parent
open Set

/-- Equation (9), with explicit human capital and its education derivative. -/
def educationFOC (h he : ℝ → ℝ → ℝ) (tq te e g : ℝ) : ℝ :=
  (tq + te * e) * he e g - te * h e g

/-- Actual partial derivatives, not independent symbols, give the cancellation in G_e. -/
theorem educationFOC_deriv_e {h he : ℝ → ℝ → ℝ} {tq te e g hee : ℝ}
    (hh : HasDerivAt (fun x => h x g) (he e g) e)
    (heh : HasDerivAt (fun x => he x g) hee e) :
    HasDerivAt (fun x => educationFOC h he tq te x g)
      ((tq + te * e) * hee) e := by
  convert (((hasDerivAt_const e tq).add ((hasDerivAt_id e).const_mul te)).mul heh).sub
    (hh.const_mul te) using 1
  · ext x
    simp [educationFOC]
  · dsimp
    ring

theorem educationFOC_deriv_g {h he : ℝ → ℝ → ℝ} {tq te e g hg heg : ℝ}
    (hh : HasDerivAt (h e) hg g) (heh : HasDerivAt (he e) heg g) :
    HasDerivAt (fun x => educationFOC h he tq te e x)
      ((tq + te * e) * heg - te * hg) g := by
  exact (heh.const_mul (tq + te * e)).sub (hh.const_mul te)

theorem educationFOC_e_negative {tq te e hee : ℝ}
    (hq : 0 < tq) (ht : 0 ≤ te) (he : 0 ≤ e) (h2 : hee < 0) :
    (tq + te * e) * hee < 0 :=
  mul_neg_of_pos_of_neg (add_pos_of_pos_of_nonneg hq (mul_nonneg ht he)) h2

theorem educationFOC_g_positive {tq te e hg heg : ℝ}
    (hq : 0 < tq) (ht : 0 < te) (he : 0 ≤ e) (h1 : hg < 0) (h2 : 0 < heg) :
    0 < (tq + te * e) * heg - te * hg := by
  have hp := mul_pos (add_pos_of_pos_of_nonneg hq (mul_nonneg ht.le he)) h2
  have hn := mul_neg_of_pos_of_neg ht h1
  linarith

/-- The positive crossing is a separate premise. Derivative signs and A1 alone do not give it. -/
theorem threshold_exists {F : ℝ → ℝ} (hc : ContinuousOn F (Ici 0))
    (hm : StrictMonoOn F (Ici 0)) (h0 : F 0 < 0)
    (hcross : ∃ b, 0 ≤ b ∧ 0 < F b) :
    ∃ t, 0 < t ∧ F t = 0 ∧
      (∀ g, 0 ≤ g → (F g ≤ 0 ↔ g ≤ t)) ∧
      (∀ g, 0 ≤ g → (0 < F g ↔ t < g)) := by
  obtain ⟨b, hb, hfb⟩ := hcross
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hb
    (hc.mono (fun _ hx => hx.1)) ⟨h0.le, hfb.le⟩
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (by
    intro hz
    subst t
    linarith)
  refine ⟨t, htpos, hft, ?_, ?_⟩
  · intro g hg
    constructor
    · intro hfg
      by_contra hn
      have := hm htpos.le hg (lt_of_not_ge hn)
      linarith
    · intro hgt
      have := hm.monotoneOn hg htpos.le hgt
      linarith
  · intro g hg
    constructor
    · intro hfg
      by_contra hn
      have := hm.monotoneOn hg htpos.le (le_of_not_gt hn)
      linarith
    · intro htg
      have := hm htpos.le hg htg
      linarith

/-- A finite interior optimum requires a negative value at some finite education.
This is weaker than imposing a negative limit at infinity. -/
theorem education_root_exists_unique {F : ℝ → ℝ}
    (hc : ContinuousOn F (Ici 0)) (hm : StrictAntiOn F (Ici 0))
    (h0 : 0 < F 0) (hend : ∃ b, 0 ≤ b ∧ F b < 0) :
    ∃! e, 0 < e ∧ F e = 0 := by
  obtain ⟨b, hb, hfb⟩ := hend
  obtain ⟨e, he, hfe⟩ := intermediate_value_Icc' hb
    (hc.mono (fun _ hx => hx.1)) ⟨hfb.le, h0.le⟩
  have hep : 0 < e := lt_of_le_of_ne he.1 (by intro hz; subst e; linarith)
  refine ⟨e, ⟨hep, hfe⟩, ?_⟩
  intro y hy
  exact hm.injOn hy.1.le hep.le (hy.2.trans hfe.symm)

/-- Any two positive solutions are strictly ordered when G falls in e and rises in g. -/
theorem interior_education_strictly_increasing {G : ℝ → ℝ → ℝ}
    (he : ∀ g, 0 ≤ g → StrictAntiOn (fun e => G e g) (Ici 0))
    (hg : ∀ e, 0 ≤ e → StrictMonoOn (G e) (Ici 0))
    {e₁ e₂ g₁ g₂ : ℝ} (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hg₁ : 0 ≤ g₁) (hgg : g₁ < g₂) (h₁ : G e₁ g₁ = 0) (h₂ : G e₂ g₂ = 0) :
    e₁ < e₂ := by
  by_contra hn
  have ha := (he g₂ (hg₁.trans hgg.le)).antitoneOn he₂ he₁ (le_of_not_gt hn)
  have hb := hg e₁ he₁ hg₁ (hg₁.trans hgg.le) hgg
  linarith

/-- Pointwise derivative certificates supply both continuity and strict decrease. -/
theorem decreasing_of_negative_derivative {F D : ℝ → ℝ}
    (hd : ∀ x, 0 ≤ x → HasDerivAt F (D x) x)
    (hn : ∀ x, 0 ≤ x → D x < 0) :
    ContinuousOn F (Ici 0) ∧ StrictAntiOn F (Ici 0) := by
  have hc : ContinuousOn F (Ici 0) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  refine ⟨hc, strictAntiOn_of_deriv_neg (convex_Ici 0) hc ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := interior_subset hx
  rw [(hd x hx0).deriv]
  exact hn x hx0

/-- Pointwise derivative certificates supply both continuity and strict increase. -/
theorem increasing_of_positive_derivative {F D : ℝ → ℝ}
    (hd : ∀ x, 0 ≤ x → HasDerivAt F (D x) x)
    (hn : ∀ x, 0 ≤ x → 0 < D x) :
    ContinuousOn F (Ici 0) ∧ StrictMonoOn F (Ici 0) := by
  have hc : ContinuousOn F (Ici 0) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  refine ⟨hc, strictMonoOn_of_deriv_pos (convex_Ici 0) hc ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := interior_subset hx
  rw [(hd x hx0).deriv]
  exact hn x hx0

/-- Human-capital curvature implies continuity and strict decrease of equation (9) in e. -/
theorem educationFOC_decreasing {h he : ℝ → ℝ → ℝ} {hee : ℝ → ℝ}
    {tq te g : ℝ} (hq : 0 < tq) (ht : 0 ≤ te)
    (hh : ∀ e, 0 ≤ e → HasDerivAt (fun x => h x g) (he e g) e)
    (hhe : ∀ e, 0 ≤ e → HasDerivAt (fun x => he x g) (hee e) e)
    (hneg : ∀ e, 0 ≤ e → hee e < 0) :
    ContinuousOn (fun e => educationFOC h he tq te e g) (Ici 0) ∧
      StrictAntiOn (fun e => educationFOC h he tq te e g) (Ici 0) := by
  apply decreasing_of_negative_derivative
    (fun e he0 => educationFOC_deriv_e (hh e he0) (hhe e he0))
  intro e he0
  exact educationFOC_e_negative hq ht he0 (hneg e he0)

/-- The original complementarity signs imply continuity and strict increase of G in g. -/
theorem educationFOC_increasing {h he : ℝ → ℝ → ℝ} {hg heg : ℝ → ℝ}
    {tq te e : ℝ} (hq : 0 < tq) (ht : 0 < te) (he0 : 0 ≤ e)
    (hh : ∀ g, 0 ≤ g → HasDerivAt (h e) (hg g) g)
    (hhe : ∀ g, 0 ≤ g → HasDerivAt (he e) (heg g) g)
    (hneg : ∀ g, 0 ≤ g → hg g < 0) (hpos : ∀ g, 0 ≤ g → 0 < heg g) :
    ContinuousOn (fun g => educationFOC h he tq te e g) (Ici 0) ∧
      StrictMonoOn (fun g => educationFOC h he tq te e g) (Ici 0) := by
  apply increasing_of_positive_derivative
    (fun g hg0 => educationFOC_deriv_g (hh g hg0) (hhe g hg0))
  intro g hg0
  exact educationFOC_g_positive hq ht he0 (hneg g hg0) (hpos g hg0)

end MathEconLibExamples.Macroeconomics.GalorWeil.Parent
