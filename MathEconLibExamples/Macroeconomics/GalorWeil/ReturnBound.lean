/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Escape
public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnScale
import Mathlib.Tactic.Linarith

/-!
# Why repeated returns must eventually end

A sufficient condition derived from the endogenous-scale system in Section II.
Persistence requires positive innovation even for small positive populations. This
excludes the intermittent progress discussed in footnote 16.

A realized schooling onset supplies its own innovation trigger scale.
Persistent innovation then rules out infinitely many simultaneous returns to
zero adult education and a binding consumption floor.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
open Filter Topology
namespace MathEconLibExamples.Macroeconomics.GalorWeil

/-- The first inequality in A4 is stronger than the cheap-child condition used
by the escape theorem. Innovation order makes positive zero-schooling
innovation at each positive scale uniformly persistent above that scale. -/
theorem lowPhase_of_original_primitives {P : Model} {b : ℝ}
    (h : P.Regular) (hb : 0 < b) (ha4 : b < P.γ / P.q - 1)
    (hc : SchoolCutoff P b) (ho : InnovationOrder P)
    (hg : ∀ L : ℝ, 0 < L → 0 < P.innov 0 L)
    (hh : ∀ g : ℝ, 0 ≤ g → g ≤ b → P.h 0 b ≤ P.h 0 g) : LowPhase P b := by
  have hq : 0 < P.q := h.2.2.2.2.2.1
  have hcheap : P.q < P.γ := (one_lt_div hq).mp (by linarith)
  refine ⟨h, hcheap, hb, fun g hgn hgb => (hc g hgn).mpr hgb, ?_, ?_⟩
  · exact ⟨P.h 0 b, h.2.2.2.2.2.2.2.1 _ _ le_rfl hb.le, hh⟩
  · intro l hl
    exact ⟨P.innov 0 l, hg l hl, fun e L he hL => ho 0 e l L le_rfl he hl hL⟩

/-- An observed investment by an uneducated parent establishes a finite
innovation trigger at that parent's actual population scale. -/
theorem onset_scale_is_trigger {P : Model} {b : ℝ} {a : State}
    (h : P.Regular) (hc : SchoolCutoff P b) (ho : InnovationOrder P)
    (hv : viable P a) (he : a.e = 0) (hi : 0 < school P a) :
    ∀ e L : ℝ, 0 ≤ e → a.L ≤ L → b < P.innov e L := by
  have hga : 0 ≤ rate P a := h.2.2.2.2.2.2.2.2.2 _ _ hv.1 hv.2.2.2.1
  have hactive : b < rate P a := lt_of_not_ge fun hg => hi.ne' ((hc _ hga).mpr hg)
  intro e L he0 hL
  apply hactive.trans_le
  apply ho _ _ _ _ hv.1
  · simpa only [he] using he0
  · exact hv.2.2.2.1
  · exact hL

/-- After a realized onset, only finitely many generations can have both zero
adult education and a binding consumption floor. No separate exogenous
population trigger is imposed. -/
theorem eventual_exit_after_onset {P : Model} {b : ℝ} {r : ℕ → State} {i : ℕ}
    (h : LowPhase P b) (hc : SchoolCutoff P b) (ho : InnovationOrder P)
    (hv : ∀ t, viable P (r t)) (hs : ∀ t, r (t + 1) = step P (r t))
    (he : (r i).e = 0) (hi : 0 < (r (i + 1)).e) :
    ∀ᶠ t in atTop, 0 < (r t).e ∨ frontier P < z P (r t) := by
  have hschool : 0 < school P (r i) := by simpa only [hs i, step] using hi
  apply eventual_exit h hv hs
  · intro g hg
    have hg0 := h.trigger.le.trans hg.le
    exact lt_of_le_of_ne (h.regular.2.2.2.2.2.2.2.2.1 _ hg0)
      (fun hz => hg.not_ge ((hc _ hg0).mp hz.symm))
  · exact onset_scale_is_trigger h.regular hc ho (hv i) he hschool

/-- Set-valued form of the eventual-exit conclusion; it also bounds all
returns after the onset, since every subset of this set is finite. -/
theorem finite_joint_low_after_onset {P : Model} {b : ℝ} {r : ℕ → State} {i : ℕ}
    (h : LowPhase P b) (hc : SchoolCutoff P b) (ho : InnovationOrder P)
    (hv : ∀ t, viable P (r t)) (hs : ∀ t, r (t + 1) = step P (r t))
    (he : (r i).e = 0) (hi : 0 < (r (i + 1)).e) :
    {t : ℕ | (r t).e = 0 ∧ z P (r t) ≤ frontier P}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventual_exit_after_onset h hc ho hv hs he hi)
  apply (Set.finite_Iio N).subset
  intro t ht
  change t < N
  by_contra hn
  rcases hN t (le_of_not_gt hn) with hepos | hzpos
  · exact hepos.ne' ht.1
  · exact hzpos.not_ge ht.2

/-- Direct primitive-assumption version: the realized onset replaces any
separately postulated exogenous trigger scale. -/
theorem finite_joint_low_after_onset_of_original_primitives
    {P : Model} {b : ℝ} {r : ℕ → State} {i : ℕ}
    (h : P.Regular) (hb : 0 < b) (ha4 : b < P.γ / P.q - 1)
    (hc : SchoolCutoff P b) (ho : InnovationOrder P)
    (hg : ∀ L : ℝ, 0 < L → 0 < P.innov 0 L)
    (hh : ∀ g : ℝ, 0 ≤ g → g ≤ b → P.h 0 b ≤ P.h 0 g)
    (hv : ∀ t, viable P (r t)) (hs : ∀ t, r (t + 1) = step P (r t))
    (he : (r i).e = 0) (hi : 0 < (r (i + 1)).e) :
    {t : ℕ | (r t).e = 0 ∧ z P (r t) ≤ frontier P}.Finite :=
  finite_joint_low_after_onset
    (lowPhase_of_original_primitives h hb ha4 hc ho hg hh) hc ho hv hs he hi

/-- Explicit cap on resources per adult in the joint low region. -/
def lowResourceCeiling (P : Model) (b : ℝ) : ℝ :=
  (frontier P / (P.h 0 b) ^ P.α) ^ ((1 - P.α)⁻¹)

theorem lowResourceCeiling_pos {P : Model} {b : ℝ}
    (h : P.Regular) (hb : 0 ≤ b) : 0 < lowResourceCeiling P b := by
  exact Real.rpow_pos_of_pos (div_pos
    (div_pos h.2.2.2.2.1 (sub_pos.mpr h.2.2.2.1))
    (Real.rpow_pos_of_pos (h.2.2.2.2.2.2.2.1 _ _ le_rfl hb) _)) _

/-- The explicit cap uses only the lower bound on h(0,g) over [0,b]. -/
theorem resources_le_lowResourceCeiling {P : Model} {b : ℝ} {s : State}
    (h : P.Regular) (hb : 0 ≤ b)
    (hh : ∀ g : ℝ, 0 ≤ g → g ≤ b → P.h 0 b ≤ P.h 0 g)
    (hv : viable P s) (he : s.e = 0) (hg : s.g ≤ b)
    (hz : z P s ≤ frontier P) : s.x ≤ lowResourceCeiling P b := by
  have hp : 0 < 1 - P.α := sub_pos.mpr h.2.1
  have hk : 0 < P.h 0 b := h.2.2.2.2.2.2.2.1 _ _ le_rfl hb
  have hK := Real.rpow_pos_of_pos hk P.α
  have hF : 0 < frontier P := div_pos h.2.2.2.2.1 (sub_pos.mpr h.2.2.2.1)
  have hr : 0 < frontier P / (P.h 0 b) ^ P.α := div_pos hF hK
  apply (Real.rpow_le_rpow_iff hv.2.2.1.le (lowResourceCeiling_pos h hb).le hp).mp
  rw [lowResourceCeiling, Real.rpow_inv_rpow hr.le hp.ne',le_div_iff₀ hK, mul_comm]
  unfold z at hz
  rw [he] at hz
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hk.le (hh _ hv.2.1 hg) h.1.le)
    (Real.rpow_pos_of_pos hv.2.2.1 _).le).trans hz

/-- Once effective land reaches X_F(b) times the observed onset scale,
a later generation cannot simultaneously have zero education, choose zero
schooling for its children, and face the binding consumption floor.
Equality of effective land with the bound already excludes the joint state. -/
theorem no_joint_low_at_effective_land_bound {P : Model} {b : ℝ}
    {r : ℕ → State} {i t : ℕ}
    (h : P.Regular) (hb : 0 ≤ b) (hc : SchoolCutoff P b) (ho : InnovationOrder P)
    (hh : ∀ g : ℝ, 0 ≤ g → g ≤ b → P.h 0 b ≤ P.h 0 g)
    (hv : ∀ j, viable P (r j)) (hs : ∀ j, r (j + 1) = step P (r j))
    (hit : i < t) (he : (r i).e = 0) (hi : 0 < (r (i + 1)).e)
    (hA : lowResourceCeiling P b * (r i).L ≤ (r t).x * (r t).L) :
    ¬ ((r t).e = 0 ∧ school P (r t) = 0 ∧ z P (r t) ≤ frontier P) := by
  rintro ⟨ht0, htschool, htz⟩
  have hischool : 0 < school P (r i) := by simpa only [hs i, step] using hi
  have hL : (r t).L < (r i).L :=
    school_relapse_requires_scale_loss h ho hc (hv i) (hv t) he hischool htschool
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hprev : school P (r u) = 0 := by
    have ht0' : (r (u + 1)).e = 0 := by simpa only [hu] using ht0
    simpa only [hs u, step] using ht0'
  have hrate : 0 ≤ rate P (r u) := h.2.2.2.2.2.2.2.2.2 _ _ (hv u).1 (hv u).2.2.2.1
  have hgt : (r t).g ≤ b := by
    rw [hu, hs u]
    exact (hc _ hrate).mp hprev
  have hx := resources_le_lowResourceCeiling h hb hh (hv t) ht0 hgt htz
  have hsmall : (r t).x * (r t).L < lowResourceCeiling P b * (r i).L :=
    (mul_le_mul_of_nonneg_right hx (hv t).2.2.2.1.le).trans_lt
      (mul_lt_mul_of_pos_left hL (lowResourceCeiling_pos h hb))
  exact hsmall.not_ge hA

end MathEconLibExamples.Macroeconomics.GalorWeil
end
