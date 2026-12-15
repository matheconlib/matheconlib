/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnSteady
public import MathEconLibExamples.Macroeconomics.GalorWeil.Transition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact bounds for the historical trajectory

A real-arithmetic certificate for the historical trajectory. Each line
covers every state in an input box using rational inequalities.
Education is recovered from the inherited growth rate. The income comparison
uses its square and never rounds a square root inside the Lean proof.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Historical

structure Box where
  gl : ℝ
  gu : ℝ
  xl : ℝ
  xu : ℝ
  ll : ℝ
  lu : ℝ

def Inside (a : Box) (s : State) : Prop :=
  s.e = Return.E s.g ∧ a.gl ≤ s.g ∧ s.g ≤ a.gu ∧ a.xl ≤ s.x ∧ s.x ≤ a.xu ∧
  a.ll ≤ s.L ∧ s.L ≤ a.lu

def quality (g : ℝ) : ℝ := max (1 / 2) (2 / (3 + g))

theorem quality_eq {g : ℝ} (hg : 0 ≤ g) : Return.H (Return.E g) g = quality g := by
  have hd : 0 < 3 + g := by linarith
  by_cases h : g ≤ 1
  · have hm : 1 / 2 ≤ 2 / (3 + g) := (le_div_iff₀ hd).mpr (by linarith)
    rw [Return.education_corner hg h, quality, max_eq_right hm]
    unfold Return.H
    field_simp
    ring
  · have hm : 2 / (3 + g) ≤ 1 / 2 := (div_le_iff₀ hd).mpr (by linarith)
    rw [Return.human_capital_choice_high (by linarith), quality, max_eq_left hm]

lemma quality_anti {g r : ℝ} (hg : 0 ≤ g) (h : g ≤ r) : quality r ≤ quality g :=
  max_le_max le_rfl (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))

lemma innovation_order {g r L K : ℝ} (hg : 0 ≤ g) (h : g ≤ r)
    (hl : 0 < L) (hk : L ≤ K) :
    G (Return.E g) L ≤ G (Return.E r) K := by
  have he : Return.E g ≤ Return.E r := Parent.schooling_monotone hg (hg.trans h) h
  have h0 : 0 ≤ Return.E g := le_max_left _ _
  exact ((Innovation.historical_e_increasing L).monotoneOn h0 (h0.trans he) he).trans
    ((Innovation.historical_L_increasing _).monotoneOn hl.le (hl.le.trans hk) hk)

def CheckIncome (a : Box) (l u : ℝ) : Prop :=
  0 ≤ a.gl ∧ 0 < a.xl ∧ 0 < a.ll ∧ 1 < l ∧ 0 < u ∧
  l ^ 2 ≤ quality a.gu * a.xl ∧ quality a.gl * a.xu ≤ u ^ 2

def CheckStep (a d : Box) (l u m n : ℝ) : Prop :=
  0 ≤ d.gl ∧ 0 < m ∧
  d.gl ≤ G (Return.E a.gl) a.ll ∧ G (Return.E a.gu) a.lu ≤ d.gu ∧
  m * cost P (Return.E d.gu) ≤ time P l ∧ time P u ≤ n * cost P (Return.E d.gl) ∧
  d.xl ≤ (1 + d.gl) / n * a.xl ∧ (1 + d.gu) / m * a.xu ≤ d.xu ∧
  d.ll ≤ m * a.ll ∧ n * a.lu ≤ d.lu

variable {a d : Box} {s : State} {l u m n : ℝ}

theorem check_income (hi : Inside a s) (h : CheckIncome a l u) :
    viable P s ∧ l ≤ z P s ∧ z P s ≤ u := by
  obtain ⟨he, hg, hg',hx, hx',hL, _⟩ := hi
  obtain ⟨hg0, hx0, hL0, hl, hu, hl2, hu2⟩ := h
  have eg : 0 ≤ s.e := he.symm ▸ (show 0 ≤ Return.E s.g from le_max_left _ _)
  have g := hg0.trans hg
  have x := hx0.trans_le hx
  obtain ⟨hp, hs⟩ := income_sq eg g x
  rw [he, quality_eq g] at hs
  have hq (v : ℝ) : 0 ≤ quality v := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _)
  have hlo := hl2.trans (mul_le_mul (quality_anti g hg') hx hx0.le (hq _))
  have hhi := (mul_le_mul (quality_anti hg0 hg) hx' x.le (hq _)).trans hu2
  have hzl : l ≤ z P s := by nlinarith
  have hzu : z P s ≤ u := by nlinarith
  exact ⟨⟨eg, g, x, hL0.trans_le hL, hl.trans_le hzl⟩,hzl, hzu⟩

private lemma time_mono {r t : ℝ} (hr : 0 < r) (ht : r ≤ t) : time P r ≤ time P t :=
  min_le_min le_rfl (sub_le_sub_left (div_le_div_of_nonneg_left regular.2.2.2.2.1.le hr ht) _)

private lemma cost_mono {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) :
    cost P (Return.E r) ≤ cost P (Return.E t) :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (Parent.schooling_monotone hr
    (hr.trans ht) ht) regular.2.2.2.2.2.2.1.le)

theorem check_step (hi : Inside a s) (h : CheckIncome a l u)
    (hc : CheckStep a d l u m n) :
    Inside d (step P s) ∧ m ≤ births P s ∧ births P s ≤ n := by
  obtain ⟨hv, hl, hu⟩ := check_income hi h
  obtain ⟨he, hg, hg',hx, hx',hL, hL'⟩ := hi
  obtain ⟨hg0, hx0, hL0, hl0, _⟩ := h
  obtain ⟨hdg, hm, hgl, hgu, hnl, hnu, hxl, hxu, hll, hlu⟩ := hc
  have hglo : d.gl ≤ rate P s := by
    change d.gl ≤ G s.e s.L
    rw [he]
    exact hgl.trans (innovation_order hg0 hg hL0 hL)
  have hghi : rate P s ≤ d.gu := by
    change G s.e s.L ≤ d.gu
    rw [he]
    exact (innovation_order hv.2.1 hg' hv.2.2.2.1 hL').trans hgu
  have hk := (positive regular hv).2.1
  have hml : m ≤ births P s := (le_div_iff₀ hk).mpr
    ((mul_le_mul_of_nonneg_left (cost_mono (hdg.trans hglo) hghi) hm.le).trans
      (hnl.trans (time_mono (by linarith) hl)))
  have hn := hm.trans_le hml
  have hk0 : 0 < cost P (Return.E d.gl) := add_pos_of_pos_of_nonneg
    regular.2.2.2.2.2.1 (mul_nonneg regular.2.2.2.2.2.2.1.le (le_max_left _ _))
  have hn0 : 0 ≤ n := nonneg_of_mul_nonneg_left
    (((positive regular hv).1.le.trans (time_mono
      (regular.2.2.2.2.1.trans hv.2.2.2.2) hu)).trans hnu) hk0
  have hmu : births P s ≤ n := (div_le_iff₀ hk).mpr
    ((time_mono (regular.2.2.2.2.1.trans hv.2.2.2.2) hu).trans (hnu.trans
      (mul_le_mul_of_nonneg_left (cost_mono hdg hglo) hn0)))
  have hgl0 : 0 < 1 + d.gl := by linarith
  have hgr : 0 < 1 + rate P s := by linarith
  have hgu0 : 0 < 1 + d.gu := by linarith
  refine ⟨⟨rfl, hglo, hghi, hxl.trans ?_, le_trans ?_ hxu,
    hll.trans (mul_le_mul hml hL hL0.le hn.le),
    (mul_le_mul hmu hL' hv.2.2.2.1.le hn0).trans hlu⟩,hml, hmu⟩
  · exact mul_le_mul ((div_le_div_of_nonneg_left hgl0.le hn hmu).trans
      (div_le_div_of_nonneg_right (add_le_add le_rfl hglo) hn.le)) hx hx0.le (div_pos hgr hn).le
  · exact mul_le_mul ((div_le_div_of_nonneg_left hgr.le hm hml).trans
      (div_le_div_of_nonneg_right (add_le_add le_rfl hghi) hm.le)) hx' hv.2.2.1.le
      (div_pos hgu0 hm).le

end MathEconLibExamples.Macroeconomics.GalorWeil.Historical
end
