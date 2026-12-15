/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedMoav
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Positivity

/-!
# Wage clearing for the Galor–Moav economy

Using the labor and production identities in equations (14)–(22), the
transformed clearing load is strictly increasing on positive wages when
0 < α < 1. A positive bracket gives existence without assuming viability at
all positive wages. Viability of both types can be imposed on the bracket's
lower endpoint separately. This closes the wage selector obligation locally.

## References

Oded Galor and Omer Moav (2002), *Natural Selection and the Origin of Economic
Growth*, *Quarterly Journal of Economics* **117**(4), 1133–1191.
[Paper](https://warwick.ac.uk/fac/soc/economics/staff/omoav/qjec_117_04_1133_0.pdf).
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedMoav

/-- A type's contribution to effective labor multiplied by w^(1/α). -/
def typeLoad (γ c r h w : ℝ) : ℝ :=
  max ((1 - γ) * h * w ^ r) (c * w ^ (r - 1))

theorem typeLoad_eq {γ c r h w : ℝ} (hh : 0 < h) (hw : 0 < w) :
    typeLoad γ c r h w = laborShare γ c (w * h) * h * w ^ r := by
  unfold typeLoad laborShare childTime
  have hmin : 1 - min γ (1 - c / (w * h)) = max (1 - γ) (c / (w * h)) := by
    rcases le_total γ (1 - c / (w * h)) with ht | ht
    · rw [min_eq_left ht, max_eq_left (by linarith)]
    · rw [min_eq_right ht, max_eq_right (by linarith)]
      ring
  rw [hmin]
  rw [max_mul_of_nonneg _ _ hh.le,
    max_mul_of_nonneg _ _ (Real.rpow_nonneg hw.le r)]
  congr 1
  rw [Real.rpow_sub_one hw.ne']
  field_simp

theorem typeLoad_strictMonoOn {γ c r h : ℝ} (hγ : γ < 1)
    (hc : 0 < c) (hr : 1 < r) (hh : 0 < h) :
    StrictMonoOn (typeLoad γ c r h) (Set.Ioi 0) := by
  intro x hx y _ hxy
  have h1 := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (le_of_lt hx) hxy (by linarith : 0 < r))
    (mul_pos (sub_pos.mpr hγ) hh)
  have h2 := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (le_of_lt hx) hxy (by linarith : 0 < r - 1)) hc
  exact max_lt_iff.mpr ⟨lt_of_lt_of_le h1 (le_max_left _ _),
    lt_of_lt_of_le h2 (le_max_right _ _)⟩

theorem typeLoad_continuous {γ c r h : ℝ} (hr : 1 < r) :
    Continuous (typeLoad γ c r h) := by
  exact ((Real.continuous_rpow_const (by linarith : 0 ≤ r)).const_mul _).max
    ((Real.continuous_rpow_const (by linarith : 0 ≤ r - 1)).const_mul _)

namespace Model

def atWage (s : State) (w : ℝ) : State := { s with w := w }
def wageLoad (P : Model) (s : State) (w : ℝ) : ℝ :=
  s.L * mean s.q (typeLoad P.γ P.c (1 / P.α) (P.humanA s.g) w)
    (typeLoad P.γ P.c (1 / P.α) (P.humanB s.g) w)

theorem wageLoad_eq (P : Model) (s : State) {w : ℝ}
    (ha : 0 < P.humanA s.g) (hb : 0 < P.humanB s.g) (hw : 0 < w) :
    P.wageLoad s w = w ^ (1 / P.α) * P.effectiveLabor (atWage s w) := by
  unfold wageLoad
  rw [typeLoad_eq ha hw, typeLoad_eq hb hw]
  unfold effectiveLabor atWage incomeA incomeB mean
  dsimp
  ring

theorem labor_pos_atWage (P : Model) (s : State) (w : ℝ)
    (hγ : P.γ < 1) (hL : 0 < s.L) (hq : 0 ≤ s.q) (hq1 : s.q ≤ 1)
    (ha : 0 < P.humanA s.g) (hb : 0 < P.humanB s.g) :
    0 < P.effectiveLabor (atWage s w) := by
  have hf : ∀ z, 0 < laborShare P.γ P.c z := by
    intro z
    have := min_le_left P.γ (1 - P.c / z)
    unfold laborShare childTime
    linarith
  exact mul_pos hL (mean_pos hq hq1 (mul_pos (hf _) ha) (mul_pos (hf _) hb))

theorem wageLoad_strictMonoOn (P : Model) (s : State)
    (hα : 0 < P.α) (hα1 : P.α < 1) (hγ : P.γ < 1) (hc : 0 < P.c)
    (hL : 0 < s.L) (hq : 0 ≤ s.q) (hq1 : s.q ≤ 1)
    (ha : 0 < P.humanA s.g) (hb : 0 < P.humanB s.g) :
    StrictMonoOn (P.wageLoad s) (Set.Ioi 0) := by
  have hr : 1 < 1 / P.α := (lt_div_iff₀ hα).mpr (by simpa using hα1)
  intro x hx y hy hxy
  have hA := typeLoad_strictMonoOn hγ hc hr ha hx hy hxy
  have hB := typeLoad_strictMonoOn hγ hc hr hb hx hy hxy
  apply mul_lt_mul_of_pos_left _ hL
  unfold mean
  have hsum : 0 < s.q *
      (typeLoad P.γ P.c (1 / P.α) (P.humanA s.g) y -
       typeLoad P.γ P.c (1 / P.α) (P.humanA s.g) x) + (1 - s.q) *
      (typeLoad P.γ P.c (1 / P.α) (P.humanB s.g) y -
       typeLoad P.γ P.c (1 / P.α) (P.humanB s.g) x) :=
    mean_pos hq hq1 (sub_pos.mpr hA) (sub_pos.mpr hB)
  nlinarith

theorem wageLoad_continuous (P : Model) (s : State)
    (hα : 0 < P.α) (hα1 : P.α < 1) : Continuous (P.wageLoad s) := by
  have hr : 1 < 1 / P.α := (lt_div_iff₀ hα).mpr (by simpa using hα1)
  exact (((typeLoad_continuous hr).const_mul _).add
    ((typeLoad_continuous hr).const_mul _)).const_mul _

theorem clears_iff_wageLoad (P : Model) (s : State) {w : ℝ}
    (hα : P.α ≠ 0) (hw : 0 < w) (hAX : 0 ≤ s.A * P.X)
    (hH : 0 < P.effectiveLabor (atWage s w))
    (ha : 0 < P.humanA s.g) (hb : 0 < P.humanB s.g) :
    P.Clears (atWage s w) ↔ P.wageLoad s w = s.A * P.X := by
  rw [P.wageLoad_eq s ha hb hw]
  change w = (s.A * P.X / P.effectiveLabor (atWage s w)) ^ P.α ↔ _
  rw [← eq_div_iff hH.ne']
  simp only [one_div]
  constructor
  · intro h
    exact (congrArg (fun x : ℝ => x ^ P.α⁻¹) h).trans
      (Real.rpow_rpow_inv (div_nonneg hAX hH.le) hα)
  · intro h
    have hp := congrArg (fun x : ℝ => x ^ P.α) h
    rw [Real.rpow_inv_rpow hw.le hα] at hp
    exact hp

theorem clearing_wage_unique (P : Model) (s : State) {v w : ℝ}
    (hα : 0 < P.α) (hα1 : P.α < 1) (hγ : P.γ < 1) (hc : 0 < P.c)
    (hL : 0 < s.L) (hq : 0 ≤ s.q) (hq1 : s.q ≤ 1)
    (ha : 0 < P.humanA s.g) (hb : 0 < P.humanB s.g) (hAX : 0 ≤ s.A * P.X)
    (hv : 0 < v) (hw : 0 < w)
    (hcv : P.Clears (atWage s v)) (hcw : P.Clears (atWage s w)) : v = w := by
  have hv' := (P.clears_iff_wageLoad s hα.ne' hv hAX
    (P.labor_pos_atWage s v hγ hL hq hq1 ha hb) ha hb).mp hcv
  have hw' := (P.clears_iff_wageLoad s hα.ne' hw hAX
    (P.labor_pos_atWage s w hγ hL hq hq1 ha hb) ha hb).mp hcw
  exact (P.wageLoad_strictMonoOn s hα hα1 hγ hc hL hq hq1 ha hb).injOn hv hw
    (hv'.trans hw'.symm)

/-- Existence from an explicit positive-wage bracket. If both incomes at lo
exceed subsistence, the obtained wage is viable for both types. -/
theorem clearing_wage_exists (P : Model) (s : State) {lo hi : ℝ}
    (hα : 0 < P.α) (hα1 : P.α < 1) (hγ : P.γ < 1)
    (hL : 0 < s.L) (hq : 0 ≤ s.q) (hq1 : s.q ≤ 1)
    (ha : 0 < P.humanA s.g) (hb : 0 < P.humanB s.g) (hAX : 0 ≤ s.A * P.X)
    (hlo : 0 < lo) (horder : lo ≤ hi)
    (hbracket : P.wageLoad s lo ≤ s.A * P.X ∧ s.A * P.X ≤ P.wageLoad s hi) :
    ∃ w ∈ Set.Icc lo hi, P.Clears (atWage s w) := by
  obtain ⟨w, hw, heq⟩ := intermediate_value_Icc horder
    (P.wageLoad_continuous s hα hα1).continuousOn hbracket
  refine ⟨w, hw, ?_⟩
  exact (P.clears_iff_wageLoad s hα.ne' (hlo.trans_le hw.1) hAX
    (P.labor_pos_atWage s w hγ hL hq hq1 ha hb) ha hb).mpr heq

/-- A bracket above both subsistence thresholds gives a viable clearing wage.
This makes no claim about viability outside the bracket. -/
theorem viable_clearing_wage_exists (P : Model) (s : State) {lo hi : ℝ}
    (hα : 0 < P.α) (hα1 : P.α < 1) (hγ : P.γ < 1)
    (hL : 0 < s.L) (hq : 0 ≤ s.q) (hq1 : s.q ≤ 1)
    (ha : 0 < P.humanA s.g) (hb : 0 < P.humanB s.g) (hAX : 0 ≤ s.A * P.X)
    (hlo : 0 < lo) (horder : lo ≤ hi)
    (hbracket : P.wageLoad s lo ≤ s.A * P.X ∧ s.A * P.X ≤ P.wageLoad s hi)
    (hza : P.c < lo * P.humanA s.g) (hzb : P.c < lo * P.humanB s.g) :
    ∃ w ∈ Set.Icc lo hi, P.Clears (atWage s w) ∧
      P.c < P.incomeA (atWage s w) ∧ P.c < P.incomeB (atWage s w) := by
  obtain ⟨w, hw, hc⟩ := P.clearing_wage_exists s hα hα1 hγ hL hq hq1
    ha hb hAX hlo horder hbracket
  exact ⟨w, hw, hc, hza.trans_le (mul_le_mul_of_nonneg_right hw.1 ha.le),
    hzb.trans_le (mul_le_mul_of_nonneg_right hw.1 hb.le)⟩

end Model
end MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedMoav
