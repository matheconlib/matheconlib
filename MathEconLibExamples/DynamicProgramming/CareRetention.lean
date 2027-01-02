/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Buying backup care to retain a job

Each employed period the household can pay for backup before learning about outages.
A missed shift can end the job. Re-employment is possible in every period out of work.
The price threshold below uses the employment gap under *no* backup, although the
actions are compared at the optimal value. For motivation see Kleven, Landais and
Leite-Mariante, The Child Penalty Atlas (NBER WP 31649). Rates are illustrative.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman.CareRetention

/-- Probability of still being employed after a shift with miss rate m. -/
def stay (s m : unitInterval) : unitInterval :=
  ⟨1 - s.val * m.val, sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right s.property.2 m.property.1).trans
      (by simpa using m.property.2)),
    sub_le_self _ (mul_nonneg s.property.1 m.property.1)⟩

/-- Next-period law with employment probability t. -/
def employment (t : unitInterval) : FinDist Bool :=
  ⟨fun x ↦ if x then t.val else 1 - t.val, by
    constructor
    · intro x
      cases x
      · exact sub_nonneg.mpr t.property.2
      · exact t.property.1
    · simp⟩

/-- True means employed in the state space and buying in the action space.
The miss rates before and after purchase are p and m. The probability of separation
conditional on missing work is s. The probability of re-employment is h. -/
def model (p m s h : unitInterval) (w L f : ℝ) : Model Bool Bool where
  menu x := if x then Finset.univ else {false}
  available x := by cases x <;> simp
  reward x a := if x then (if a then w - m.val * L - f else w - p.val * L) else 0
  row x a := employment (if x then stay s (if a then m else p) else h)

/-- The recurring price at which both actions attain the optimal employed value. -/
def price (p m s h : unitInterval) (w L : ℝ) (β : ℝ≥0) : ℝ :=
  (p.val - m.val) * (L + (β : ℝ) * s.val *
    ((w - p.val * L) / (1 - (β : ℝ) * (1 - s.val * p.val - h.val))))

private theorem slope_pos (p s h : unitInterval) {β : ℝ≥0} (hb : β < 1) :
    0 < 1 - (β : ℝ) * (1 - s.val * p.val - h.val) := by
  have hb' : (β : ℝ) < 1 := hb
  have hle : 1 - s.val * p.val - h.val ≤ 1 := by
    linarith [mul_nonneg s.property.1 p.property.1, h.property.1]
  linarith [mul_le_mul_of_nonneg_left hle β.coe_nonneg]

-- The two residuals are increasing affine functions of the optimal gap x.
-- At least one vanishes. Compare their roots to identify both maximizers.
private theorem roots {a b g k x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : g ≤ a * x) (ht : k ≤ b * x) (he : a * x = g ∨ b * x = k) :
    (b * x = k ↔ b * (g / a) ≤ k) ∧ (a * x = g ↔ k ≤ b * (g / a)) := by
  have hx := (div_le_iff₀ ha).mpr (show g ≤ x * a by rw [mul_comm]; exact hs)
  have hy := mul_le_mul_of_nonneg_left hx hb.le
  have hz : a * (g / a) = g := mul_div_cancel₀ _ ha.ne'
  have eq : a * x = g → x = g / a := fun h ↦ mul_left_cancel₀ ha.ne' (h.trans hz.symm)
  constructor
  · refine ⟨fun h ↦ hy.trans h.le, fun h ↦ ?_⟩
    rcases he with e | e
    · rw [← eq e] at h
      exact le_antisymm h ht
    · exact e
  · constructor
    · intro e
      rw [← eq e]
      exact ht
    · intro h
      rcases he with e | e
      · exact e
      · have ex : x = g / a := mul_left_cancel₀ hb.ne'
          (le_antisymm (e.le.trans h) hy)
        rw [ex, hz]

/-- Both choices are characterized at the optimal value, including the price tie.
The comparison is algebraic and also allows signed earnings and fees. -/
theorem buy_attains_iff (p m s h : unitInterval) (w L f : ℝ) (β : ℝ≥0) (hb : β < 1) :
    let M := model p m s h w L f
    let v := valueFunction M β hb
    (score M β v true true = v true ↔ f ≤ price p m s h w L β) ∧
    (score M β v true false = v true ↔ price p m s h w L β ≤ f) := by
  intro M v
  have fix : bellman M β v = v := fixed M β hb
  obtain ⟨u, hu, eu⟩ := attained M β v false
  have hu' : u = false := by simpa [M, model] using hu
  subst u
  rw [fix] at eu
  let x := v true - v false
  let a := 1 - (β : ℝ) * (1 - s.val * p.val - h.val)
  let b := 1 - (β : ℝ) * (1 - s.val * m.val - h.val)
  let g := w - p.val * L
  let k := w - m.val * L - f
  have rs : v true - score M β v true false = a * x - g := by
    simp only [a, x, g, score, M, model, employment, stay, FinDist.expect, FinDist.pmf,
      Fintype.sum_bool, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true] at eu ⊢
    linarith only [eu]
  have rt : v true - score M β v true true = b * x - k := by
    simp only [b, x, k, score, M, model, employment, stay, FinDist.expect, FinDist.pmf,
      Fintype.sum_bool, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true] at eu ⊢
    linarith only [eu]
  have upper (j : Bool) : score M β v true j ≤ v true :=
    (score_le_bellman M β v true (a := j) (by simp [M, model])).trans_eq (congrFun fix true)
  have active : a * x = g ∨ b * x = k := by
    obtain ⟨j, _, ej⟩ := attained M β v true
    rw [fix] at ej
    cases j
    · left
      linarith only [rs, ej]
    · right
      linarith only [rt, ej]
  have hr := roots (slope_pos p s h hb) (slope_pos m s h hb)
    (show g ≤ a * x by linarith only [rs, upper false])
    (show k ≤ b * x by linarith only [rt, upper true]) active
  have id : k - b * (g / a) = price p m s h w L β - f := by
    have hz : a * (g / a) = g := mul_div_cancel₀ _ (slope_pos p s h hb).ne'
    change k - b * (g / a) =
      (p.val - m.val) * (L + (β : ℝ) * s.val * (g / a)) - f
    dsimp [k, b, g, a] at hz ⊢
    linarith only [hz]
  have es : score M β v true false = v true ↔ a * x = g := by
    constructor <;> intro e <;> linarith only [e, rs]
  have et : score M β v true true = v true ↔ b * x = k := by
    constructor <;> intro e <;> linarith only [e, rt]
  rw [et, es, hr.1, hr.2]
  constructor <;> constructor <;> intro e <;> linarith only [e, id]

end MathEconLib.DynamicProgramming.StochasticBellman.CareRetention
