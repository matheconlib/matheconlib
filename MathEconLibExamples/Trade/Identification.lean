/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Trade.Characterization
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Identification in structural gravity

The log cost index can enter with arbitrary country effects. Four-cell log
contrasts remove exactly these effects. The result concerns exact positive flows.
Sampling uncertainty is a separate question. No choice of numeraire is needed.
-/
@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Trade.AVW
variable {I J : Type*}

/-- Rectangle of two origins and two destinations. -/
structure CellPair (I J : Type*) where
  /-- First origin. -/
  i : I
  /-- Second origin. -/
  k : I
  /-- First destination. -/
  j : J
  /-- Second destination. -/
  l : J

/-- The four-cell contrast that removes additive origin and destination effects. -/
def cross (t : CellPair I J) (x : I → J → ℝ) : ℝ :=
  x t.i t.j + x t.k t.l - x t.i t.l - x t.k t.j

/-- Convert a log kernel to positive bilateral weights. -/
def expKernel (x : I → J → ℝ) (i : I) (j : J) := Real.exp (x i j)

/-- Take the logarithm of each flow. Identification results require positive flows. -/
def logs (X : I → J → ℝ) (i : I) (j : J) := Real.log (X i j)

/-- All the identifying content of a positive table after unrestricted
country effects, with the reverse direction constructing those effects. -/
theorem fit_iff_cross {X x : I → J → ℝ} (hp : ∀ i j, 0 < X i j) (i₀ : I) (j₀ : J) :
    Gravity X (expKernel x) ↔ ∀ t, cross t (logs X) = cross t x := by
  constructor
  · rintro ⟨u,v,hu,hv,h⟩ t
    have hl (i : I) (j : J) : logs X i j = Real.log (u i) + Real.log (v j) + x i j := by
      rw [logs, h, expKernel, Real.log_mul (mul_pos (hu i) (hv j)).ne' (Real.exp_ne_zero _),
        Real.log_mul (hu i).ne' (hv j).ne', Real.log_exp]
    simp only [cross, hl]
    ring
  · intro h
    refine ⟨fun i => Real.exp (logs X i j₀ - x i j₀),
      fun j => Real.exp ((logs X i₀ j - x i₀ j) - (logs X i₀ j₀ - x i₀ j₀)),
      fun i => Real.exp_pos _, fun j => Real.exp_pos _, ?_⟩
    intro i j
    have ht := h ⟨i, i₀, j, j₀⟩
    simp only [cross] at ht
    rw [expKernel, ← Real.exp_add, ← Real.exp_add, ← Real.exp_log (hp i j)]
    congr 1
    change logs X i j = _
    linear_combination ht

/-- Both parameters of the conventional log distance and international
border specification are reduced-form products. -/
def index (d b : I → J → ℝ) (β γ : ℝ) (i : I) (j : J) := β * d i j + γ * b i j

theorem cross_index (d b : I → J → ℝ) (β γ : ℝ) (t : CellPair I J) :
    cross t (index d b β γ) = β * cross t d + γ * cross t b := by
  unfold cross index
  ring

/-- Determinant of the two contrast rows for the distance and border covariates. -/
def det (d b : I → J → ℝ) (s t : CellPair I J) : ℝ :=
  cross s d * cross t b - cross t d * cross s b

/-- Closed-form recovery from any two informative contrasts. The other
rectangles impose overidentifying restrictions. -/
theorem recover {X d b : I → J → ℝ} {β γ : ℝ}
    (hp : ∀ i j, 0 < X i j) (hf : Gravity X (expKernel (index d b β γ)))
    {s t : CellPair I J} (hr : det d b s t ≠ 0) :
    β = det (logs X) b s t / det d b s t ∧ γ = det d (logs X) s t / det d b s t := by
  have h := (fit_iff_cross hp s.i s.j).mp hf
  constructor <;> apply (eq_div_iff hr).mpr <;>
    simp only [det, h s, h t, cross_index] <;> ring

/-- A change of the unknown elasticity accompanied by inverse rescaling of
both cost coefficients preserves the entire kernel, including domestic cells. -/
theorem elasticity_equivalence (d b : I → J → ℝ) (a ρ κ a' : ℝ) (ha' : 0 < a') :
    expKernel (index d b (-a * ρ) (-a * κ)) =
    expKernel (index d b (-a' * (a / a' * ρ)) (-a' * (a / a' * κ))) := by
  have he (x : ℝ) : -a' * (a / a' * x) = -a * x := by field_simp
  rw [he, he]

/-- Rank after eliminating both country effects. This definition also
applies to nonlinear maps and arbitrary parameter spaces. -/
def ContrastIdentified {P : Type*} (x : P → I → J → ℝ) : Prop :=
  Function.Injective (fun p t => cross t (x p))

theorem identified_iff {P : Type*} (x : P → I → J → ℝ) (i₀ : I) (j₀ : J) :
    ContrastIdentified x ↔ ∀ (p q : P) (X : I → J → ℝ), (∀ i j, 0 < X i j) →
      Gravity X (expKernel (x p)) → Gravity X (expKernel (x q)) → p = q := by
  constructor
  · intro hid p q X hp h₁ h₂
    apply hid
    funext t
    exact (((fit_iff_cross hp i₀ j₀).mp h₁) t).symm.trans ((fit_iff_cross hp i₀ j₀).mp h₂ t)
  · intro h p q hEq
    have hp : ∀ i j, 0 < expKernel (x p) i j := fun _ _ => Real.exp_pos _
    have he : logs (expKernel (x p)) = x p := by funext i j; exact Real.log_exp _
    apply h p q (expKernel (x p)) hp
    · rw [fit_iff_cross hp i₀ j₀, he]
      exact fun _ => rfl
    · rw [fit_iff_cross hp i₀ j₀, he]
      exact fun t => congrFun hEq t

end MathEconLib.Examples.Trade.AVW
