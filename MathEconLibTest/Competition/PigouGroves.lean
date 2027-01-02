/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! # Public import pins for the native Pigou–Groves bridge -/

open MathEconLib.Mechanism MathEconLib.Competition.PigouGroves
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

variable {I : Type*} {T : I → Type*} [Fintype I] [DecidableEq I]
variable (b : (i : I) → T i → ℝ → ℝ) (D : ℝ → ℝ) (w : I → ℝ)
  (f : Profile T → (I → ℝ)) (c : I → Profile T → (I → ℝ))

example (hw : ∑ i, w i = 1) (r : Profile T) (e : I → ℝ) :
    (environment b D w).totalValue r e = (reportedProblem b D r).welfare e :=
  totalValue_eq_welfare b D w hw r e

example (hw : ∑ i, w i = 1) (i : I) (r : Profile T) (h : ∀ j ≠ i, c i r j = f r j) :
    (clarkePivot (environment b D w) f c).payment i r =
      (1 - w i) * (D (∑ j, f r j) - D (∑ j, c i r j)) :=
  payment_eq_damage_of_fixed_opponents b D w f c hw i r h

example (R : I → Profile T → ℝ) (r : Profile T) :
    (groves (environment b D w) f (fun j s ↦
      (environment b D w).welfareExcl j s (c j s) - R j s)).revenue r =
      (clarkePivot (environment b D w) f c).revenue r - ∑ i, R i r :=
  revenue_rebate b D w f c R r

example (R : I → Profile T → ℝ) :
    (groves (environment b D w) f (fun j s ↦
      (environment b D w).welfareExcl j s (c j s) - R j s)).IsNoDeficit ↔
    ∀ r, (∑ i, R i r) ≤ (clarkePivot (environment b D w) f c).revenue r :=
  rebate_noDeficit_iff b D w f c R
