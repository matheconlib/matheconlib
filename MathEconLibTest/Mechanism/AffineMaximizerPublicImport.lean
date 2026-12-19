/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

import MathEconLib.Mechanism

/-!
# Public affine-maximizer interface

The mechanism umbrella exposes weighted welfare and its unit-weight total-value identity, affine
maximizers, the efficiency bridge, weighted Groves transfers with their payment and scaled-utility
formulas, their incentive theorem for positive weights and their reduction to Groves transfers with
unit weights. The checks before `[DecidableEq I]` is introduced also guard against these
declarations acquiring that instance.
-/

open MathEconLib MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

variable {I A : Type*} [Fintype I]
variable (f : (I → A → ℝ) → A) (k : I → ℝ) (C : A → ℝ) (h : I → (I → A → ℝ) → ℝ)

example (v : I → A → ℝ) (a : A) : affineWelfare k C v a = ∑ i, k i * v i a + C a := rfl

example (v : I → A → ℝ) :
    affineWelfare 1 0 v =
      (QuasilinearEnvironment.ofPrivate fun _ (t : A → ℝ) a ↦ t a).totalValue v :=
  affineWelfare_one_zero v

example : IsAffineMaximizer f ↔ ∃ (k : I → ℝ) (C : A → ℝ), 0 ≤ k ∧ k ≠ 0 ∧
    ∀ v, IsMaxOn (affineWelfare k C v) Set.univ (f v) := Iff.rfl

example [Nonempty I] (M : DirectMechanism I (fun _ ↦ A → ℝ) A)
    (hM : IsEfficient (.ofPrivate fun _ t a ↦ t a) M) : IsAffineMaximizer M.outcome :=
  hM.isAffineMaximizer

variable [DecidableEq I]

example : (affineGroves f k C h).outcome = f := outcome_affineGroves f k C h

example (i : I) (v : I → A → ℝ) :
    (affineGroves f k C h).transfer i v =
      (∑ j ∈ Finset.univ.erase i, k j * v j (f v) + C (f v)) / k i - h i v :=
  transfer_affineGroves f k C h i v

example (i : I) (v : I → A → ℝ) :
    (affineGroves f k C h).payment i v =
      h i v - (∑ j ∈ Finset.univ.erase i, k j * v j (f v) + C (f v)) / k i :=
  payment_affineGroves f k C h i v

example (i : I) (hk : k i ≠ 0) (θ r : I → A → ℝ) :
    k i * (QuasilinearEnvironment.ofPrivate fun _ (t : A → ℝ) a ↦ t a).utility
        (affineGroves f k C h) i θ r =
      affineWelfare k C (Function.update r i (θ i)) (f r) - k i * h i r :=
  mul_utility_affineGroves hk θ r

example (hk : ∀ i, 0 < k i) (hmax : ∀ v, IsMaxOn (affineWelfare k C v) Set.univ (f v))
    (hoff : ∀ i (r : I → A → ℝ) (t : A → ℝ), h i (Function.update r i t) = h i r) :
    IsDSIC (.ofPrivate fun _ t a ↦ t a) (affineGroves f k C h) :=
  isDSIC_affineGroves hk hmax hoff

example : affineGroves f 1 0 h = groves (.ofPrivate fun _ t a ↦ t a) f h :=
  affineGroves_one_zero
