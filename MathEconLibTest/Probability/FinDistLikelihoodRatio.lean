/-
Copyright (c) 2026 Yoon-Jong Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoon-Jong Lee
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-!
# Finite TP₂ composition and FinDist likelihood-ratio API pins

Compile-time signature pins and regression checks reached exclusively through the public umbrella
`import MathEconLib`. Covers the `ForMathlib` 2×2 Cauchy–Binet identity, rowwise
`LikelihoodRatioLEOn` composition, `FinDist.finMixture` likelihood-ratio preservation, direct
measurable-free expectation comparison, signed/unnormalized inputs, and a counterexample showing
that a non-LR-ordered kernel reverses the likelihood-ratio order.
-/

-- This module only contains `example`s and private fixtures, which are never public.
set_option linter.privateModule false

open BigOperators MathEconLib.Probability

universe uX uJ uY uR uI uB uA

namespace MathEconLibTest.Probability.FinDistLikelihoodRatio

/-! ## Public signature pins -/

example : ∀ {J : Type uJ} {R : Type uR} [LinearOrder J] [CommRing R] (s : Finset J)
    (a₁ a₂ b₁ b₂ : J → R),
    (∑ j ∈ s, a₁ j * b₁ j) * (∑ j ∈ s, a₂ j * b₂ j) -
      (∑ j ∈ s, a₁ j * b₂ j) * (∑ j ∈ s, a₂ j * b₁ j) =
      ∑ i ∈ s, ∑ j ∈ s with i < j,
        (a₁ i * a₂ j - a₁ j * a₂ i) * (b₁ i * b₂ j - b₂ i * b₁ j) :=
  @sum_mul_twoMinor_eq.{uJ, uR}

example : ∀ {X : Type uX} {J : Type uJ} {Y : Type uY} {R : Type uR}
    [Fintype J] [LinearOrder J] [CommRing R] (A : X → J → R) (B : J → Y → R)
    (x₁ x₂ : X) (y₁ y₂ : Y),
    (∑ j, A x₁ j * B j y₁) * (∑ j, A x₂ j * B j y₂) -
      (∑ j, A x₁ j * B j y₂) * (∑ j, A x₂ j * B j y₁) =
      ∑ i : J, ∑ j ∈ Finset.univ with i < j,
        (A x₁ i * A x₂ j - A x₁ j * A x₂ i) *
          (B i y₁ * B j y₂ - B i y₂ * B j y₁) :=
  @cauchyBinet_twoMinor.{uX, uJ, uY, uR}

example : ∀ {J : Type uJ} {Y : Type uY} [Fintype J] [LinearOrder J] [Preorder Y]
    {p q : J → ℝ} {B : J → Y → ℝ},
    LikelihoodRatioLEOn p q →
      (∀ i j : J, i ≤ j → LikelihoodRatioLEOn (B i) (B j)) →
      LikelihoodRatioLEOn (fun y ↦ ∑ j, p j * B j y) (fun y ↦ ∑ j, q j * B j y) :=
  @LikelihoodRatioLEOn.sum_mul.{uJ, uY}

example : ∀ {X : Type uX} {J : Type uJ} {Y : Type uY}
    [Preorder X] [Fintype J] [LinearOrder J] [Preorder Y]
    {A : X → J → ℝ} {B : J → Y → ℝ},
    (∀ x₁ x₂ : X, x₁ ≤ x₂ → LikelihoodRatioLEOn (A x₁) (A x₂)) →
      (∀ j₁ j₂ : J, j₁ ≤ j₂ → LikelihoodRatioLEOn (B j₁) (B j₂)) →
      ∀ x₁ x₂ : X, x₁ ≤ x₂ →
        LikelihoodRatioLEOn (fun y ↦ ∑ j, A x₁ j * B j y) (fun y ↦ ∑ j, A x₂ j * B j y) :=
  @LikelihoodRatioLEOn.comp_sum.{uX, uJ, uY}

example : ∀ {ι : Type uI} {α : Type uA} [Fintype ι] [LinearOrder ι] [Fintype α] [Preorder α]
    {p q : FinDist ι},
    LikelihoodRatioLEOn p.pmf q.pmf → (P : ι → FinDist α) →
      (∀ i j : ι, i ≤ j → LikelihoodRatioLEOn (P i).pmf (P j).pmf) →
      LikelihoodRatioLEOn (FinDist.finMixture p P).pmf (FinDist.finMixture q P).pmf :=
  @FinDist.likelihoodRatioLEOn_finMixture.{uI, uA}

example : ∀ {ι : Type uI} {β : Type uB} {α : Type uA} [Preorder ι]
    [Fintype β] [LinearOrder β] [Fintype α] [Preorder α]
    (P : ι → FinDist β) (Q : β → FinDist α),
    (∀ i j : ι, i ≤ j → LikelihoodRatioLEOn (P i).pmf (P j).pmf) →
      (∀ b₁ b₂ : β, b₁ ≤ b₂ → LikelihoodRatioLEOn (Q b₁).pmf (Q b₂).pmf) →
      ∀ i j : ι, i ≤ j →
        LikelihoodRatioLEOn (FinDist.finMixture (P i) Q).pmf (FinDist.finMixture (P j) Q).pmf :=
  @FinDist.likelihoodRatioLEOn_finMixture_rows.{uI, uB, uA}

example : ∀ {α : Type uA} [Fintype α] [LinearOrder α] {p q : FinDist α},
    LikelihoodRatioLEOn p.pmf q.pmf → (P : α → FinDist α) →
      (∀ i j : α, i ≤ j → LikelihoodRatioLEOn (P i).pmf (P j).pmf) → (n : ℕ) →
      LikelihoodRatioLEOn (((fun d : FinDist α ↦ FinDist.finMixture d P)^[n]) p).pmf
        (((fun d : FinDist α ↦ FinDist.finMixture d P)^[n]) q).pmf :=
  @FinDist.likelihoodRatioLEOn_iterate_finMixture.{uA}

example : ∀ {α : Type uA} [Fintype α] [LinearOrder α] {p q : FinDist α},
    LikelihoodRatioLEOn p.pmf q.pmf → ∀ {u : α → ℝ}, Monotone u → p.expect u ≤ q.expect u :=
  @FinDist.expect_le_expect_of_likelihoodRatioLEOn.{uA}

/-! ## Measurable-free expectation check on a custom finite linear order -/

private inductive AuditSignal
  | fail
  | pass
  deriving DecidableEq

private instance : Fintype AuditSignal where
  elems := {.fail, .pass}
  complete s := by cases s <;> simp

private instance : LinearOrder AuditSignal :=
  LinearOrder.lift' (fun s : AuditSignal ↦ match s with | .fail => (0 : ℕ) | .pass => 1)
    (fun a b h ↦ by cases a <;> cases b <;> simp_all)

/-- `FinDist.expect_le_expect_of_likelihoodRatioLEOn` applies to `AuditSignal` directly, even though
no `MeasurableSpace AuditSignal` instance is declared. -/
example (p q : FinDist AuditSignal) (h : LikelihoodRatioLEOn p.pmf q.pmf)
    (bonus : AuditSignal → ℝ) (hbonus : Monotone bonus) :
    p.expect bonus ≤ q.expect bonus :=
  FinDist.expect_le_expect_of_likelihoodRatioLEOn h hbonus

/-! ## Signed and unnormalized composition check -/

/-- `LikelihoodRatioLEOn.comp_sum` requires neither nonnegativity nor normalization:
signed arrays `signedA = [[2, -1], [-1, 1]]` and `signedB = [[3, -1], [-2, 1]]` each have
nonnegative 2×2 determinant (`1 ≥ 0`). -/
private def signedA : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 2
  | 0, 1 => -1
  | 1, 0 => -1
  | 1, 1 => 1

private def signedB : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 3
  | 0, 1 => -1
  | 1, 0 => -2
  | 1, 1 => 1

example : LikelihoodRatioLEOn (fun y ↦ ∑ j, signedA 0 j * signedB j y)
    (fun y ↦ ∑ j, signedA 1 j * signedB j y) := by
  refine LikelihoodRatioLEOn.comp_sum (A := signedA) (B := signedB) ?_ ?_ 0 1 (by decide)
  · intro x₁ x₂ hx j₁ j₂ hj
    fin_cases x₁ <;> fin_cases x₂ <;> norm_num at hx
    all_goals fin_cases j₁ <;> fin_cases j₂ <;> norm_num at hj
    all_goals norm_num [signedA]
  · intro j₁ j₂ hj y₁ y₂ hy
    fin_cases j₁ <;> fin_cases j₂ <;> norm_num at hj
    all_goals fin_cases y₁ <;> fin_cases y₂ <;> norm_num at hy
    all_goals norm_num [signedB]

/-! ## Counterexample: non-LR-ordered transition breaks preservation -/

private noncomputable def flipKernel (i : Fin 2) : FinDist (Fin 2) :=
  FinDist.pure (if i = 0 then 1 else 0)

/-- The rowwise LR hypothesis on the transition kernel is necessary: a deterministic flip reverses
`LikelihoodRatioLEOn` for `pure 0 ≤lr pure 1`. -/
example : LikelihoodRatioLEOn (FinDist.pure (0 : Fin 2)).pmf (FinDist.pure 1).pmf ∧
    ¬ LikelihoodRatioLEOn (FinDist.finMixture (FinDist.pure (0 : Fin 2)) flipKernel).pmf
      (FinDist.finMixture (FinDist.pure 1) flipKernel).pmf := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> norm_num at hxy
    all_goals norm_num [← FinDist.pmf_eq_coe, FinDist.pure_pmf]
  · intro h
    rw [FinDist.finMixture_pure_left, FinDist.finMixture_pure_left] at h
    have h01 := h (show (0 : Fin 2) ≤ 1 by decide)
    norm_num [flipKernel, ← FinDist.pmf_eq_coe, FinDist.pure_pmf] at h01

end MathEconLibTest.Probability.FinDistLikelihoodRatio
