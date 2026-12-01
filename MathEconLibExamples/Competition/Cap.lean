/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Competition.Cap

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A cap on total emissions, binding and slack

Two identical firms emit `x ≥ 0` with benefit `2x - x² / 2`; there is no damage term, and the cap
bounds total emissions, `x₀ + x₁ ≤ b`. At a permit price `λ` each firm emits `2 - λ` (for
`λ ≤ 2`). With the cap `b = 2` the price `λ = 1` clears the cap: each firm emits `1`, the cap
binds, and complementary slackness holds because the cap is met with equality. With the cap
`b = 5` the price `λ = 0` suffices: each firm emits `2`, total `4 < 5`, and complementary slackness
holds because the price is zero. In both cases the cap theorem gives welfare maximization among
the profiles that meet the cap.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Competition.Cap

open Set MathEconLib.Competition.SupportingPrice

/-- Two firms with the same concave benefit, no damage, emissions counted one for one. -/
def twoFirmCapProblem : Problem (Fin 2) (fun _ ↦ ℝ) ℝ where
  feasible _ := Ici 0
  benefit _ x := 2 * x - x ^ 2 / 2
  contribution _ x := x
  damage _ := 0

theorem aggregate_twoFirmCapProblem (a : Fin 2 → ℝ) :
    twoFirmCapProblem.aggregate a = a 0 + a 1 := by
  simp [Problem.aggregate, twoFirmCapProblem, Fin.sum_univ_two]

/-- Each firm's response to the permit price `λ ≤ 2` on total emissions is `2 - λ`. -/
theorem twoFirmCapProblem_isPriceResponse {lam c : ℝ} (hc : c = 2 - lam) (h2 : lam ≤ 2) :
    twoFirmCapProblem.IsPriceResponse (0 + lam • LinearMap.id) (fun _ ↦ c) := by
  subst hc
  refine Problem.isPriceResponse_iff.2 fun _ ↦ ⟨show (0 : ℝ) ≤ 2 - lam by linarith, fun x _ ↦ ?_⟩
  change 2 * x - x ^ 2 / 2 - (0 + lam • LinearMap.id : ℝ →ₗ[ℝ] ℝ) x ≤
    2 * (2 - lam) - (2 - lam) ^ 2 / 2 - (0 + lam • LinearMap.id : ℝ →ₗ[ℝ] ℝ) (2 - lam)
  simp only [LinearMap.add_apply, LinearMap.zero_apply, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul, zero_add]
  nlinarith [sq_nonneg (x - (2 - lam))]

theorem supportsOn_twoFirmCapProblem (z : ℝ) : SupportsOn univ twoFirmCapProblem.damage 0 z :=
  fun _ _ ↦ by simp [twoFirmCapProblem]

/-- **Binding cap.** With `b = 2` and the permit price `1`, each firm emits `1`, the cap binds, and
the profile maximizes welfare among the profiles meeting the cap. -/
theorem twoFirmCapProblem_mem_capWelfareMaximizers_binding :
    (fun _ ↦ (1 : ℝ)) ∈ twoFirmCapProblem.capWelfareMaximizers LinearMap.id 2 :=
  Problem.mem_capWelfareMaximizers_of_isPriceResponse (lam := 1) (S := univ)
    (twoFirmCapProblem_isPriceResponse (by norm_num) (by norm_num))
    (by norm_num [aggregate_twoFirmCapProblem]) (by norm_num)
    (by norm_num [aggregate_twoFirmCapProblem]) (fun _ _ ↦ trivial)
    (supportsOn_twoFirmCapProblem _)

/-- **Slack cap.** With `b = 5` and the permit price `0`, each firm emits `2`, total `4 < 5`, and
the profile maximizes welfare among the profiles meeting the cap. -/
theorem twoFirmCapProblem_mem_capWelfareMaximizers_slack :
    (fun _ ↦ (2 : ℝ)) ∈ twoFirmCapProblem.capWelfareMaximizers LinearMap.id 5 :=
  Problem.mem_capWelfareMaximizers_of_isPriceResponse (lam := 0) (S := univ)
    (twoFirmCapProblem_isPriceResponse (by norm_num) (by norm_num))
    (by norm_num [aggregate_twoFirmCapProblem]) le_rfl (by simp)
    (fun _ _ ↦ trivial) (supportsOn_twoFirmCapProblem _)

end MathEconLibExamples.Competition.Cap
