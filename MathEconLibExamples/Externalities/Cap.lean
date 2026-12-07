/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Externalities.Cap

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

The last example uses support on a restricted set. One firm emits `x ≥ 0` with benefit
`4x - x² / 2`, the damage of total emissions `z` is `min z 1`, the damage charge is `p z = z`, and
the cap is `L z = 2z ≤ 2`. At the cap price `1` the firm faces the price `3` per unit and emits `1`,
so the cap binds. The charge supports the damage at `1` on `Iic 1`, which contains every aggregate
meeting the cap, but not on all of `ℝ`: at `z = 2` the support inequality reads `2 ≤ 1`.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Externalities.Cap

open Set MathEconLib.Externalities.SupportingPrice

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
  simp only [zero_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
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

/-- One firm with a concave benefit and a damage that saturates at `1`. -/
def oneFirmCapProblem : Problem (Fin 1) (fun _ ↦ ℝ) ℝ where
  feasible _ := Ici 0
  benefit _ x := 4 * x - x ^ 2 / 2
  contribution _ x := x
  damage z := min z 1

theorem aggregate_oneFirmCapProblem (a : Fin 1 → ℝ) : oneFirmCapProblem.aggregate a = a 0 := by
  simp [Problem.aggregate, oneFirmCapProblem]

/-- At the damage charge `z ↦ z` and the cap price `1` on `L z = 2z`, the firm emits `1`. -/
theorem oneFirmCapProblem_isPriceResponse :
    oneFirmCapProblem.IsPriceResponse (LinearMap.id + (1 : ℝ) • (2 : ℝ) • LinearMap.id)
      (fun _ ↦ 1) := by
  refine Problem.isPriceResponse_iff.2 fun _ ↦ ⟨show (0 : ℝ) ≤ 1 by norm_num, fun x _ ↦ ?_⟩
  change 4 * x - x ^ 2 / 2 - (LinearMap.id + (1 : ℝ) • (2 : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) x ≤
    4 * 1 - 1 ^ 2 / 2 - (LinearMap.id + (1 : ℝ) • (2 : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  nlinarith [sq_nonneg (x - 1)]

theorem supportsOn_Iic_oneFirmCapProblem :
    SupportsOn (Iic 1) oneFirmCapProblem.damage LinearMap.id 1 := fun z hz ↦ by
  change min (1 : ℝ) 1 + (z - 1) ≤ min z 1
  rw [min_self, min_eq_left (mem_Iic.1 hz)]
  linarith

/-- The charge does not support the damage on all of `ℝ`: the inequality fails at `z = 2`. -/
theorem not_supportsOn_univ_oneFirmCapProblem :
    ¬ SupportsOn univ oneFirmCapProblem.damage LinearMap.id 1 := fun h ↦ by
  have h2 := h 2 trivial
  change min (1 : ℝ) 1 + (2 - 1) ≤ min 2 1 at h2
  norm_num at h2

/-- **Support on a restricted set.** With the cap `2z ≤ 2` and the cap price `1`, the firm emits
`1`, and the profile maximizes welfare among the profiles meeting the cap; the damage is supported
on `Iic 1` only. -/
theorem oneFirmCapProblem_mem_capWelfareMaximizers :
    (fun _ ↦ (1 : ℝ)) ∈ oneFirmCapProblem.capWelfareMaximizers ((2 : ℝ) • LinearMap.id) 2 :=
  Problem.mem_capWelfareMaximizers_of_isPriceResponse (lam := 1) (S := Iic 1)
    oneFirmCapProblem_isPriceResponse (by norm_num [aggregate_oneFirmCapProblem]) zero_le_one
    (by norm_num [aggregate_oneFirmCapProblem])
    (fun a ha ↦ by
      have h2 := (Problem.mem_capFeasibleProfiles_iff.1 ha).2
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at h2
      exact mem_Iic.2 (by linarith))
    (by rw [aggregate_oneFirmCapProblem]; exact supportsOn_Iic_oneFirmCapProblem)

end MathEconLibExamples.Externalities.Cap
