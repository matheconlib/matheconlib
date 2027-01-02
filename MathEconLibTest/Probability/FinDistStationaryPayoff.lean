/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.StationaryPayoff

/-!
# Stationary earnings after a retention policy

The baseline redraws employment from μ every period. The new policy has rows Q
and charges a state-dependent fee. In the second example it moves everyone to
employment, so only the employed fee matters.
-/

open MathEconLib.Probability FinDist

namespace MathEconLibTest.StationaryPayoff

/-- Compare net earnings after a retention fee to independent baseline employment. -/
public theorem earnings (μ ν : FinDist Bool) (Q : Bool → FinDist Bool)
    (hν : finMixture ν Q = ν) (w fee : Bool → ℝ) :
    ν.expect (fun s ↦ w s - fee s) - μ.expect w =
      ν.expect (fun s ↦ (Q s).expect w - μ.expect w - fee s) := by
  rw [stationary_payoff_sub (finMixture_const μ μ) hν w _ w (g := μ.expect w)
    (fun s ↦ by abel)]
  congr 1
  funext s
  abel

example (fee : Bool → ℝ) :
    let w : Bool → ℝ := fun s ↦ if s then 100 else 0
    (FinDist.pure true).expect (fun s ↦ w s - fee s) - (FinDist.pure false).expect w =
      100 - fee true := by
  intro w
  rw [earnings _ _ _ (finMixture_const (FinDist.pure true) (FinDist.pure true))]
  simp [expect_pure, w]

example {α : Type} [Fintype α] {μ : FinDist α} {P : α → FinDist α}
    (h : finMixture μ P = μ) (v : α → ℝ × ℝ) :
    μ.expect (fun s ↦ (P s).expect v - v s) = 0 :=
  expect_drift_eq_zero h v

-- The identity transition has multiple stationary laws. No restriction is
-- imposed on the new wage at false, which the selected law never visits.
example (w : Bool → ℝ) (hw : w true ≤ 80) :
    (FinDist.pure true).expect w - (FinDist.pure false).expect (fun _ ↦ (0 : ℝ)) ≤ 80 := by
  have h := stationary_payoff_sub_le (finMixture_pure_right (FinDist.pure false))
    (finMixture_pure_right (FinDist.pure true)) (fun _ ↦ 0) w (fun _ ↦ 0) (fun _ ↦ 80)
    (g := 0) (fun s ↦ by simp [expect_pure]) (by
      intro s hs
      simp [support_pure] at hs
      subst s
      simpa using hw)
  rwa [expect_const (FinDist.pure true)] at h

end MathEconLibTest.StationaryPayoff
