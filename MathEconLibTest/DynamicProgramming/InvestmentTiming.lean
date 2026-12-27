/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! A positive investment NPV can coexist with strict deferral. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.StochasticBellman
open MathEconLib.DynamicProgramming.InvestmentTiming MathEconLib.Probability NNReal

noncomputable section

variable {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0) (hβ : β < 1) (g : S → ℝ)

example (s : S) :
    value M β hβ g s = valueFunction M β hβ s ↔
      ∃ w : S → ℝ, w s = valueFunction M β hβ s ∧
        ∀ i, g i ≤ w i ∧ ∀ a ∈ M.menu i, score M β w i a ≤ w i :=
  abandon_iff M β hβ g s

example (s : S) :
    (∃ a ∈ M.menu s, score M β (value M β hβ g) s a = value M β hβ g s) ↔
      g s ≤ bellman M β (value M β hβ g) s :=
  defer_iff M β hβ g s

-- At the pilot stage the controller can pursue a promising site or exit
-- to a site where the sensor is permanently uneconomic.
private inductive Site | pilot | ready | closed
  deriving DecidableEq

open Site

private instance : Fintype Site :=
  ⟨{pilot, ready, closed}, by intro s; cases s <;> simp⟩

private def project : Model Site Bool where
  menu _ := Finset.univ
  available _ := Finset.univ_nonempty
  reward _ _ := 0
  row s a := FinDist.pure (if s = pilot ∧ a then ready else closed)

private def net : Site → ℝ
  | pilot => 1
  | ready => 4
  | closed => -1

private def table : Site → ℝ
  | pilot => 2
  | ready => 4
  | closed => 0

private theorem wait_score (v : Site → ℝ) (s : Site) :
    bellman project (1/2) v s =
      max (score project (1/2) v s true) (score project (1/2) v s false) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro a _
    cases a
    · exact le_max_right _ _
    · exact le_max_left _ _
  · exact max_le (score_le_bellman _ _ _ _ (by simp [project]))
      (score_le_bellman _ _ _ _ (by simp [project]))

private theorem baseline : valueFunction project (1/2) (by norm_num) = fun _ ↦ 0 := by
  symm
  apply (contracts project (1/2) (by norm_num)).fixedPoint_unique
  funext s
  rw [wait_score]
  simp [score, project, FinDist.expect_const]

private theorem option_value : value project (1/2) (by norm_num) net = table := by
  apply value_eq_of_step
  intro s
  rw [wait_score]
  cases s <;> norm_num [score, project, FinDist.expect_pure, table, net]

example : valueFunction project (1/2) (by norm_num) pilot < net pilot ∧
    max (net pilot) (valueFunction project (1/2) (by norm_num) pilot) <
      value project (1/2) (by norm_num) net pilot := by
  rw [baseline, option_value]
  norm_num [net, table]

example : value project (1/2) (by norm_num) net ready = net ready := by
  rw [option_value]
  rfl

example : value project (1/2) (by norm_num) net closed =
    valueFunction project (1/2) (by norm_num) closed := by
  rw [option_value, baseline]
  rfl

-- At the closed site waiting ties with abandonment.
example : bellman project (1/2) (value project (1/2) (by norm_num) net) closed =
    valueFunction project (1/2) (by norm_num) closed := by
  rw [option_value, baseline, wait_score]
  norm_num [score, project, FinDist.expect_pure, table]

end
