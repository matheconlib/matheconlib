/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! A production line needs one unit each of labor and machine time.
Labor grows with the step, but machine time is fixed at one. -/

set_option linter.privateModule false

open MathEconLib.Optimization.FiniteLP MathEconLib.Optimization.QuoteLifetime

namespace QuoteLifetimeTest

private def useBoth : Matrix Bool Unit ℝ := fun _ _ ↦ 1
private def machine (i : Bool) : ℝ := if i then 0 else 1
private def labor (i : Bool) : ℝ := if i then 1 else 0

private theorem feasible (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 1) :
    Balanced useBoth (machine + t • labor) (0 : Matrix Unit Unit ℝ) 0 (fun _ ↦ t) := by
  refine ⟨⟨fun _ ↦ ht, fun i ↦ ?_⟩, by simp⟩
  cases i <;> simp [useBoth, machine, labor, Matrix.mulVec, dotProduct, h]

private theorem endpoint :
    ExactAt useBoth (0 : Matrix Unit Unit ℝ) (fun _ ↦ 1) machine labor labor 0 0 0 1 := by
  refine ⟨zero_le_one, fun _ ↦ 1, by simpa using feasible 1 zero_le_one le_rfl, ?_⟩
  simp [PassesProbes, machine, labor, useBoth, Matrix.mulVec, dotProduct]

private theorem basePlan :
    Balanced useBoth machine (0 : Matrix Unit Unit ℝ) 0 (fun _ ↦ 0) := by
  simpa using feasible 0 le_rfl zero_le_one

private theorem prices :
    PassesProbes useBoth (0 : Matrix Unit Unit ℝ) (fun _ ↦ 1) (fun _ ↦ 0) machine labor 0 0 := by
  simp [PassesProbes, machine, labor, useBoth, Matrix.mulVec, dotProduct]

example (t : ℝ) :
    ExactAt useBoth (0 : Matrix Unit Unit ℝ) (fun _ ↦ 1) machine labor labor 0 0 0 t ↔
      0 ≤ t ∧ t ≤ 1 := by
  refine ⟨?_, fun h ↦ endpoint.down basePlan prices h.1 h.2⟩
  rintro ⟨ht, y, hy, hpy⟩
  have he := hpy.certificate.2
  have hm := hy.1.2 false
  have hyval : y () = t := by simpa [machine, labor, dotProduct] using he
  have hmax : y () ≤ 1 := by simpa [useBoth, machine, labor, Matrix.mulVec, dotProduct] using hm
  exact ⟨ht, hyval.ge.trans hmax⟩

example (s fee : ℝ) (hs : 0 ≤ s) (h : s ≤ 1) :
    (∃ z, Balanced useBoth (machine + s • labor) (0 : Matrix Unit Unit ℝ) 0 z ∧
      fee ≤ z ()) ↔ fee ≤ s := by
  simpa [dotProduct, labor, Fintype.sum_bool] using endpoint.fee_iff basePlan prices hs h fee

example (t : ℝ) (ht : 1 ≤ t) :
    Balanced useBoth (machine + t • labor) (0 : Matrix Unit Unit ℝ) 0 (fun _ ↦ 1) := by
  refine ⟨⟨fun _ ↦ zero_le_one, fun i ↦ ?_⟩, by simp⟩
  cases i <;> simp [useBoth, machine, labor, Matrix.mulVec, dotProduct, ht]

end QuoteLifetimeTest

section

variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
variable {A : Matrix R I ℝ} {S : Matrix J I ℝ}
variable {b u p : R → ℝ} {d v q : J → ℝ} {c x : I → ℝ} {t : ℝ}

example (hx : Balanced A b S d x) (hp : PassesProbes A S c x b p d q)
    (u : R → ℝ) (v : J → ℝ) :
    (∀ t, 0 ≤ t → ExactAt A S c b u p d v q t) ∨
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t, ExactAt A S c b u p d v q t ↔ 0 ≤ t ∧ t ≤ T :=
  lifetime hx hp u v

example (hp : PassesProbes A S c x b p d q)
    (ht : 0 ≤ t) (hn : ¬ ExactAt A S c b u p d v q t)
    {y : I → ℝ} (hy : Balanced A (b + t • u) S (d + t • v) y) :
    dotProduct c y - dotProduct c x < t * (dotProduct u p + dotProduct v q) :=
  strict_of_expired hp ht hn hy

end
