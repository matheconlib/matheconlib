/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples.Process.RecoveryReach
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Repair information with no same-period savings

One unit of dispatch must be split across two equally likely faults. The matching
share is the chance of operating tomorrow. Today a broken plant pays one and an
operating plant pays zero, regardless of the split. At half discount the entire
half-unit premium comes from the successor law. -/

-- Keep the regression and its auxiliary constructions local to this file.
set_option linter.privateModule false

namespace MathEconLibExamples.Recovery.Tests.Repair

open MathEconLibExamples.Recovery MathEconLib.Probability MathEconLib.Optimization.FiniteLP
open NNReal

noncomputable section

def fair : FinDist Bool := ⟨fun _ ↦ 1/2, by constructor <;> norm_num⟩

def E (i : Bool) : Plant Bool Bool Unit Unit Empty Bool Unit where
  G := fun _ _ ↦ 1
  d := fun _ ↦ 1
  H := fun _ _ _ ↦ 1
  b := fun _ _ ↦ 1
  shared := Empty.elim
  prior := fair
  cost := fun _ _ ↦ if i then 0 else 1
  signal := FinDist.pure
  channel := fun _ ↦ FinDist.pure ()

def flow (j s a : Bool) : ℝ := if (a == s) = j then 1 else 0

theorem allowed (i : Bool) {Y : Type} [Fintype Y] (p : Bool → FinDist Y)
    (x : Y → Bool → ℝ) (hx : ∀ y a, 0 ≤ x y a) (h : ∀ y, x y false + x y true = 1) :
    (E i).allows p x := by
  refine ⟨hx, fun _ y _ ↦ ⟨hx y, fun _ ↦ ?_, fun _ ↦ ?_⟩, fun _ _ k ↦ nomatch k⟩
  · simpa [total, dotProduct, E, add_comm] using (h y).ge
  · simpa [total, dotProduct, E, add_comm] using (h y).le

theorem level (i : Bool) (x : Bool → Bool → ℝ)
    (hx : (E i).allows (E i).signal x) (s : Bool) : x s false + x s true = 1 := by
  have h := hx.2.1 s s (by simp [E])
  apply le_antisymm
  · simpa [E, total, dotProduct, add_comm] using h.2.2 ()
  · simpa [E, total, dotProduct, add_comm] using h.2.1 ((),())

def D (i : Bool) : Routing Bool Bool Unit Unit Empty Bool Unit Bool where
  plant := E i
  flow := flow
  cost_nonneg := by intro s a; cases i <;> norm_num [E]
  flow_nonneg := by intro j s a; unfold flow; split <;> norm_num
  mass := by
    intro x hx
    norm_num [E, flow, expectedBill, fair, -FinDist.pmf_eq_coe, FinDist.pmf, total,
      dotProduct, FinDist.pure]
    linarith [level i x hx true, level i x hx false]
  feasible := ⟨fun _ _ ↦ 1/2, allowed i _ _ (by intros; norm_num) (by intros; norm_num)⟩

def v (i : Bool) : ℝ := if i then 0 else -1
def w (i : Bool) : ℝ := v i - 1/2
def β : ℝ≥0 := 1/2
theorem hb : β < 1 := by norm_num [β]

theorem blind (i : Bool) (x : (D i).Plan (D i).coarse) :
    (D i).before.returnOf β w x = w i := by
  have hp : 0 < ((D i).coarse false).pmf () := by
    simp [Routing.coarse, D, E]
  have h := x.property.2.1 false () hp
  have h1 := h.2.1 ((), ())
  have h2 := h.2.2 ()
  norm_num [total, dotProduct, D, E] at h1 h2
  cases i <;>
    norm_num [Menu.returnOf, Menu.row, Routing.before, Routing.coarse, β, D, E,
      expectedBill, total, dotProduct, FinDist.expect_eq_sum, -FinDist.pmf_eq_coe, FinDist.pmf,
      fair, flow, FinDist.finMixture, FinDist.pure, w, v] <;> linarith

def matched (i : Bool) : (D i).Plan (D i).plant.signal :=
  ⟨fun s a ↦ if a = s then 1 else 0, allowed i _ _
    (by intro y a; split <;> norm_num) (by intro y; cases y <;> norm_num)⟩

theorem informed (i : Bool) (x : (D i).Plan (D i).plant.signal) :
    (D i).after.returnOf β v x ≤ v i := by
  have a := level i x.val x.property true
  have b := level i x.val x.property false
  have c := x.property.1 true false
  have d := x.property.1 false true
  cases i <;>
    norm_num [Menu.returnOf, Menu.row, Routing.after, β, D, E,
      expectedBill, total, dotProduct, FinDist.expect_eq_sum, -FinDist.pmf_eq_coe, FinDist.pmf,
      fair, flow, FinDist.pure, v] <;> linarith

theorem exact_informed (i : Bool) :
    (D i).after.returnOf β v (matched i) = v i := by
  cases i <;>
    norm_num [Menu.returnOf, Menu.row, Routing.after, β, D, E,
      expectedBill, total, dotProduct, FinDist.expect_eq_sum, -FinDist.pmf_eq_coe, FinDist.pmf,
      fair, flow, FinDist.pure, v, matched]

theorem exact_value (i : Bool) : premium D β hb i = 1 / 2 := by
  have ho : w = worth (fun j ↦ (D j).before) β hb := by
    apply (update_contracts _ _ hb).fixedPoint_unique
    exact funext fun j ↦ blind j _
  have hn : v = worth (fun j ↦ (D j).after) β hb := by
    apply (update_contracts _ _ hb).fixedPoint_unique
    funext j
    apply le_antisymm (informed j _)
    exact (exact_informed j).ge.trans
      (return_le_update (fun k ↦ (D k).after) β v j (matched j))
  rw [premium, ← ho, ← hn, w]
  ring

end
end MathEconLibExamples.Recovery.Tests.Repair
