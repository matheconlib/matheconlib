/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Competition.Cournot.MultiMarket
public import MathEconLib.PublicChoice.Niskanen

import MathEconLibExamples.PublicChoice.Niskanen
import Mathlib.Tactic.NormNum

/-!
# Niskanen's monopoly as a one-firm Cournot game

With one firm and one fully accessible market, a Cournot deviation changes the whole market
quantity and its price. When the firm pays Niskanen's outlay, the Nash quantities are exactly
Niskanen's monopoly outputs.
-/

public section

namespace MathEconLibExamples.PublicChoice.NiskanenCournot

open MathEconLib MathEconLib.Competition.Cournot MathEconLib.GameTheory
open MathEconLib.PublicChoice.Niskanen

/-- In a fully accessible one-market game with a single firm, Nash equilibrium amounts to
maximizing monopoly profit over nonnegative quantities. -/
theorem isNash_iff_mem_monopolyOutputs (a b c d : ℝ)
    (q : ∀ i : Unit, MultiMarket.Action (fun _ _ : Unit ↦ True) i) :
    (MultiMarket.game (fun _ _ : Unit ↦ True) (fun _ ↦ a) (fun _ ↦ b)
      (fun _ ↦ outlay c d)).IsNash q ↔
      (q ()).val () ∈ monopolyOutputs a b c d := by
  have payoff (r : ∀ i : Unit, MultiMarket.Action (fun _ _ : Unit ↦ True) i) :
      (MultiMarket.game (fun _ _ : Unit ↦ True) (fun _ ↦ a) (fun _ ↦ b)
        (fun _ ↦ outlay c d)).payoff () r =
        (a - b * (r ()).val ()) * (r ()).val () - outlay c d ((r ()).val ()) := by
    simp only [MultiMarket.game, MultiMarket.profit, MultiMarket.marketTotal, MultiMarket.firmTotal,
      Fintype.sum_unique, mul_comm]
  rw [StrategicGame.isNash_iff, monopolyOutputs, Choice.mem_maximizers_ofUtility, isMaxOn_iff]
  constructor
  · intro h
    refine ⟨(q ()).property.1 (), fun x hx ↦ ?_⟩
    let deviation : MultiMarket.Action (fun _ _ : Unit ↦ True) () :=
      ⟨fun _ ↦ x, fun _ ↦ hx, fun _ h ↦ (h trivial).elim⟩
    simpa only [payoff, Function.update_self] using h () deviation
  · rintro ⟨_, h⟩ i deviation
    cases i
    simpa only [payoff, Function.update_self] using
      h (deviation.val ()) (deviation.property.1 ())

/-- With constant marginal cost, the monopoly quantity agrees with the scalar Cournot formula. -/
example (a b c : ℝ) (hb : 0 < b) (hca : c < a)
    (q : ∀ i : Unit, MultiMarket.Action (fun _ _ : Unit ↦ True) i) :
    (MultiMarket.game (fun _ _ : Unit ↦ True) (fun _ ↦ a) (fun _ ↦ b)
      (fun _ ↦ outlay c 0)).IsNash q ↔
      (q ()).val () = symmetricQuantity 1 a b c := by
  rw [isNash_iff_mem_monopolyOutputs, mem_monopolyOutputs_iff (by simpa using hb) hca]
  simp [symmetricQuantity, one_add_one_eq_two, mul_comm]

/-- At the Figure 5 parameters, quantity 50 is Nash in the one-firm game with quadratic cost. -/
example :
    (MultiMarket.game (fun _ _ : Unit ↦ True) (fun _ ↦ 200) (fun _ ↦ 1)
      (fun _ ↦ outlay 25 (3 / 4))).IsNash
      (fun _ ↦ ⟨fun _ ↦ 50, fun _ ↦ by norm_num, fun _ h ↦ (h trivial).elim⟩) :=
  (isNash_iff_mem_monopolyOutputs 200 1 25 (3 / 4) _).2
    MathEconLibExamples.PublicChoice.Niskanen.figure5_mem_monopolyOutputs

end MathEconLibExamples.PublicChoice.NiskanenCournot
