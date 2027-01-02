/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib
import MathEconLibExamples
import Mathlib.Tactic

/-!
Public-import checks for multi-market Cournot. The scalar equilibrium is transported through
the exact game agreement, and the coupled example uses the same public potential contract.
-/

open MathEconLib.Competition.Cournot MathEconLib.GameTheory

#check MultiMarket.Action
#check MultiMarket.marketTotal_update
#check MultiMarket.potential_update_sub
#check MultiMarket.potential_action_update_sub
#check MultiMarket.isNash_of_maximizes_potential
#check MultiMarket.profit_singleMarket
#check MultiMarket.singleMarket_game_eq

section PublicContracts

variable {I M : Type*} [Fintype I] [Fintype M] [DecidableEq I]

-- Pin the algebraic contract without demand-sign or cost-regularity hypotheses.
example (a b : M → ℝ) (C : I → ℝ → ℝ) (q : I → M → ℝ) (i : I) (x : M → ℝ) :
    MultiMarket.potential a b C (Function.update q i x) - MultiMarket.potential a b C q =
      MultiMarket.profit a b C i (Function.update q i x) - MultiMarket.profit a b C i q :=
  MultiMarket.potential_update_sub (a := a) (b := b) (C := C) (q := q) (i := i) (x := x)

-- Feasibility restricts the replacement action, while the whole vector may change.
example (access : I → M → Prop) (a b : M → ℝ) (C : I → ℝ → ℝ)
    (q : ∀ j, MultiMarket.Action access j) (i : I) (x : MultiMarket.Action access i) :
    MultiMarket.potential a b C (fun j ↦ (Function.update q i x j).val) -
        MultiMarket.potential a b C (fun j ↦ (q j).val) =
      (MultiMarket.game access a b C).payoff i (Function.update q i x) -
        (MultiMarket.game access a b C).payoff i q :=
  MultiMarket.potential_action_update_sub (access := access) (a := a) (b := b) (C := C)
    (q := q) (i := i) (x := x)

-- Existence of a feasible maximizer is a premise, not a conclusion of the Nash bridge.
example (access : I → M → Prop) (a b : M → ℝ) (C : I → ℝ → ℝ)
    (q : ∀ j, MultiMarket.Action access j)
    (hmax : ∀ r : ∀ j, MultiMarket.Action access j,
      MultiMarket.potential a b C (fun j ↦ (r j).val) ≤
        MultiMarket.potential a b C (fun j ↦ (q j).val)) :
    (MultiMarket.game access a b C).IsNash q :=
  MultiMarket.isNash_of_maximizes_potential (access := access) (a := a) (b := b) (C := C)
    (q := q) (hmax := hmax)

end PublicContracts

-- Zero is feasible for every access relation, including a firm with no market access.
example {I M : Type*} (access : I → M → Prop) (i : I) (m : M) :
    (MultiMarket.zeroAction access i).val m = 0 := rfl

example {I M : Type*} (access : I → M → Prop) (i : I)
    (x : MultiMarket.Action access i) (m : M) (h : ¬ access i m) : x.val m = 0 :=
  x.property.2 m h

-- Recover the existing scalar Nash theorem at every n, including the empty-player case.
example (n : ℕ) (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) :
    (MultiMarket.game (I := Fin n) (M := Unit) (fun _ _ ↦ True)
      (fun _ ↦ a) (fun _ ↦ b) (fun _ t ↦ k * t)).IsNash
        (fun _ ↦ ⟨fun _ ↦ symmetricQuantity n a b k,
          (fun _ ↦ symmetricQuantity_nonneg n a b k hb hk), fun _ h ↦ (h trivial).elim⟩) := by
  rw [MultiMarket.singleMarket_game_eq]
  apply StrategicGame.IsNash.comapActions
  exact symmetricProfile_isNash n a b k hb hk

-- The public scalar identity still specializes to n = 0 without a nonempty-player premise.
example (a b k x : ℝ) (hb : 0 < b) :
    symmetricQuantity 0 a b k * (a - b * (0 * symmetricQuantity 0 a b k) - k) -
      x * (a - b * (x + (0 - 1) * symmetricQuantity 0 a b k) - k) =
        b * (x - symmetricQuantity 0 a b k) ^ 2 := by
  simpa only [Nat.cast_zero] using symmetricQuantity_payoff_gap 0 a b k hb x

-- A concrete payoff agrees exactly with the existing one-market, common-linear-cost model.
example (i : Fin 2) :
    MultiMarket.profit (M := Unit) (fun _ ↦ 2) (fun _ ↦ 1) (fun _ t ↦ 1 * t)
      i (fun _ _ ↦ 1 / 3) = 1 / 9 := by
  rw [MultiMarket.profit_singleMarket]
  norm_num [profit, Fin.sum_univ_two]

-- Import the coupled equilibrium and its deviation certificate through the examples umbrella.
example :
    (MultiMarket.game
      MathEconLibExamples.Competition.Cournot.MultiMarket.access
      MathEconLibExamples.Competition.Cournot.MultiMarket.intercept
      MathEconLibExamples.Competition.Cournot.MultiMarket.slope
      MathEconLibExamples.Competition.Cournot.MultiMarket.cost).IsNash
      MathEconLibExamples.Competition.Cournot.MultiMarket.equilibrium :=
  MathEconLibExamples.Competition.Cournot.MultiMarket.equilibrium_isNash

#check MathEconLibExamples.Competition.Cournot.MultiMarket.potential_gap
#check MathEconLibExamples.Competition.Cournot.MultiMarket.cost_couples_markets
#check MathEconLibExamples.Competition.Cournot.MultiMarket.deviation_values
