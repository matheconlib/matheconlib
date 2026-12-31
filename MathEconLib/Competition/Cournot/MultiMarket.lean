/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Competition.Cournot.Linear
public import MathEconLib.ForMathlib.FinsetUpdate
import Mathlib.Tactic

/-!
# Cournot competition across accessible markets

Finite firms choose nonnegative quantities in the markets they can access, with zero production
allowed and quantities zero on inaccessible markets. Market `m` has untruncated affine inverse
demand `a m - b m * Q m`. Firm `i` pays `C i` of its total output across all markets.

The exact potential identity is algebraic: it uses neither positive demand slopes nor convex,
continuous, increasing, or zero-normalized costs. Those are separate economic or existence
assumptions. A feasible global maximizer of this potential is Nash in the existing strategic-game
sense. No general existence, uniqueness, or potential-game hierarchy is introduced.

The network interpretation is motivated by Kostas Bimpikis, Shayan Ehsani, and Rahmi İlkılıç
(2019), *Cournot Competition in Networked Markets*, Management Science 65(6), 2467–2481,
[DOI: 10.1287/mnsc.2018.3061](https://doi.org/10.1287/mnsc.2018.3061).
This module proves the displayed affine-demand potential contract independently; it does not
formalize the paper's existence, uniqueness, network-path, or comparative-statics results.
-/

@[expose] public noncomputable section

namespace MathEconLib.Competition.Cournot.MultiMarket

open Finset MathEconLib.GameTheory

variable {I M : Type*} [Fintype I] [Fintype M]

/-- A firm's nonnegative supply vector, zero at markets it cannot access. -/
def Action (access : I → M → Prop) (i : I) :=
  {x : M → ℝ // (∀ m, 0 ≤ x m) ∧ ∀ m, ¬ access i m → x m = 0}

/-- Every firm can shut down, regardless of its market access. -/
def zeroAction (access : I → M → Prop) (i : I) : Action access i :=
  ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩

/-- Aggregate supply to a market. -/
def marketTotal (q : I → M → ℝ) (m : M) : ℝ := ∑ i, q i m

/-- A firm's total production across all markets. -/
def firmTotal (q : I → M → ℝ) (i : I) : ℝ := ∑ m, q i m

/-- Revenue at endogenous market prices, less cost of total firm output. -/
def profit (a b : M → ℝ) (C : I → ℝ → ℝ) (i : I) (q : I → M → ℝ) : ℝ :=
  (∑ m, q i m * (a m - b m * marketTotal q m)) - C i (firmTotal q i)

/-- The market-specific quadratic correction and total production costs form an exact potential. -/
def potential (a b : M → ℝ) (C : I → ℝ → ℝ) (q : I → M → ℝ) : ℝ :=
  (∑ m, (a m * marketTotal q m - b m / 2 * (marketTotal q m) ^ 2 -
    b m / 2 * (∑ i, (q i m) ^ 2))) - ∑ i, C i (firmTotal q i)

/-- Feasibility lives in the action types; unilateral deviations replace a firm's whole vector. -/
def game (access : I → M → Prop) (a b : M → ℝ) (C : I → ℝ → ℝ) :
    StrategicGame I (Action access) ℝ where
  payoff i q := profit a b C i (fun j ↦ (q j).val)

variable [DecidableEq I]

omit [Fintype M] in
private theorem sum_apply_update (f : I → (M → ℝ) → ℝ)
    (q : I → M → ℝ) (i : I) (x : M → ℝ) :
    (∑ j, f j (Function.update q i x j)) =
      (∑ j, f j (q j)) - f i (q i) + f i x := by
  rw [show (fun j ↦ f j (Function.update q i x j)) =
    Function.update (fun j ↦ f j (q j)) i (f i x) from
    funext (Function.apply_update f q i x)]
  rw [Finset.sum_update_univ]
  linear_combination Finset.add_sum_erase univ (fun j ↦ f j (q j)) (mem_univ i)

omit [Fintype M] in
/-- Replacing a firm's supply vector changes each market total by its own quantity change. -/
theorem marketTotal_update (q : I → M → ℝ) (i : I) (x : M → ℝ) (m : M) :
    marketTotal (Function.update q i x) m = marketTotal q m - q i m + x m :=
  sum_apply_update (fun _ y ↦ y m) q i x

/-- The potential change equals the deviator's profit change, without economic sign or shape
assumptions. The update changes prices in every market affected by the firm's supply. -/
theorem potential_update_sub (a b : M → ℝ) (C : I → ℝ → ℝ)
    (q : I → M → ℝ) (i : I) (x : M → ℝ) :
    potential a b C (Function.update q i x) - potential a b C q =
      profit a b C i (Function.update q i x) - profit a b C i q := by
  have hcost := sum_apply_update (fun j y ↦ C j (∑ m, y m)) q i x
  have hmarket (m : M) :
      (a m * marketTotal (Function.update q i x) m -
          b m / 2 * (marketTotal (Function.update q i x) m) ^ 2 -
          b m / 2 * (∑ j, (Function.update q i x j m) ^ 2)) -
        (a m * marketTotal q m - b m / 2 * (marketTotal q m) ^ 2 -
          b m / 2 * (∑ j, (q j m) ^ 2)) =
        x m * (a m - b m * marketTotal (Function.update q i x) m) -
          q i m * (a m - b m * marketTotal q m) := by
    rw [marketTotal_update, sum_apply_update (fun _ y ↦ (y m) ^ 2) q i x]
    ring
  have hsum := congrArg (fun f : M → ℝ ↦ ∑ m, f m) (funext hmarket)
  simp only [potential, profit, firmTotal, Function.update_self, sum_sub_distrib] at hsum ⊢
  linear_combination hsum - hcost

/-- The exact potential contract for a feasible unilateral change of a firm's supply vector. -/
theorem potential_action_update_sub (access : I → M → Prop) (a b : M → ℝ)
    (C : I → ℝ → ℝ) (q : ∀ j, Action access j) (i : I) (x : Action access i) :
    potential a b C (fun j ↦ (Function.update q i x j).val) -
        potential a b C (fun j ↦ (q j).val) =
      (game access a b C).payoff i (Function.update q i x) -
        (game access a b C).payoff i q := by
  have hupdate := funext (Function.apply_update (fun j (y : Action access j) ↦ y.val) q i x)
  simpa only [game, hupdate] using potential_update_sub a b C (fun j ↦ (q j).val) i x.val

/-- A feasible global maximizer is Nash. This implication asserts neither existence of a
maximizer nor uniqueness of the resulting equilibrium. -/
theorem isNash_of_maximizes_potential (access : I → M → Prop) (a b : M → ℝ)
    (C : I → ℝ → ℝ) (q : ∀ j, Action access j)
    (hmax : ∀ r : ∀ j, Action access j,
      potential a b C (fun j ↦ (r j).val) ≤ potential a b C (fun j ↦ (q j).val)) :
    (game access a b C).IsNash q := by
  rw [StrategicGame.isNash_iff]
  intro i x
  have hgap := potential_action_update_sub access a b C q i x
  have hm := hmax (Function.update q i x)
  linarith

/-- A single market with common linear cost has exactly the existing scalar Cournot payoff. -/
theorem profit_singleMarket (n : ℕ) (a b k : ℝ) (i : Fin n) (q : Fin n → ℝ) :
    profit (M := Unit) (fun _ ↦ a) (fun _ ↦ b) (fun _ t ↦ k * t) i (fun j _ ↦ q j) =
      Cournot.profit a b k i q := by
  simp only [profit, firmTotal, marketTotal, Fintype.sum_unique, Cournot.profit]
  ring

/-- With a single accessible market and common linear cost, the game is the scalar Cournot
game with each supply vector evaluated at that market. -/
theorem singleMarket_game_eq (n : ℕ) (a b k : ℝ) :
    game (I := Fin n) (M := Unit) (fun _ _ ↦ True) (fun _ ↦ a) (fun _ ↦ b)
        (fun _ t ↦ k * t) =
      (Cournot.game n a b k).comapActions
        (fun _ (x : Action (fun (_ : Fin n) (_ : Unit) ↦ True) _) ↦
          (⟨x.val (), x.property.1 ()⟩ : {v : ℝ // 0 ≤ v})) := by
  unfold game Cournot.game Cournot.unconstrainedGame StrategicGame.comapActions
  congr 1
  funext i q
  simpa only [profit, firmTotal, marketTotal, Fintype.sum_unique] using
    profit_singleMarket n a b k i (fun j ↦ (q j).val ())

end MathEconLib.Competition.Cournot.MultiMarket
