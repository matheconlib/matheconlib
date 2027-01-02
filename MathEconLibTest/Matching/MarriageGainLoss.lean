/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Matching.MarriageGainLoss
public import MathEconLibExamples.Matching.UnbalancedMarriage
import Mathlib.Tactic

/-! An unequal-population stable comparison and a sharp counterexample
to equality without individual rationality for women. -/

@[expose] public noncomputable section
namespace MathEconLibTest.MarriageGainLoss

open MathEconLib.Matching MathEconLibExamples.MarriageGainLoss

namespace Unequal

open MathEconLibExamples.Matching.UnbalancedMarriage

/-- The native three-men/two-women example moves from the crossed stable
matching to the diagonal one. Its two men gain while the unmatched man
ties; the two women lose. -/
theorem native_count_balance :
    Nat.card {m // market.ltM m (crossed m) (diagonal m)} =
      Nat.card {w // market.ltW w (diagonal.symm w) (crossed.symm w)} :=
  gain_count_eq_loss_count market crossed_stable
    ((MarriageMarket.StableMatching.le_iff_menWeaklyPrefer market).1 womenBest_le_menBest)
    diagonal_stable.1.2

/-- The two strict gains are actual partner comparisons; the third
participant remains indifferent. -/
theorem native_gain_controls :
    market.ltM 0 (crossed 0) (diagonal 0) ∧
    market.ltM 1 (crossed 1) (diagonal 1) ∧
    ¬ market.ltM 2 (crossed 2) (diagonal 2) := by
  change manRank 0 (crossed 0) < manRank 0 (diagonal 0) ∧
    manRank 1 (crossed 1) < manRank 1 (diagonal 1) ∧
    ¬ manRank 2 (crossed 2) < manRank 2 (diagonal 2)
  decide

end Unequal

/-- One man ranks woman one highest, woman zero next, single last. -/
def manRank : Option (Fin 2) → Fin 3
  | none => 0
  | some j => if j = 0 then 1 else 2

/-- Woman zero likes the man, woman one strictly prefers being single. -/
def womanRank (j : Fin 2) : Option Unit → Fin 2
  | none => if j = 0 then 0 else 1
  | some _ => if j = 0 then 1 else 0

/-- The man's preference is strict and complete over all options. -/
theorem manRank_injective : Function.Injective manRank := by decide

/-- Each woman's preference is strict and complete. -/
theorem womanRank_injective : ∀ j, Function.Injective (womanRank j) := by decide

/-- A strict marriage market with unacceptable partners allowed. -/
def market : MarriageMarket Unit (Fin 2) where
  prefM := fun _ => LinearOrder.lift' manRank manRank_injective
  prefW := fun j => LinearOrder.lift' (womanRank j) (womanRank_injective j)

/-- The only man initially marries woman zero. -/
def old : Unit ≃. Fin 2 where
  toFun _ := some 0
  invFun j := if j = 0 then some () else none
  inv := by decide

/-- The alternative forces woman one into a marriage she dislikes. -/
def new : Unit ≃. Fin 2 where
  toFun _ := some 1
  invFun j := if j = 1 then some () else none
  inv := by decide

/-- The original matching is stable. -/
theorem old_stable : market.IsStableMatching old := by decide

/-- Every man weakly prefers the alternative, and the lone man strictly
gains. -/
theorem gain_all : ∀ m, market.ltM m (old m) (new m) := by
  intro m
  change manRank (old m) < manRank (new m)
  revert m
  decide

/-- Both women strictly lose: one loses a preferred partner, the other
is assigned a partner whom she ranks below being single. -/
theorem loss_all : ∀ w, market.ltW w (new.symm w) (old.symm w) := by
  intro w
  change womanRank w (new.symm w) < womanRank w (old.symm w)
  revert w
  decide

/-- The missing individual-rationality hypothesis is genuinely false. -/
theorem not_ir : ¬ market.IndividuallyRationalW new := by
  intro h
  have h₁ := h (1 : Fin 2)
  change womanRank 1 none ≤ womanRank 1 (new.symm 1) at h₁
  exact (by decide : ¬ womanRank 1 none ≤ womanRank 1 (new.symm 1)) h₁

/-- Exactly one strict gainer and two strict losers in the native
counterexample. No artificial utility scale is used. -/
theorem one_gain_two_losses :
    Nat.card {m // market.ltM m (old m) (new m)} = 1 ∧
      Nat.card {w // market.ltW w (new.symm w) (old.symm w)} = 2 := by
  let eM : {m // market.ltM m (old m) (new m)} ≃ Unit :=
    Equiv.ofBijective Subtype.val
      ⟨Subtype.val_injective, fun m => ⟨⟨m, gain_all m⟩, rfl⟩⟩
  let eW : {w // market.ltW w (new.symm w) (old.symm w)} ≃ Fin 2 :=
    Equiv.ofBijective Subtype.val
      ⟨Subtype.val_injective, fun w => ⟨⟨w, loss_all w⟩, rfl⟩⟩
  rw [Nat.card_congr eM, Nat.card_congr eW]
  simp [Nat.card_eq_fintype_card]

/-- The weaker inequality is still certified in exactly the same
non-rational alternative. -/
theorem weak_count_control :
    Nat.card {m // market.ltM m (old m) (new m)} ≤
      Nat.card {w // market.ltW w (new.symm w) (old.symm w)} :=
  gain_count_le_loss_count market old_stable (by
    intro m
    let := market.prefM m
    exact (gain_all m).le)

end MathEconLibTest.MarriageGainLoss
