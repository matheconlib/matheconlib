/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Auction.Affiliation.MonotoneCondExp

/-! # Conditioning on a bidder's two binary signals

A bidder observes quality and demand signals `a` and `b`. A rival observes `r`.
On the binary cube, the profile `(a, b, r)` has weight `2 ^ (r * (a + b))`.
The example applies finite block monotonicity to the payoff `a + 2 * b + r`
at the observed blocks `(0, 0) ≤ (1, 1)`.

The blocks `(1, 0)` and `(0, 1)` are incomparable. At either block the two rival
signals have weights `1` and `2`, so the mean of `r` is `2 / 3` in both cases.
The two conditional payoffs are therefore `5 / 3` and `8 / 3` respectively.
Changing the payoff to `2 * a + b + r` reverses the ordering.
-/

@[expose] public section

namespace MathEconLib.Auction.Affiliation.SignalBlockExamples

open Finset

/-- The eight profiles of the three binary signals. -/
noncomputable def cube : Finset (Fin 3 → ℝ) :=
  Fintype.piFinset (fun _ ↦ {0, 1})

/-- The two coordinates observed by the first bidder. -/
def observed : Finset (Fin 3) := {0, 1}

/-- The unnormalized weights pair each of the first bidder's signals with the rival's. -/
noncomputable def weight (x : Fin 3 → ℝ) : ℝ :=
  (2 : ℝ) ^ (x 0 * x 2 + x 1 * x 2)

/-- A payoff that weights demand twice as heavily as quality or the rival's signal. -/
noncomputable def payoff (x : Fin 3 → ℝ) : ℝ := x 0 + 2 * x 1 + x 2

private theorem mul_add_mul_le_sorted (a b c d : ℝ) :
    a * c + b * d ≤ (a ⊔ b) * (c ⊔ d) + (a ⊓ b) * (c ⊓ d) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  all_goals simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, add_comm, le_refl, *]
  all_goals first | exact mul_add_mul_le_mul_add_mul hab hdc
                  | exact mul_add_mul_le_mul_add_mul' hba hcd

private theorem affiliated_weight : Affiliated weight := by
  intro x y
  simp only [weight, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  simpa only [Pi.sup_apply, Pi.inf_apply, add_add_add_comm] using
    add_le_add (mul_add_mul_le_sorted (x 0) (y 0) (x 2) (y 2))
      (mul_add_mul_le_sorted (x 1) (y 1) (x 2) (y 2))

private theorem mem_cube {x : Fin 3 → ℝ} : x ∈ cube ↔ ∀ i, x i = 0 ∨ x i = 1 := by
  simp [cube]

private theorem cube_sublattice : IsSublattice (↑cube : Set (Fin 3 → ℝ)) := by
  constructor
  all_goals intro x hx y hy
  all_goals simp only [Finset.mem_coe, mem_cube] at hx hy ⊢
  · exact fun i ↦ (le_total (x i) (y i)).elim
      (fun h ↦ by simpa only [Pi.sup_apply, sup_eq_right.2 h] using hy i)
      (fun h ↦ by simpa only [Pi.sup_apply, sup_eq_left.2 h] using hx i)
  · exact fun i ↦ (le_total (x i) (y i)).elim
      (fun h ↦ by simpa only [Pi.inf_apply, inf_eq_left.2 h] using hx i)
      (fun h ↦ by simpa only [Pi.inf_apply, inf_eq_right.2 h] using hy i)

private theorem monotone_payoff : Monotone payoff :=
  fun _ _ h ↦ add_le_add (add_le_add (h 0) (mul_le_mul_of_nonneg_left (h 1) (by norm_num))) (h 2)

/-- The expected payoff rises weakly as the bidder moves from both low signals to both high. -/
theorem condExp_low_le_high :
    condExpOn weight payoff (signalBlockSlice cube observed (fun _ ↦ 0)) ≤
      condExpOn weight payoff (signalBlockSlice cube observed (fun _ ↦ 1)) := by
  refine (monotoneOn_condExpBlockSlice_of_affiliated affiliated_weight
    (fun _ _ ↦ Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _)
    cube_sublattice monotone_payoff observed) ?_ ?_ (fun _ ↦ zero_le_one)
  · exact ⟨fun _ ↦ 0, mem_signalBlockSlice.2 ⟨mem_cube.2 (fun _ ↦ Or.inl rfl), fun _ ↦ rfl⟩⟩
  · exact ⟨fun _ ↦ 1, mem_signalBlockSlice.2 ⟨mem_cube.2 (fun _ ↦ Or.inr rfl), fun _ ↦ rfl⟩⟩

end MathEconLib.Auction.Affiliation.SignalBlockExamples
