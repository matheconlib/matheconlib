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
  unfold cube
  rw [Fintype.coe_piFinset]
  exact isSublattice_pi fun _ _ ↦ LinearOrder.isSublattice _

private theorem monotone_payoff : Monotone payoff :=
  fun _ _ h ↦ add_le_add (add_le_add (h 0) (mul_le_mul_of_nonneg_left (h 1) (by norm_num))) (h 2)

/-- The expected payoff rises weakly as the bidder moves from both low signals to both high. -/
theorem condExp_low_le_high :
    condExpOn weight payoff (signalBlockSlice cube observed (fun _ ↦ 0)) ≤
      condExpOn weight payoff (signalBlockSlice cube observed (fun _ ↦ 1)) := by
  refine (monotoneOn_condExpOn_signalBlockSlice_of_affiliated affiliated_weight
    (fun _ _ ↦ Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _)
    cube_sublattice monotone_payoff observed) ?_ ?_ (fun _ ↦ zero_le_one)
  · exact ⟨fun _ ↦ 0, mem_signalBlockSlice.2 ⟨mem_cube.2 (fun _ ↦ Or.inl rfl), fun _ ↦ rfl⟩⟩
  · exact ⟨fun _ ↦ 1, mem_signalBlockSlice.2 ⟨mem_cube.2 (fun _ ↦ Or.inr rfl), fun _ ↦ rfl⟩⟩

private theorem signalBlockSlice_eq_pair (a b : ℝ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    signalBlockSlice cube observed (observed.restrict ![a, b, 0]) =
      {![a, b, 0], ![a, b, 1]} := by
  classical
  ext x
  simp [mem_cube, observed, funext_iff, Fin.forall_fin_succ]
  aesop

private theorem condExpOn_binaryFiber (g : (Fin 3 → ℝ) → ℝ) (a b : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    condExpOn weight g (signalBlockSlice cube observed (observed.restrict ![a, b, 0])) =
      (g ![a, b, 0] + g ![a, b, 1] * (2 : ℝ) ^ (a + b)) / (1 + (2 : ℝ) ^ (a + b)) := by
  rw [signalBlockSlice_eq_pair a b ha hb]
  have hne : (![a, b, 0] : Fin 3 → ℝ) ≠ ![a, b, 1] := fun h ↦ by
    simpa using congrFun h (2 : Fin 3)
  simp [condExpOn, sum_insert, hne, weight]

-- Each pair gives the means at (1, 0) and (0, 1), in that order.
example :
    let A := signalBlockSlice cube observed (observed.restrict ![1, 0, 0])
    let B := signalBlockSlice cube observed (observed.restrict ![0, 1, 0])
    let g (x : Fin 3 → ℝ) := 2 * x 0 + x 1 + x 2
    (condExpOn weight payoff A, condExpOn weight payoff B) = (5 / 3, 8 / 3) ∧
      (condExpOn weight g A, condExpOn weight g B) = (8 / 3, 5 / 3) := by
  norm_num [condExpOn_binaryFiber, payoff]

/-- Conditioning on the boxes from `(0, 0)` to `(1, 0)` and from `(1, 0)` to `(1, 1)`.
They overlap at `(1, 0)` and leave the rival's signal unobserved. -/
theorem condExp_overlapping_boxes_le :
    let lo := observed.restrict ![0, 0, 0]
    let mid := observed.restrict ![1, 0, 0]
    let hi := observed.restrict ![1, 1, 0]
    condExpOn weight payoff (signalBlockBoxSlice cube observed lo mid) ≤
      condExpOn weight payoff (signalBlockBoxSlice cube observed mid hi) := by
  dsimp only
  have hlo : (![0, 0, 0] : Fin 3 → ℝ) ≤ ![1, 0, 0] := by
    intro i
    fin_cases i <;> norm_num
  have hhi : (![1, 0, 0] : Fin 3 → ℝ) ≤ ![1, 1, 0] := by
    intro i
    fin_cases i <;> norm_num
  have hmid : (![1, 0, 0] : Fin 3 → ℝ) ∈ cube := by
    rw [mem_cube]
    intro i
    fin_cases i <;> norm_num
  apply condExpOn_signalBlockBoxSlice_le_of_affiliated affiliated_weight
    (fun _ _ ↦ Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _)
    cube_sublattice monotone_payoff (fun j ↦ hlo j) (fun j ↦ hhi j)
  · exact ⟨_, mem_signalBlockBoxSlice.2 ⟨hmid, fun j ↦ hlo j, fun _ ↦ le_rfl⟩⟩
  · exact ⟨_, mem_signalBlockBoxSlice.2 ⟨hmid, fun _ ↦ le_rfl, fun j ↦ hhi j⟩⟩

/-- If a profile's weight is its rival signal, the all-zero profile has zero weight.
The all-one profile gives both these conditioning boxes positive total mass. -/
theorem condExp_boxes_le_with_zero_weights :
    condExpOn (fun x ↦ x 2) payoff (signalBlockBoxSlice cube observed (fun _ ↦ 0) (fun _ ↦ 1)) ≤
      condExpOn (fun x ↦ x 2) payoff
        (signalBlockBoxSlice cube observed (fun _ ↦ 1) (fun _ ↦ 1)) := by
  have hf : Affiliated (fun x : Fin 3 → ℝ ↦ x 2) := by
    intro x y
    simp only [Pi.sup_apply, Pi.inf_apply]
    rcases le_total (x 2) (y 2) with h | h
    · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, mul_comm]
    · rw [sup_eq_left.mpr h, inf_eq_right.mpr h]
  have h0 (x : Fin 3 → ℝ) (hx : x ∈ cube) : 0 ≤ x 2 := by
    rcases mem_cube.mp hx 2 with h | h <;> norm_num [h]
  have hmass (lo : ↥observed → ℝ) (hlo : lo ≤ fun _ ↦ 1) :
      0 < ∑ x ∈ signalBlockBoxSlice cube observed lo (fun _ ↦ 1), x 2 := by
    refine Finset.sum_pos' (fun x hx ↦ h0 x (mem_signalBlockBoxSlice.mp hx).1) ?_
    exact ⟨fun _ ↦ 1,
      mem_signalBlockBoxSlice.mpr ⟨mem_cube.mpr (fun _ ↦ Or.inr rfl), hlo, fun _ ↦ le_rfl⟩,
      zero_lt_one⟩
  exact condExpOn_signalBlockBoxSlice_le_of_affiliated_of_pos_mass hf h0 cube_sublattice
    (monotone_payoff.monotoneOn _) (fun _ ↦ zero_le_one) le_rfl
    (hmass _ (fun _ ↦ zero_le_one)) (hmass _ le_rfl)

end MathEconLib.Auction.Affiliation.SignalBlockExamples
