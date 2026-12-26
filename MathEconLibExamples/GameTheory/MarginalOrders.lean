/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stable sharing by random arrival order

In a convex transferable-utility game, even a biased lottery over arrival orders
pays every coalition at least its standalone value in expectation. Uniform orders
give the random-order definition of the Shapley value. No factorial formula is needed.

See L. S. Shapley (1971), Cores of convex games, International Journal of Game Theory.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.MarginalOrders

open Finset MathEconLib.Probability

variable {I : Type*} [DecidableEq I]

/-- Members of a group who arrived before a given member. -/
def prior (r : I → ℕ) (S : Finset I) (i : I) := S.filter fun j => r j < r i

/-- Contributions calculated within a subgroup telescope in arrival order. -/
theorem telescope (v : Finset I → ℝ) (r : I → ℕ) (hr : Function.Injective r)
    (S : Finset I) :
    ∑ i ∈ S, (v (insert i (prior r S i)) - v (prior r S i)) = v S - v ∅ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨k, hk, hm⟩ := S.exists_max_image r h
    have he : prior r S k = S.erase k := by
      ext i
      simp only [prior, mem_filter, mem_erase]
      exact ⟨fun ⟨hi, ht⟩ => ⟨ne_of_apply_ne r ht.ne, hi⟩,
        fun ⟨hn, hi⟩ => ⟨hi, lt_of_le_of_ne (hm i hi) (hr.ne hn)⟩⟩
    have hp : ∀ i ∈ S.erase k, prior r S i = prior r (S.erase k) i := by
      intro i hi
      have hle := hm i (mem_erase.mp hi).2
      ext j
      simp only [prior, mem_filter, mem_erase]
      exact ⟨fun ⟨hj, ht⟩ => ⟨⟨ne_of_apply_ne r (ht.trans_le hle).ne, hj⟩, ht⟩,
        fun ⟨⟨_, hj⟩, ht⟩ => ⟨hj, ht⟩⟩
    rw [← sum_erase_add _ _ hk, he, insert_erase hk]
    have ht := ih _ (erase_ssubset hk)
    have heq : (∑ i ∈ S.erase k, (v (insert i (prior r S i)) - v (prior r S i))) =
        v (S.erase k) - v ∅ := by
      refine Eq.trans (sum_congr rfl ?_) ht
      intro i hi
      rw [hp i hi]
    rw [heq]
    ring

variable [Fintype I]

/-- A bijection gives each participant a distinct position. -/
abbrev OrderOf (I : Type*) [Fintype I] := I ≃ Fin (Fintype.card I)

/-- Pay the increment in value on joining one's predecessors. -/
def pay (v : Finset I → ℝ) (r : OrderOf I) (i : I) : ℝ :=
  let P := prior (fun j => (r j).val) univ i
  v (insert i P) - v P

/-- Supermodularity guarantees that every coalition covers its outside option. -/
theorem stable (v : Finset I → ℝ) (hv : v ∅ = 0)
    (hc : ∀ S T, v S + v T ≤ v (S ∪ T) + v (S ∩ T)) (r : OrderOf I) (S : Finset I) :
    v S ≤ ∑ i ∈ S, pay v r i := by
  let f := fun j => (r j).val
  have ht := telescope v f (Fin.val_injective.comp r.injective) S
  rw [hv, sub_zero] at ht
  rw [← ht]
  apply sum_le_sum
  intro i _
  have hs : prior f S i ⊆ prior f univ i :=
    filter_subset_filter _ (subset_univ S)
  have hn : i ∉ prior f univ i := by simp [prior]
  have h := hc (insert i (prior f S i)) (prior f univ i)
  rw [insert_union, union_eq_right.mpr hs, insert_inter_of_notMem hn,
    inter_eq_left.mpr hs] at h
  change v (insert i (prior f S i)) - v (prior f S i) ≤
    v (insert i (prior f univ i)) - v (prior f univ i)
  linarith

/-- Any lottery over arrival orders is efficient and stable in expectation. -/
theorem lottery (v : Finset I → ℝ) (hv : v ∅ = 0)
    (hc : ∀ S T, v S + v T ≤ v (S ∪ T) + v (S ∩ T))
    (d : FinDist (OrderOf I)) :
    (∑ i, d.expect fun r => pay v r i) = v univ ∧
      ∀ S, v S ≤ ∑ i ∈ S, d.expect fun r => pay v r i := by
  have he (S : Finset I) : (∑ i ∈ S, d.expect fun r => pay v r i) =
      d.expect (fun r => ∑ i ∈ S, pay v r i) := by
    simp only [FinDist.expect_eq_sum, smul_sum]
    rw [sum_comm]
  constructor
  · rw [he]
    have ht (r : OrderOf I) : ∑ i, pay v r i = v univ := by
      simpa only [pay, hv, sub_zero] using
        telescope v (fun i => (r i).val) (Fin.val_injective.comp r.injective) univ
    simp only [ht, FinDist.expect_const]
  · intro S
    rw [he]
    exact (d.expect_const (v S)).symm.le.trans
      (d.expect_mono _ _ fun r => stable v hv hc r S)

/-- Uniform arrival orders give the Shapley allocation in the core. -/
theorem shapley (v : Finset I → ℝ) (hv : v ∅ = 0)
    (hc : ∀ S T, v S + v T ≤ v (S ∪ T) + v (S ∩ T)) :
    letI : Nonempty (OrderOf I) := ⟨Fintype.equivFin I⟩
    let x := fun i => (FinDist.uniform (α := OrderOf I)).expect fun r => pay v r i
    (∑ i, x i) = v univ ∧ ∀ S, v S ≤ ∑ i ∈ S, x i := by
  let _ : Nonempty (OrderOf I) := ⟨Fintype.equivFin I⟩
  exact lottery v hv hc FinDist.uniform

end MathEconLib.Examples.MarginalOrders
