/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLibExamples.Process.YieldChain
public import MathEconLibExamples.Choice.Debottleneck
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Saleable output under a capital budget

A unit of input at a stage yields the product of its own retention and every
downstream retention. Express installed capacity and expansion prices per unit of
saleable output. The serial expansion formula then computes the largest order the
chain can fill. The conversion adapts Sven Hardy Benson's proof in
[PR #1211](https://github.com/matheconlib/matheconlib/pull/1211).
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.YieldChain

open MathEconLib.Examples.Choice.SerialExpansion

/-- Capacity and price in output units, starting with downstream retention `d`. -/
def adjusted : List Stage → ℝ → List (ℝ × ℝ)
  | [], _ => []
  | s :: rest, d =>
    (s.capacity * (d * s.retention), s.price / (d * s.retention)) ::
      adjusted rest (d * s.retention)

private theorem convert_cost (chain : List Stage) {d : ℝ} (hd : 0 < d) (q : ℝ) :
    minimum chain (q / d) =
      ((adjusted chain d).map (fun z ↦ z.2 * max 0 (q - z.1))).sum := by
  induction chain generalizing d with
  | nil => simp [minimum, adjusted]
  | cons s rest ih =>
    have ht := mul_pos hd s.positive
    rw [minimum, div_div, ih ht]
    simp only [adjusted, List.map_cons, List.sum_cons]
    congr 1
    rcases le_total q (s.capacity * (d * s.retention)) with h | h
    · rw [max_eq_left (sub_nonpos.mpr ((div_le_iff₀ ht).mpr h)),
        max_eq_left (sub_nonpos.mpr h), mul_zero, mul_zero]
    · rw [max_eq_right (sub_nonneg.mpr ((le_div_iff₀ ht).mpr h)),
        max_eq_right (sub_nonneg.mpr h)]
      field_simp [s.positive.ne']

private theorem adjusted_nonneg (chain : List Stage) {d : ℝ} (hd : 0 < d) :
    ∀ z ∈ adjusted chain d, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
  induction chain generalizing d with
  | nil => simp [adjusted]
  | cons s rest ih =>
    have ht := mul_pos hd s.positive
    rw [adjusted, List.forall_mem_cons]
    exact ⟨⟨mul_nonneg s.capacity_nonneg ht.le, div_nonneg s.price_nonneg ht.le⟩, ih ht⟩

variable (chain : List Stage)

/-- Installed capacity measured in units of saleable output. -/
def outputCapacity (i : Fin (adjusted chain 1).length) : ℝ :=
  ((adjusted chain 1).get i).1

/-- Cost of adding one unit of saleable output capacity at this stage. -/
def outputPrice (i : Fin (adjusted chain 1).length) : ℝ :=
  ((adjusted chain 1).get i).2

private theorem output_nonneg (i : Fin (adjusted chain 1).length) :
    0 ≤ outputCapacity chain i ∧ 0 ≤ outputPrice chain i :=
  adjusted_nonneg chain zero_lt_one _ (List.get_mem _ i)

/-- The stagewise conversion preserves the exact expansion bill. -/
theorem minimum_eq_spend (q : ℝ) :
    minimum chain q = spend (outputCapacity chain) (outputPrice chain) q := by
  have h := convert_cost chain zero_lt_one q
  rw [div_one] at h
  conv at h => rhs; rw [← List.ofFn_get (adjusted chain 1), List.map_ofFn, List.sum_ofFn]
  exact h

/-- The adjusted serial problem and the physical chain admit the same nonnegative orders. -/
theorem saleable_eq_attainable (B : ℝ) :
    {q | 0 ≤ q ∧ delivers chain q B} = attainable (outputCapacity chain) (outputPrice chain) B := by
  ext q
  rw [Set.mem_ofPred_eq, mem_attainable_iff _ _ _ _ (fun i ↦ (output_nonneg chain i).2)]
  exact and_congr_right fun hq ↦ by rw [delivers_iff chain hq, minimum_eq_spend]

/-- Saleable throughput computed from the affordable adjusted stages. This is the
optimum when the total adjusted price is positive and the budget is nonnegative. -/
def throughput (B : ℝ) : ℝ := rate (outputCapacity chain) (outputPrice chain) B

/-- The largest saleable order exhausts the budget, even if some stages are free. -/
theorem throughput_spec {B : ℝ} (hB : 0 ≤ B) (hp : 0 < ∑ i, outputPrice chain i) :
    IsGreatest {q | 0 ≤ q ∧ delivers chain q B} (throughput chain B) ∧
      minimum chain (throughput chain B) = B := by
  rw [saleable_eq_attainable, minimum_eq_spend]
  have h := rate_spec_of_sum_pos (outputCapacity chain) (outputPrice chain) B
    (fun i ↦ (output_nonneg chain i).1) (fun i ↦ (output_nonneg chain i).2) hB hp
  exact ⟨⟨h.1.1, fun _ hq ↦ h.1.2 hq⟩, h.2.1⟩

/-- Every nonnegative order can be filled on an all-free chain, including the empty chain. -/
theorem saleable_eq_Ici_of_free {B : ℝ} (hB : 0 ≤ B) (hp : ∀ s ∈ chain, s.price = 0) :
    {q | 0 ≤ q ∧ delivers chain q B} = Set.Ici 0 := by
  rw [saleable_eq_attainable]
  refine attainable_eq_Ici_of_eq_zero _ _ _ ?_ hB
  have hfree (d : ℝ) : ∀ z ∈ adjusted chain d, z.2 = 0 := by
    induction chain generalizing d with
    | nil => simp [adjusted]
    | cons s rest ih =>
      rw [List.forall_mem_cons] at hp
      rw [adjusted, List.forall_mem_cons]
      exact ⟨by simp [hp.1], ih hp.2 _⟩
  exact fun i ↦ hfree 1 _ (List.get_mem _ i)

example {B : ℝ} (hB : 0 ≤ B) : {q | 0 ≤ q ∧ delivers [] q B} = Set.Ici 0 :=
  saleable_eq_Ici_of_free [] hB (by simp)

/-- A budget of seven buys exactly four units after 80% and 50% retention. -/
example :
    let last : Stage := ⟨7, 3, 0.5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let first : Stage := ⟨8, 2, 0.8, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let l := [last, first]
    throughput l 7 = 4 ∧ IsGreatest {q | 0 ≤ q ∧ delivers l q 7} 4 ∧ minimum l 4 = 7 := by
  intro last first l
  have hp : 0 < ∑ i, outputPrice l i := by
    refine Finset.sum_pos' (fun i _ ↦ (output_nonneg l i).2)
      ⟨⟨0, show 0 < 2 by decide⟩, Finset.mem_univ _, ?_⟩
    change 0 < (3 : ℝ) / (1 * 0.5)
    norm_num
  have h := throughput_spec l (by norm_num : (0 : ℝ) ≤ 7) hp
  have he : throughput l 7 = 4 := by
    have hq := h.2
    generalize throughput l 7 = q at hq ⊢
    norm_num [minimum, l, last, first, max_def, div_div] at hq
    split_ifs at hq <;> linarith
  exact ⟨he, he ▸ h⟩

end MathEconLibExamples.YieldChain
