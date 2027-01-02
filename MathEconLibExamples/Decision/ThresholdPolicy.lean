/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.ThresholdEncoding
public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Order.Bounds.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite joint coding and decision design

Following the coding/classification distinction of Zhuravlev–Mukhamedgaliev (1976),
the planner chooses a real threshold and a downstream action for each message.
With an encoder-dependent fee, the finite threshold reduction attains a joint optimum.
The economics form is deliberately compatible with the encoder-dependent cost
in MEL #1979 (head e8bdc82fd2ec25133b73dd3130d95dd4f86f04e9, MergerSignal.lean
blob f3bb278710324d8ac2645489a7f1b1b09394f14b). This standalone finite-decision
client neither changes nor imports that open draft's adaptive capital program.
The generic feasibility lemma also applies to predicates involving continuous responses.

A one-state example shows why fees on the raw cutoff must not be silently snapped.
-/

@[expose] public noncomputable section

open Finset MathEconLib.Probability MathEconLib.Decision.ThresholdEncoding
namespace MathEconLib.Examples.Decision.ThresholdPolicy

variable {S A : Type*} [Fintype S] [Nonempty S] [Finite A] [Nonempty A]

/-- Expected payoff of the chosen action after a binary message, minus the encoder's fee. -/
def payoff (d : FinDist S) (u : S → A → ℝ) (fee : (S → Bool) → ℝ)
    (e : S → Bool) (p : Bool → A) : ℝ :=
  d.expect (fun s ↦ u s (p (e s))) - fee e

/-- Optimizing the real cutoff together with the finite response policy attains its maximum
at one of the finitely many canonical observed cutoffs. No assumption on the encoder fee
or the downstream action payoffs is needed. -/
theorem optimal_threshold_policy (f : S → ℝ) (d : FinDist S) (u : S → A → ℝ)
    (fee : (S → Bool) → ℝ) :
    ∃ r ∈ representatives f, ∃ p : Bool → A,
      ∀ t : ℝ, ∀ q : Bool → A,
        payoff d u fee (binaryEncoder f t) q ≤ payoff d u fee (binaryEncoder f r) p := by
  classical
  let := Fintype.ofFinite A
  let options : Finset (ℝ × (Bool → A)) := (representatives f) ×ˢ univ
  have hn : options.Nonempty := (representatives_nonempty f).product univ_nonempty
  obtain ⟨⟨r, p⟩, hr, hmax⟩ :=
    exists_max_image options (fun z ↦ payoff d u fee (binaryEncoder f z.1) z.2) hn
  refine ⟨r, (mem_product.mp hr).1, p, fun t q ↦ ?_⟩
  have h := hmax (snap f t, q) (mem_product.mpr ⟨snap_mem f t, mem_univ q⟩)
  simpa only [binary_snap] using h

/-- If every observed score is zero, a false message occurs precisely for positive
cutoffs. If the fee is the raw cutoff itself, its feasible infimum is zero and unattained,
despite the encoder being identical for every feasible cutoff. -/
theorem raw_fee_infimum_unattained :
    IsGLB {t : ℝ | binaryEncoder (fun _ : Unit ↦ (0 : ℝ)) t () = false} 0 ∧
      (0 : ℝ) ∉ {t : ℝ | binaryEncoder (fun _ : Unit ↦ (0 : ℝ)) t () = false} := by
  have hset : {t : ℝ | binaryEncoder (fun _ : Unit ↦ (0 : ℝ)) t () = false} =
      Set.Ioi (0 : ℝ) := by ext t; simp [binaryEncoder, not_le]
  rw [hset]
  refine ⟨⟨?_, ?_⟩, by simp⟩
  · intro t ht
    exact (show 0 < t from ht).le
  · intro l hl
    by_contra! h
    have ht : l / 2 ∈ Set.Ioi (0 : ℝ) := by simpa using (show 0 < l / 2 by linarith)
    have h' := hl ht
    linarith

/-- The feasible cutoff 1/2 snaps to 1. The encoder stays unchanged but the raw fee changes. -/
theorem raw_fee_snap_changes :
    snap (fun _ : Unit ↦ (0 : ℝ)) (1 / 2) = 1 ∧
      binaryEncoder (fun _ : Unit ↦ (0 : ℝ)) 1 =
        binaryEncoder (fun _ : Unit ↦ (0 : ℝ)) (1 / 2) ∧ (1 : ℝ) ≠ 1 / 2 := by
  let f : Unit → ℝ := fun _ ↦ 0
  have hnone : ¬ (candidates f (1 / 2)).Nonempty := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ scores f := (mem_filter.mp hx).1
    have ht : (1 / 2 : ℝ) ≤ x := (mem_filter.mp hx).2
    obtain ⟨s, _, he⟩ := mem_image.mp hx'
    rw [← he] at ht
    norm_num [f] at ht
  have hmax : (scores f).max' (scores_nonempty f) = 0 := by
    apply le_antisymm
    · apply max'_le
      intro x hx
      obtain ⟨s, _, rfl⟩ := mem_image.mp hx
      exact le_rfl
    · exact le_max' _ _ (score_mem f ())
  have hs : snap f (1 / 2) = 1 := by
    rw [snap, dite_eq_right hnone, upperCut, hmax, zero_add]
  change snap f (1 / 2) = 1 ∧ binaryEncoder f 1 = binaryEncoder f (1 / 2) ∧ _
  refine ⟨hs, ?_, by norm_num⟩
  exact (congrArg (binaryEncoder f) hs.symm).trans (binary_snap f _)

end MathEconLib.Examples.Decision.ThresholdPolicy
