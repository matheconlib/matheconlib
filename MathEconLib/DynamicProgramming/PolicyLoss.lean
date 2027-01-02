/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Linarith

/-!
# Discounted loss from implementing a stationary policy

A state budget covers the corrected advantage of every rival plus the expected
discounted budget after following the proposed policy. This permits a large
one-time error in a transient state without charging it again after exit.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0)

/-- An evaluated feasible stationary policy cannot outperform the optimum. -/
theorem policy_value_le (hβ : β < 1) (π : S → A) (hπ : ∀ i, π i ∈ M.menu i)
    (w : S → ℝ) (hw : policyStep M β π w = w) (s : S) :
    w s ≤ valueFunction M β hβ s := by
  let V := valueFunction M β hβ
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => w j - V j)
    ⟨s, Finset.mem_univ _⟩
  apply sub_nonpos.mp
  refine (hi s (Finset.mem_univ _)).trans ?_
  have hm := (M.row i (π i)).expect_mono (fun j => w j - V j)
    (fun _ => w i - V i) (fun j => hi j (Finset.mem_univ _))
  rw [FinDist.expect_sub, FinDist.expect_const] at hm
  have hp : score M β w i (π i) = w i := congrFun hw i
  have hv : score M β V i (π i) ≤ V i :=
    (score_le_bellman M β V i (hπ i)).trans_eq (congrFun (fixed M β hβ) i)
  have hlt : (β : ℝ) < 1 := by exact_mod_cast hβ
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  unfold score at hp hv
  linarith only [hp, hv, mul_le_mul_of_nonneg_left hm β.coe_nonneg]

/-- The trial table can differ from both the optimal value and the evaluated
policy value. The budget test uses only the trial table and model primitives. -/
theorem policy_loss_le_of_residual (hβ : β < 1) {k δ : ℝ} (hk : 0 ≤ k)
    (mix : RowBound M k) (hc : (β : ℝ) * k < 1) (v : S → ℝ)
    (hr : ∀ i j, (v i - bellman M β v i) - (v j - bellman M β v j) ≤ δ)
    (π : S → A) (hπ : ∀ i, π i ∈ M.menu i) (w B : S → ℝ)
    (hw : policyStep M β π w = w)
    (test : ∀ i, ∀ b ∈ M.menu i,
      (β : ℝ) * tv (M.row i (π i)) (M.row i b) * δ / (1 - (β : ℝ) * k) -
        gap M β v i (π i) b + (β : ℝ) * (M.row i (π i)).expect B ≤ B i)
    (s : S) : valueFunction M β hβ s - w s ∈ Set.Icc 0 (B s) := by
  refine ⟨sub_nonneg.mpr (policy_value_le M β hβ π hπ w hw s), ?_⟩
  let V := valueFunction M β hβ
  let excess := fun i => V i - w i - B i
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ excess ⟨s, Finset.mem_univ _⟩
  apply sub_nonpos.mp
  refine (hi s (Finset.mem_univ _)).trans ?_
  obtain ⟨b, hb, he⟩ := attained M β V i
  have hv : bellman M β V i = V i := congrFun (fixed M β hβ) i
  rw [hv] at he
  have hg := discounted_gap_lower_bound M β hβ hk mix hc v hr i (π i) b
  change _ ≤ score M β V i (π i) - score M β V i b at hg
  rw [← he] at hg
  have hp : score M β w i (π i) = w i := congrFun hw i
  have hm := (M.row i (π i)).expect_mono (fun j => V j - w j - B j)
    (fun _ => excess i) (fun j => hi j (Finset.mem_univ _))
  rw [FinDist.expect_sub, FinDist.expect_sub, FinDist.expect_const] at hm
  have hd := mul_le_mul_of_nonneg_left hm β.coe_nonneg
  have hlt : (β : ℝ) < 1 := by exact_mod_cast hβ
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  unfold score at hg hp
  dsimp only [excess] at hd ⊢
  linarith only [hd, hg, hp, test i b hb]

end MathEconLib.DynamicProgramming.StochasticBellman
