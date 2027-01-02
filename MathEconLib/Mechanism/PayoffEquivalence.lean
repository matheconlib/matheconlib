/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Payoff equivalence on a convex type domain

Two payoff functions that share a supporting linear form at every declared type
have the same payoff increments. The proof compares the increments on a uniform
partition of each segment, so no differentiability assumption is needed.
-/

public section

open Set

namespace MathEconLib.Mechanism

private theorem unitInterval_payoff_sub_eq {f g a : ℝ → ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, f s + (t - s) * a s ≤ f t)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g s + (t - s) * a s ≤ g t) :
    f 1 - f 0 = g 1 - g 0 := by
  let h : ℝ → ℝ := fun t ↦ f t - g t
  have hstep {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      |h t - h s| ≤ (t - s) * (a t - a s) := by
    dsimp [h]
    rw [abs_le]
    constructor
    · nlinarith only [hf s hs t ht, hg t ht s hs]
    · nlinarith only [hf t ht s hs, hg s hs t ht]
  have hpartition (n : ℕ) (hn : 0 < (n : ℝ)) (i : ℕ) (hi : i ≤ n) :
      |h ((i : ℝ) / n) - h 0| ≤ (a ((i : ℝ) / n) - a 0) / n := by
    have hmem (j : ℕ) (hj : j ≤ n) : (j : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_le_one hn).mpr (Nat.cast_le.mpr hj)⟩
    induction i with
    | zero => simp
    | succ i ih =>
      let s := (i : ℝ) / n
      let t := ((i + 1 : ℕ) : ℝ) / n
      have hi' : i ≤ n := (Nat.le_succ i).trans hi
      have hmesh : t - s = 1 / (n : ℝ) := by
        dsimp [s, t]
        rw [Nat.cast_add, Nat.cast_one]
        ring
      have hlocal := hstep (hmem i hi') (hmem (i + 1) hi)
      change |h t - h s| ≤ (t - s) * (a t - a s) at hlocal
      rw [hmesh, one_div_mul_eq_div] at hlocal
      change |h t - h 0| ≤ (a t - a 0) / n
      calc
        |h t - h 0| = |(h t - h s) + (h s - h 0)| := by
          rw [sub_add_sub_cancel]
        _ ≤ |h t - h s| + |h s - h 0| := abs_add_le _ _
        _ ≤ (a t - a s) / n + (a s - a 0) / n := add_le_add hlocal (ih hi')
        _ = (a t - a 0) / n := by rw [← add_div, sub_add_sub_cancel]
  by_contra hne
  have habs : 0 < |h 1 - h 0| := by
    apply abs_pos.mpr
    intro hz
    apply hne
    dsimp [h] at hz
    linarith only [hz]
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((a 1 - a 0) / |h 1 - h 0|))
  have hn0 : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hend := hpartition n hn0 n le_rfl
  rw [div_self hn0.ne'] at hend
  exact ((div_lt_iff₀ habs).mp ((le_max_right _ _).trans_lt hn)).not_ge
    (by simpa only [mul_comm] using (le_div_iff₀ hn0).mp hend)

/-- Payoff functions with the same supporting linear form at each point of a convex domain
agree in their payoff differences between any two points of that domain. -/
theorem sub_eq_sub_of_common_linear_supports {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {f g : E → ℝ} {l : E → E →ₗ[ℝ] ℝ} (hD : Convex ℝ D)
    (hf : ∀ x ∈ D, ∀ y ∈ D, f x + l x (y - x) ≤ f y)
    (hg : ∀ x ∈ D, ∀ y ∈ D, g x + l x (y - x) ≤ g y)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    f y - f x = g y - g x := by
  let z : ℝ → E := AffineMap.lineMap x y
  have hz {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : z t ∈ D := hD.lineMap_mem hx hy ht
  have hsub (s t : ℝ) : z t - z s = (t - s) • (y - x) := by
    simp only [z, AffineMap.lineMap_apply_module', add_sub_add_right_eq_sub, sub_smul]
  have lift {k : E → ℝ} (hk : ∀ a ∈ D, ∀ b ∈ D, k a + l a (b - a) ≤ k b)
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      k (z s) + (t - s) * l (z s) (y - x) ≤ k (z t) := by
    simpa only [hsub, map_smul, smul_eq_mul] using hk (z s) (hz hs) (z t) (hz ht)
  simpa [z] using unitInterval_payoff_sub_eq (lift hf) (lift hg)

end MathEconLib.Mechanism
