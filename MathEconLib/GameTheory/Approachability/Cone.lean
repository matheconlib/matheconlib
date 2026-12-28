/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Blackwell approachability for cones

Payoffs are centered at the vertex. A scalar response against every polar vector
gives a single state-dependent action valid against every opponent move.
The average bound uses the old projection as the next competitor.

This covers the cone case with a supplied scalar response. See David Blackwell (1956),
“An analog of the minimax theorem for vector payoffs”, *Pacific Journal of Mathematics*
6(1), 1–8, https://doi.org/10.2140/pjm.1956.6.1.
-/

@[expose] public section

namespace MathEconLib.GameTheory.Approachability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {s u : E}

/-- Testing a cone projection at zero and twice the projection gives orthogonality
and shows that the residual belongs to the polar cone. -/
theorem cone_projection_polar (hc : Convex ℝ K) (hz : 0 ∈ K)
    (hs : ∀ (c : ℝ), 0 ≤ c → ∀ k ∈ K, c • k ∈ K)
    (hu : u ∈ K) (hp : ‖s - u‖ = ⨅ w : K, ‖s - w‖) :
    inner ℝ (s - u) u = 0 ∧ ∀ k ∈ K, inner ℝ (s - u) k ≤ 0 := by
  have h := (norm_eq_iInf_iff_real_inner_le_zero hc hu).mp hp
  have h₀ := h 0 hz
  rw [zero_sub, inner_neg_right] at h₀
  have h₂ := h _ (hs 2 (by norm_num) u hu)
  rw [two_smul, add_sub_cancel_right] at h₂
  have he := le_antisymm h₂ (neg_nonpos.mp h₀)
  refine ⟨he, fun k hk ↦ ?_⟩
  simpa only [inner_sub_right, he, sub_zero] using h k hk

/-- A move whose inner product with the projection residual is nonpositive increases squared
distance to the target by at most the squared norm of the move. -/
theorem sq_inf_norm_add_le {x : E} (hu : u ∈ K)
    (hp : ‖s - u‖ = ⨅ w : K, ‖s - w‖) (hx : inner ℝ (s - u) x ≤ 0) :
    (⨅ w : K, ‖s + x - w‖) ^ 2 ≤ (⨅ w : K, ‖s - w‖) ^ 2 + ‖x‖ ^ 2 := by
  have hle : (⨅ w : K, ‖s + x - w‖) ≤ ‖s + x - u‖ :=
    ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨u, hu⟩ : K)
  have : Nonempty K := ⟨⟨u, hu⟩⟩
  refine (pow_le_pow_left₀ (le_ciInf fun _ ↦ norm_nonneg _) hle 2).trans ?_
  rw [add_sub_right_comm, norm_add_sq_real, hp]
  linarith

variable [CompleteSpace E] {A B : Type*} {R : ℝ}

/-- A Blackwell scalar response yields a strategy with cumulative squared distance
increasing by at most the squared radius, uniformly over opponent moves. -/
theorem exists_cone_response (hc : Convex ℝ K) (hcl : IsClosed K) (hz : 0 ∈ K)
    (hs : ∀ (c : ℝ), 0 ≤ c → ∀ k ∈ K, c • k ∈ K)
    (g : A → B → E) (hg : ∀ a b, ‖g a b‖ ≤ R)
    (hr : ∀ r : E, (∀ k ∈ K, inner ℝ r k ≤ 0) → ∃ a, ∀ b, inner ℝ r (g a b) ≤ 0) :
    ∃ play : E → A, ∀ s b,
      (⨅ w : K, ‖s + g (play s) b - w‖) ^ 2 ≤ (⨅ w : K, ‖s - w‖) ^ 2 + R ^ 2 := by
  suffices ∀ s : E, ∃ a, ∀ b,
      (⨅ w : K, ‖s + g a b - w‖) ^ 2 ≤ (⨅ w : K, ‖s - w‖) ^ 2 + R ^ 2 from
    Classical.axiomOfChoice this
  intro s
  obtain ⟨u, hu, hp⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, hz⟩ hcl.isComplete hc s
  obtain ⟨a, ha⟩ := hr _ (cone_projection_polar hc hz hs hu hp).2
  exact ⟨a, fun b ↦ (sq_inf_norm_add_le hu hp (ha b)).trans
    (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (hg a b) 2) _)⟩

/-- Any path satisfying the squared-distance recurrence has an explicit cone witness
for the average at every positive horizon. -/
theorem cone_average_bound (hc : Convex ℝ K) (hcl : IsClosed K) (hz : 0 ∈ K)
    (hs : ∀ (c : ℝ), 0 ≤ c → ∀ k ∈ K, c • k ∈ K) (hR : 0 ≤ R)
    (S : ℕ → E) (h0 : S 0 = 0)
    (step : ∀ n, (⨅ w : K, ‖S (n + 1) - w‖) ^ 2 ≤ (⨅ w : K, ‖S n - w‖) ^ 2 + R ^ 2)
    {T : ℕ} (hT : 0 < T) :
    ∃ v ∈ K, ‖(T : ℝ)⁻¹ • S T - v‖ ≤ R / Real.sqrt T := by
  have : Nonempty K := ⟨⟨0, hz⟩⟩
  have bound (n : ℕ) : (⨅ w : K, ‖S n - w‖) ^ 2 ≤ (n : ℝ) * R ^ 2 := by
    induction n with
    | zero =>
      have he : (⨅ w : K, ‖S 0 - w‖) = 0 := by
        refine le_antisymm ?_ (le_ciInf fun _ ↦ norm_nonneg _)
        have hl : (⨅ w : K, ‖S 0 - w‖) ≤ ‖S 0 - (0 : E)‖ :=
          ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨0, hz⟩ : K)
        simpa [h0] using hl
      simp [he]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (step n).trans (add_le_add_left ih _)
  obtain ⟨u, hu, hp⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, hz⟩ hcl.isComplete hc (S T)
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  refine ⟨_, hs (T : ℝ)⁻¹ (by positivity) u hu, ?_⟩
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (T : ℝ)⁻¹), hp]
  have hb := Real.le_sqrt_of_sq_le (bound T)
  rw [Real.sqrt_mul ht.le, Real.sqrt_sq hR] at hb
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (T : ℝ)⁻¹)).trans_eq ?_
  rw [eq_div_iff (Real.sqrt_pos.2 ht).ne', mul_assoc, mul_right_comm (Real.sqrt _) R,
    ← sq, Real.sq_sqrt ht.le, inv_mul_cancel_left₀ ht.ne']

/-- One feedback rule works at every horizon against every realized opponent sequence.
For a translated cone use the stage payoff minus the vertex as `g`. -/
theorem exists_cone_strategy (hc : Convex ℝ K) (hcl : IsClosed K) (hz : 0 ∈ K)
    (hs : ∀ (c : ℝ), 0 ≤ c → ∀ k ∈ K, c • k ∈ K)
    (g : A → B → E) (hR : 0 ≤ R) (hg : ∀ a b, ‖g a b‖ ≤ R)
    (hr : ∀ r : E, (∀ k ∈ K, inner ℝ r k ≤ 0) → ∃ a, ∀ b, inner ℝ r (g a b) ≤ 0) :
    ∃ play : E → A, ∀ (b : ℕ → B) (S : ℕ → E), S 0 = 0 →
      (∀ n, S (n + 1) = S n + g (play (S n)) (b n)) →
      ∀ T : ℕ, 0 < T → ∃ v ∈ K, ‖(T : ℝ)⁻¹ • S T - v‖ ≤ R / Real.sqrt T := by
  obtain ⟨play, hplay⟩ := exists_cone_response hc hcl hz hs g hg hr
  refine ⟨play, fun b S h0 hstep _ ht ↦ cone_average_bound hc hcl hz hs hR S h0 ?_ ht⟩
  intro n
  rw [hstep n]
  exact hplay _ _

end MathEconLib.GameTheory.Approachability
