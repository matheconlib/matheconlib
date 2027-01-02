/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.GameTheory.Approachability.Cone
public import MathEconLib.GameTheory.Approachability.ScalarResponse
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Blackwell approachability of the nonpositive orthant

In a repeated finite game, suppose every mixed opponent action has a mixed learner reply with
nonpositive expected payoff in every coordinate. One learner feedback rule then bounds every
signed cumulative coordinate by `R√T`, where `R` bounds the Euclidean norm of pure stage payoffs.

The bound is for payoffs averaged over the learner's own action at each round and holds for every
sequence of pure opponent moves. See David Blackwell (1956),
“An analog of the minimax theorem for vector payoffs”, *Pacific Journal of Mathematics*
6(1), 1–8, https://doi.org/10.2140/pjm.1956.6.1.
-/

@[expose] public section

open MathEconLib.Probability
open scoped BigOperators

namespace MathEconLib.GameTheory.Approachability

variable {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]

private theorem inner_expect {α : Type*} [Fintype α] (p : FinDist α)
    (r : EuclideanSpace ℝ ι) (f : α → EuclideanSpace ℝ ι) :
    inner ℝ r (p.expect f) = p.expect (fun a ↦ inner ℝ r (f a)) := by
  simp only [FinDist.expect_eq_sum, inner_sum, real_inner_smul_right, smul_eq_mul]

private theorem norm_expect_le (p : FinDist A) (f : A → EuclideanSpace ℝ ι) {R : ℝ}
    (h : ∀ a, ‖f a‖ ≤ R) : ‖p.expect f‖ ≤ R := by
  rw [FinDist.expect_eq_sum]
  calc
    ‖∑ a, p.pmf a • f a‖ ≤ ∑ a, ‖p.pmf a • f a‖ := norm_sum_le _ _
    _ ≤ ∑ a, p.pmf a * R := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (p.nonneg a)]
      exact mul_le_mul_of_nonneg_left (h a) (p.nonneg a)
    _ = R := by rw [← Finset.sum_mul, p.sum_one, one_mul]

/-- Responsiveness to every mixed opponent action yields one mixed learner feedback rule with
every cumulative payoff coordinate at most `R * √T` against every opponent sequence.
The cumulative state starts at zero, and the step at index `n` adds the expected payoff
at round `n`. -/
theorem exists_orthant_strategy [Nonempty B] (g : A → B → EuclideanSpace ℝ ι) {R : ℝ}
    (hg : ∀ a b, ‖g a b‖ ≤ R)
    (h : ∀ q : FinDist B, ∃ p : FinDist A, ∀ i, p.expect (fun a ↦ q.expect (g a)) i ≤ 0) :
    ∃ play : EuclideanSpace ℝ ι → FinDist A,
      ∀ (b : ℕ → B) (S : ℕ → EuclideanSpace ℝ ι), S 0 = 0 →
        (∀ n, S (n + 1) = S n + (play (S n)).expect (fun a ↦ g a (b n))) →
        ∀ (T : ℕ) (i : ι), S T i ≤ R * Real.sqrt T := by
  classical
  let K : Set (EuclideanSpace ℝ ι) := {x | ∀ i, x i ≤ 0}
  have hc : Convex ℝ K := by
    intro x hx y hy a b ha hb _
    exact fun i ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy i))
  have hcl : IsClosed K := by
    have hK : K = ⋂ i : ι, {x : EuclideanSpace ℝ ι | x i ≤ 0} := by
      ext x
      simp [K]
    rw [hK]
    exact isClosed_iInter fun i ↦ isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const
  have hzero : 0 ∈ K := by simp [K]
  have hsmul : ∀ c : ℝ, 0 ≤ c → ∀ k ∈ K, c • k ∈ K :=
    fun c hc k hk i ↦ mul_nonpos_of_nonneg_of_nonpos hc (hk i)
  have hR : 0 ≤ R := by
    obtain ⟨p, _⟩ := h FinDist.uniform
    obtain ⟨a, _⟩ := p.exists_pmf_pos
    exact (norm_nonneg _).trans (hg a (Classical.choice ‹Nonempty B›))
  let mixedPayoff (p : FinDist A) (b : B) := p.expect (fun a ↦ g a b)
  have hmixed (p : FinDist A) (b : B) : ‖mixedPayoff p b‖ ≤ R :=
    norm_expect_le p _ (fun a ↦ hg a b)
  have hresponse (r : EuclideanSpace ℝ ι) (hpolar : ∀ k ∈ K, inner ℝ r k ≤ 0) :
      ∃ p, ∀ b, inner ℝ r (mixedPayoff p b) ≤ 0 := by
    have hr (i : ι) : 0 ≤ r i := by
      have hk : EuclideanSpace.single i (-1 : ℝ) ∈ K := by
        intro j
        by_cases hij : j = i <;> simp [PiLp.single_apply, hij]
      simpa [EuclideanSpace.inner_single_right] using hpolar _ hk
    obtain ⟨p, hp⟩ := exists_scalar_response (fun a b ↦ inner ℝ r (g a b)) 0 (by
      intro q
      obtain ⟨p, hp⟩ := h q
      refine ⟨p, ?_⟩
      simp only [← inner_expect]
      simp only [PiLp.inner_apply, Real.inner_apply]
      exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hr i) (hp i))
    exact ⟨p, fun b ↦ by simpa only [mixedPayoff, inner_expect] using hp b⟩
  -- Apply the cone strategy to mixed learner actions, as in Arthur Freitas Ramos's client.
  obtain ⟨play, hplay⟩ :=
    exists_cone_strategy hc hcl hzero hsmul mixedPayoff hR hmixed hresponse
  refine ⟨play, fun b S h0 hstep T i ↦ ?_⟩
  by_cases hT : T = 0
  · simp [hT, h0]
  have ht : 0 < T := Nat.pos_of_ne_zero hT
  have ht' : 0 < (T : ℝ) := Nat.cast_pos.mpr ht
  obtain ⟨v, hv, hbound⟩ := hplay b S h0 hstep T ht
  have hcoord := (le_abs_self _).trans
    ((PiLp.norm_apply_le ((T : ℝ)⁻¹ • S T - v) i).trans hbound)
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hcoord
  have hdiv : S T i / (T : ℝ) ≤ R / Real.sqrt T := by
    rw [div_eq_inv_mul]
    simpa only [sub_zero] using (sub_le_sub_left (hv i) _).trans hcoord
  have hradius : R / Real.sqrt T = R * Real.sqrt T / (T : ℝ) := by
    apply (div_eq_div_iff (Real.sqrt_pos.2 ht').ne' ht'.ne').2
    rw [mul_assoc, Real.mul_self_sqrt ht'.le]
  exact (div_le_div_iff_of_pos_right ht').mp (hdiv.trans_eq hradius)

end MathEconLib.GameTheory.Approachability
