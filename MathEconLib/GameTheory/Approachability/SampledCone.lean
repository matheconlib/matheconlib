/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.GameTheory.Approachability.Cone
public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Linarith

/-!
# Approachability with sampled learner actions

The learner controls a mixed action but receives the payoff of a draw.
A polar response in expectation suffices if the radius bounds each realized payoff.
The distance of the cumulative payoff has second moment at most `T * R²`.
The tail estimate is for a fixed horizon. It does not assert a deterministic
bound on every trajectory or simultaneous coverage of all horizons.

The finite transition identity is stated on test functions. The opponent may
depend on the past. Its move is held fixed in the inner expectation over the
learner's fresh draw. The bound needs only the resulting marginal identities.
For a time- and state-dependent opponent, `exists_sampled_path` constructs a law.

The projection argument builds on the cone case of David Blackwell (1956),
“An analog of the minimax theorem for vector payoffs”, *Pacific Journal of Mathematics*
6(1), 1–8, https://doi.org/10.2140/pjm.1956.6.1.
-/

@[expose] public noncomputable section

namespace MathEconLib.GameTheory.Approachability

open MathEconLib.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {A B Ω : Type*} [Fintype A] [Fintype Ω] {R : ℝ}

/-- Squared distance in the projection convention of the cone strategy. -/
def coneEnergy (K : Set E) (s : E) : ℝ := (⨅ w : K, ‖s - w‖) ^ 2

omit [InnerProductSpace ℝ E] in
private theorem energy_le {s u : E} (hu : u ∈ K) : coneEnergy K s ≤ ‖s - u‖ ^ 2 := by
  have : Nonempty K := ⟨⟨u, hu⟩⟩
  have h : (⨅ w : K, ‖s - w‖) ≤ ‖s - u‖ :=
    ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨u, hu⟩ : K)
  exact pow_le_pow_left₀ (le_ciInf fun _ ↦ norm_nonneg _) h 2

/-- One draw costs its second moment plus twice the signed response error.
An exact polar response makes the second term nonpositive. -/
theorem sampled_step (p : FinDist A) (g : A → E) {s u : E} (hu : u ∈ K)
    (hp : ‖s - u‖ = ⨅ w : K, ‖s - w‖) :
    p.expect (fun a ↦ coneEnergy K (s + g a)) ≤
      coneEnergy K s + p.expect (fun a ↦ ‖g a‖ ^ 2) + 2 * inner ℝ (s - u) (p.expect g) := by
  let f := fun a ↦ inner ℝ (s - u) (g a)
  have he : p.expect f = inner ℝ (s - u) (p.expect g) := by
    simp only [f, FinDist.expect_eq_sum, inner_sum, real_inner_smul_right, smul_eq_mul]
  have h := p.expect_mono (fun a ↦ coneEnergy K (s + g a))
    ((fun a ↦ coneEnergy K s + ‖g a‖ ^ 2) + (2 : ℝ) • f) fun a ↦ by
      refine (energy_le hu).trans ?_
      rw [add_sub_right_comm, norm_add_sq_real, hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      unfold coneEnergy f
      linarith
  rwa [FinDist.expect_add, FinDist.expect_const_add, FinDist.expect_smul,
    smul_eq_mul, he] at h

/-- One feedback rule bounds the realized second moment for every finite path law
obeying the sampling identity up to the chosen horizon. -/
theorem exists_sampled_strategy [CompleteSpace E] (hc : Convex ℝ K) (hcl : IsClosed K)
    (hz : 0 ∈ K) (hs : ∀ (c : ℝ), 0 ≤ c → ∀ k ∈ K, c • k ∈ K)
    (g : A → B → E) (hg : ∀ a b, ‖g a b‖ ≤ R)
    (hr : ∀ r : E, (∀ k ∈ K, inner ℝ r k ≤ 0) →
      ∃ p : FinDist A, ∀ b, inner ℝ r (p.expect fun a ↦ g a b) ≤ 0) :
    ∃ play : E → FinDist A, ∀ {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
      (S : ℕ → Ω → E) (b : ℕ → Ω → B) (T : ℕ), (∀ ω, S 0 ω = 0) →
      (∀ n < T, ∀ f : E → ℝ, μ.expect (fun ω ↦ f (S (n + 1) ω)) =
        μ.expect (fun ω ↦ (play (S n ω)).expect fun a ↦ f (S n ω + g a (b n ω)))) →
      μ.expect (fun ω ↦ coneEnergy K (S T ω)) ≤ T * R ^ 2 := by
  have step (s : E) : ∃ p : FinDist A, ∀ b,
      p.expect (fun a ↦ coneEnergy K (s + g a b)) ≤ coneEnergy K s + R ^ 2 := by
    obtain ⟨u, hu, hp⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, hz⟩ hcl.isComplete hc s
    obtain ⟨p, ht⟩ := hr _ (cone_projection_polar hc hz hs hu hp).2
    refine ⟨p, fun b ↦ ?_⟩
    have h := p.expect_mono (fun a ↦ ‖g a b‖ ^ 2) (fun _ ↦ R ^ 2)
      fun a ↦ pow_le_pow_left₀ (norm_nonneg _) (hg a b) 2
    rw [FinDist.expect_const] at h
    exact (sampled_step p (fun a ↦ g a b) hu hp).trans (by linarith [ht b])
  choose play hplay using step
  refine ⟨play, ?_⟩
  intro Ω _ μ S b T h0 hdraw
  have bound (n : ℕ) (hn : n ≤ T) :
      μ.expect (fun ω ↦ coneEnergy K (S n ω)) ≤ n * R ^ 2 := by
    induction n with
    | zero =>
      simp only [h0, FinDist.expect_const, Nat.cast_zero, zero_mul]
      simpa using (energy_le (s := 0) hz)
    | succ n ih =>
      rw [hdraw n hn (coneEnergy K), Nat.cast_succ, add_mul, one_mul]
      have h := μ.expect_mono
        (fun ω ↦ (play (S n ω)).expect fun a ↦ coneEnergy K (S n ω + g a (b n ω)))
        ((fun ω ↦ coneEnergy K (S n ω)) + fun _ ↦ R ^ 2) fun ω ↦ hplay _ _
      rw [FinDist.expect_add, FinDist.expect_const] at h
      exact h.trans (add_le_add_left (ih (Nat.le_of_succ_le hn)) _)
  exact bound T le_rfl

omit [InnerProductSpace ℝ E] in
/-- Markov bound for exceeding distance ε per round in cumulative units. -/
theorem sampled_tail (μ : FinDist Ω) (s : Ω → E) {T : ℕ} (ht : 0 < T)
    (h : μ.expect (fun ω ↦ coneEnergy K (s ω)) ≤ T * R ^ 2) {ε : ℝ} (he : 0 < ε) :
    μ.expect (fun ω ↦ if (T * ε) ^ 2 ≤ coneEnergy K (s ω) then (1 : ℝ) else 0) ≤
      R ^ 2 / (T * ε ^ 2) := by
  let bad := fun ω ↦ if (T * ε) ^ 2 ≤ coneEnergy K (s ω) then (1 : ℝ) else 0
  have hm := μ.expect_mono (((T : ℝ) * ε) ^ 2 • bad) (fun ω ↦ coneEnergy K (s ω))
    fun ω ↦ by
      rw [Pi.smul_apply, smul_eq_mul]
      unfold bad
      split
      · simpa
      · rw [mul_zero]
        exact sq_nonneg _
  rw [FinDist.expect_smul, smul_eq_mul] at hm
  have hT : 0 < (T : ℝ) := by exact_mod_cast ht
  change μ.expect bad ≤ _
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hT
  linarith [hm.trans h]

universe v

omit [InnerProductSpace ℝ E] in
/-- A finite path law exists for every state-dependent opponent and every horizon.
Extend the old sample space by one fresh action, preserving the distribution of
every earlier state and action. The test may depend on both state and draw. -/
theorem exists_sampled_path {A : Type v} [Fintype A] (play : E → FinDist A)
    (g : A → B → E) (opp : ℕ → E → B) (T : ℕ) :
    ∃ (Ω : Type v) (_ : Fintype Ω) (μ : FinDist Ω) (S : ℕ → Ω → E) (X : ℕ → Ω → A),
      (∀ ω, S 0 ω = 0) ∧
      (∀ n < T, ∀ ω, S (n + 1) ω = S n ω + g (X n ω) (opp n (S n ω))) ∧
      ∀ n < T, ∀ f : E → A → ℝ, μ.expect (fun ω ↦ f (S n ω) (X n ω)) =
        μ.expect (fun ω ↦ (play (S n ω)).expect (f (S n ω))) := by
  classical
  induction T with
  | zero =>
    exact ⟨A, inferInstance, play 0, fun _ _ ↦ 0, fun _ a ↦ a, fun _ ↦ rfl,
      fun _ hn ↦ (Nat.not_lt_zero _ hn).elim, fun _ hn ↦ (Nat.not_lt_zero _ hn).elim⟩
  | succ T ih =>
    obtain ⟨Ω, inst, μ, S, X, h0, hstep, hdraw⟩ := ih
    let ν := μ.finMixture fun ω ↦ (play (S T ω)).map (Prod.mk ω)
    let Y : ℕ → Ω × A → A := fun n z ↦ if n = T then z.2 else X n z.1
    let U : ℕ → Ω × A → E := fun n z ↦ if n = T + 1 then
      S T z.1 + g z.2 (opp T (S T z.1)) else S n z.1
    have old (f : Ω → ℝ) : ν.expect (fun z ↦ f z.1) = μ.expect f := by
      simp only [ν, FinDist.expect_finMixture, FinDist.expect_map, Function.comp_def,
        FinDist.expect_const]
    refine ⟨Ω × A, inferInstance, ν, U, Y, ?_, ?_, ?_⟩
    · simp [U, h0]
    · intro n hn z
      rcases (Nat.le_of_lt_succ hn).eq_or_lt with rfl | hlt
      · simp [U, Y]
      · simpa [U, Y, hlt.ne, show n ≠ T + 1 by omega] using hstep n hlt z.1
    · intro n hn f
      rcases (Nat.le_of_lt_succ hn).eq_or_lt with rfl | hlt
      · simp only [U, Y, show n ≠ n + 1 by omega, ite_false, ite_true]
        rw [old (fun ω ↦ (play (S n ω)).expect (f (S n ω)))]
        simp only [ν, FinDist.expect_finMixture, FinDist.expect_map, Function.comp_def]
      · simp only [U, Y, hlt.ne, show n ≠ T + 1 by omega, ite_false]
        rw [old (fun ω ↦ f (S n ω) (X n ω)),
          old (fun ω ↦ (play (S n ω)).expect (f (S n ω)))]
        exact hdraw n hlt f

end MathEconLib.GameTheory.Approachability
