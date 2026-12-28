/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.GameTheory.Approachability.Orthant

/-!
# Signed loss regret through orthant approachability

The existential feedback rule chooses round zero too. This example makes no claim
about the explicit positive-part selector with an independently supplied first play.
-/

open MathEconLib.GameTheory.Approachability MathEconLib.Probability

namespace MathEconLibTest.GameTheory.SignedApproachability

variable {A B : Type*} [Fintype A] [Fintype B]

omit [Fintype A] in
/-- Reading one gain coordinate commutes with finite expectation. -/
public lemma coord_expect {D : Type*} [Fintype D] (p : FinDist D)
    (f : D → EuclideanSpace ℝ A) (i : A) :
    p.expect f i = p.expect (fun d ↦ f d i) := by
  change EuclideanSpace.proj i (p.expect f) = _
  simp only [FinDist.expect_eq_sum, map_sum, map_smul]
  rfl

-- Against a mixed opponent, a pure minimizer has no positive expected gain coordinate.
example [Nonempty A] [Nonempty B] (loss : A → B → ℝ) {R : ℝ}
    (g : A → B → EuclideanSpace ℝ A)
    (hg : ∀ a b i, g a b i = loss a b - loss i b) (hr : ∀ a b, ‖g a b‖ ≤ R) :
    ∃ play : EuclideanSpace ℝ A → FinDist A,
      ∀ (b : ℕ → B) (S : ℕ → EuclideanSpace ℝ A), S 0 = 0 →
        (∀ n, S (n + 1) = S n + (play (S n)).expect (fun a ↦ g a (b n))) →
        ∀ (T : ℕ) (i : A),
          (∑ t ∈ Finset.range T, ((play (S t)).expect (fun a ↦ loss a (b t)) - loss i (b t))) ≤
            R * Real.sqrt T := by
  classical
  have reply : ∀ q : FinDist B, ∃ p : FinDist A, ∀ i,
      p.expect (fun a ↦ q.expect (g a)) i ≤ 0 := by
    intro q
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ (fun a ↦ q.expect (loss a))
      Finset.univ_nonempty
    refine ⟨FinDist.pure a, fun i ↦ ?_⟩
    rw [FinDist.expect_pure, coord_expect]
    simp only [hg, FinDist.expect_sub]
    exact sub_nonpos.mpr (ha i (Finset.mem_univ i))
  obtain ⟨play, bound⟩ := exists_orthant_strategy g hr reply
  refine ⟨play, fun b S hzero step T i ↦ ?_⟩
  refine le_of_eq_of_le ?_ (bound b S hzero step T i)
  induction T with
  | zero => simp [hzero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, step, PiLp.add_apply, coord_expect]
    simp only [hg, FinDist.expect_sub, FinDist.expect_const]

end MathEconLibTest.GameTheory.SignedApproachability
