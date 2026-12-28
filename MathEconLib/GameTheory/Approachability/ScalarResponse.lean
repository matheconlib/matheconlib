/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Minimax
import MathEconLib.Probability.FinDist.Map

/-!
# Scalar responses in finite games

If the learner can keep a scalar expected payoff at most a threshold against every mixed
opponent move, one mixed learner action keeps the same bound against every pure opponent move.
-/

@[expose] public section

open MathEconLib.Probability
open scoped BigOperators

namespace MathEconLib.GameTheory.Approachability

/-- If each mixed opponent action admits a learner reply with expected payoff at most `c`,
one mixed learner reply has expected payoff at most `c` against every pure opponent action. -/
theorem exists_scalar_response {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (u : A → B → ℝ) (c : ℝ)
    (h : ∀ q : FinDist B, ∃ p : FinDist A, p.expect (fun a ↦ q.expect (u a)) ≤ c) :
    ∃ p : FinDist A, ∀ b : B, p.expect (fun a ↦ u a b) ≤ c := by
  classical
  obtain ⟨p₀, _⟩ := h FinDist.uniform
  obtain ⟨a₀, _⟩ := p₀.exists_pmf_pos
  let b₀ : B := Classical.choice ‹Nonempty B›
  let : ∀ _ : Fin 2, Fintype (A × B) := fun _ ↦ inferInstance
  -- Player 0 chooses the opponent coordinate and player 1 chooses the learner coordinate.
  let G : StrategicGame (Fin 2) (fun _ ↦ A × B) ℝ :=
    ⟨fun _ actions ↦ u (actions 1).1 (actions 0).2⟩
  have payoff (σ : StrategicGame.FiniteMixedStrategy (fun _ : Fin 2 ↦ A × B)) :
      G.finiteExpectedPayoff 0 σ =
        (σ 1).expect (fun x ↦ (σ 0).expect (fun y ↦ u x.1 y.2)) := by
    rw [StrategicGame.finiteExpectedPayoff_eq_sum]
    simp only [Fin.prod_univ_two, smul_eq_mul]
    rw [← (finTwoArrowEquiv (A × B)).symm.sum_comp]
    change (∑ xy : (A × B) × (A × B),
      (σ 0).pmf xy.1 * (σ 1).pmf xy.2 * u xy.2.1 xy.1.2) = _
    rw [Fintype.sum_prod_type, Finset.sum_comm, FinDist.expect_eq_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [smul_eq_mul]
    exact (mul_assoc _ _ _).trans (mul_left_comm _ _ _)
  obtain ⟨σ, hmax, hmin⟩ :=
    @StrategicGame.exists_saddlePoint_finiteExpectedPayoff
      (fun _ ↦ A × B) inferInstance (fun _ ↦ ⟨(a₀, b₀)⟩) G
  obtain ⟨p, hp⟩ := h ((σ 0).map Prod.snd)
  have hσ : G.finiteExpectedPayoff 0 σ ≤ c := by
    refine (hmin (p.map (fun a ↦ (a, b₀)))).trans ?_
    simpa only [payoff, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      FinDist.expect_map, Function.comp_def] using hp
  refine ⟨(σ 1).map Prod.fst, fun b ↦ ?_⟩
  have hb := (hmax (FinDist.pure (a₀, b))).trans hσ
  simpa only [payoff, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    FinDist.expect_pure, FinDist.expect_map, Function.comp_def] using hb

end MathEconLib.GameTheory.Approachability
