/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A sharp first exit for symmetric approximate Nash equilibrium

Two players independently choose between actions 0 and 1. Action 0 pays 1 against
itself and `v` against 1; action 1 always pays zero. The initial LP of Algorithm 2
minimizes a bound on all differences `(A x) i - (xᵀ A) j` for a common strategy `x`.
The two terms are player 0's expected payoffs when player 0 or player 1, respectively,
switches to a pure action. The second term is not the payoff of the deviating player 1.

For `0 < v < 1/2`, the unique minimizing strategy puts all mass on action 1. At
target `v` the LP therefore permits an immediate return, even though either player can
gain exactly `v` by switching to 0. The maximum is over all mixed deviations.

## References

Yuanhongde Wang (2026), *Exact Tightness of the Repair-LP Template for Symmetric
Approximate Nash Equilibria*, Theorem 1, “An attained worst case”.
[Preprint](https://doi.org/10.5281/zenodo.24934658).
This ports the two-action argument from `two_cert`, `two_unique` and `two_regret` in
`lean/EndToEnd.lean` at revision `6e60c306dfaf0647733afde87f75d29d8c7c0dbc` of the
[source repository](https://github.com/zianyan233/symmetric-nash-tightness).
The source already proves finite-schedule tightness. Here the target is an input,
not derived from a schedule. We solve the primal constraints directly, without
formalizing the repair iterations, the schedule thresholds or their infimum.

Ashkan Soleymani, Patrick Jaillet and Gabriele Farina (2026), *Breaking the 1/3 Barrier
for Approximate Nash Equilibria in Symmetric Bimatrix Games*, Algorithm 2,
[arXiv:2610.25524v1](https://arxiv.org/abs/2610.25524v1).
-/

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLib.Examples.GameTheory.SymmetricNashFirstExit

variable {v : ℝ} {G : StrategicGame (Fin 2) (fun _ ↦ Fin 2) ℝ}
  (hG : ∀ i s, G.payoff i s = if s i = 0 then (if s (1 - i) = 0 then 1 else v) else 0)

include hG in
private lemma expected (σ : Fin 2 → FinDist (Fin 2)) (i : Fin 2) :
    G.finiteExpectedPayoff i σ = σ i 0 * (σ (1 - i) 0 + σ (1 - i) 1 * v) := by
  rw [StrategicGame.finiteExpectedPayoff_eq_sum, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp,
    Fintype.sum_prod_type]
  fin_cases i <;>
    simp [Fin.sum_univ_two, Fin.prod_univ_two, finTwoArrowEquiv, hG] <;> ring

include hG in
private lemma binding_pair (x : FinDist (Fin 2)) :
    G.finiteExpectedPayoff 0 ![FinDist.pure 0, x] -
      G.finiteExpectedPayoff 0 ![x, FinDist.pure 1] = v + (1 - 2 * v) * x 0 := by
  have hx : x 0 + x 1 = 1 := x.sum_pmf_two
  suffices x 0 + x 1 * v - x 0 * v = v + (1 - 2 * v) * x 0 by
    simpa [expected hG] using this
  rw [show x 1 = 1 - x 0 by linarith]
  ring

include hG in
private lemma gain (i : Fin 2) (y : FinDist (Fin 2)) :
    G.finiteExpectedPayoff i (Function.update (fun _ ↦ FinDist.pure 1) i y) -
      G.finiteExpectedPayoff i (fun _ ↦ FinDist.pure 1) = y 0 * v := by
  fin_cases i <;> simp [expected hG]

/-- Payoffs are normalized and the least feasible LP bound is the target itself.
Every column meeting that bound is pure action 1 and yields exactly the target as each
player's largest deviation gain.
In particular the returned symmetric profile is not an exact mixed Nash equilibrium. -/
public theorem first_exit (v : ℝ) (hv : 0 < v) (hhalf : v < 1 / 2) :
    let G : StrategicGame (Fin 2) (fun _ ↦ Fin 2) ℝ :=
      { payoff i s := if s i = 0 then (if s (1 - i) = 0 then 1 else v) else 0 }
    let feasible := fun (x : FinDist (Fin 2)) (r : ℝ) ↦ ∀ i j : Fin 2,
      G.finiteExpectedPayoff 0 ![FinDist.pure i, x] -
        G.finiteExpectedPayoff 0 ![x, FinDist.pure j] ≤ r
    (∀ i s, G.payoff i s ∈ Set.Icc (0 : ℝ) 1) ∧
    IsLeast {r | ∃ x, feasible x r} v ∧
      ∀ x, feasible x v →
        x = FinDist.pure 1 ∧
        (∀ i, IsGreatest (Set.range fun y : FinDist (Fin 2) ↦
          G.finiteExpectedPayoff i (Function.update (fun _ ↦ x) i y) -
            G.finiteExpectedPayoff i (fun _ ↦ x)) v) ∧
        ¬ G.IsFiniteMixedNash (fun _ ↦ x) := by
  intro G feasible
  have hG : ∀ i s, G.payoff i s = if s i = 0 then (if s (1 - i) = 0 then 1 else v) else 0 :=
    fun _ _ ↦ rfl
  have slope : 0 < 1 - 2 * v := by linarith
  -- The single ordered pair (0, 1) rules out every column with positive mass on 0.
  have lower (x : FinDist (Fin 2)) (r : ℝ) (h : feasible x r) :
      v + (1 - 2 * v) * x 0 ≤ r := (binding_pair hG x).symm.trans_le (h 0 1)
  refine ⟨?_, ⟨⟨FinDist.pure 1, ?_⟩, ?_⟩, ?_⟩
  · intro i s
    rw [hG]
    split_ifs <;> constructor <;> linarith
  · intro i j
    fin_cases i <;> simp [expected hG, hv.le]
  · rintro r ⟨x, hx⟩
    exact (le_add_of_nonneg_right (mul_nonneg slope.le (x.nonneg 0))).trans (lower x r hx)
  · intro x hx
    have hx0 : x 0 = 0 := by
      have hm : (1 - 2 * v) * x 0 ≤ 0 := by linarith [lower x v hx]
      exact le_antisymm (nonpos_of_mul_nonpos_right hm slope) (x.nonneg 0)
    have hx1 : x = FinDist.pure 1 :=
      FinDist.eq_pure_of_pmf_eq_one (by simpa [hx0] using x.sum_pmf_two)
    subst x
    refine ⟨rfl, ?_, ?_⟩
    · intro i
      refine ⟨⟨FinDist.pure 0, by simp [gain hG]⟩, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact (gain hG i y).trans_le (mul_le_of_le_one_left hv.le (y.pmf_le_one 0))
    · intro hn
      have h := (G.isFiniteMixedNash_iff _).mp hn 0 (FinDist.pure 0)
      have hle := sub_nonpos.mpr h
      rw [gain hG] at hle
      exact hv.not_ge (by simpa using hle)

end MathEconLib.Examples.GameTheory.SymmetricNashFirstExit
