/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanOperator
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

/-!
# State-dependent discounting and eventual contraction (finite core)

Finite-state core of Stachurski–Zhang, *Dynamic Programming with
State-Dependent Discounting* (Journal of Economic Theory, 2021). The
discount factor is a function `β : S → ℝ≥0` of the current state and may
exceed `1`; the classical hypothesis `β < 1` is replaced by *eventual
discounting*: for some horizon `n`, the worst-case expected discount
product over `n` periods is uniformly below `1`.

## Definition-match audit against the existing kernel

* Existing `FiniteMarkovDecisionProblem` has a **scalar** discount
  `β : ℝ≥0` (see `objective`, `bellman_contractingWith`) and an
  **action-dependent** transition kernel `transitionProb s a s'`.
  Stachurski–Zhang instead have an exogenous Markov state `z` driving
  `β(z)`, with transition `Q(z, ·)` independent of the action; their
  spectral condition is `ρ(diag β Q) < 1` for that single exogenous
  matrix (Proposition 4.1: equivalent to eventual discounting).
* Transplanting `ρ(diag β Q) < 1` for one fixed policy into the
  action-dependent kernel is **invalid**: another action may keep the
  process in a high-`β` state forever. The correct finite analogue is
  uniformity over action sequences, which is exactly the recursively
  defined bound `discountBound` below:
  `B₀ = 1`, `Bₙ₊₁(s) = β(s) · maxₐ Σₛ' Q(s,a,s') Bₙ(s')`, i.e.
  `Bₙ(s) = sup` over action sequences of `E_s[∏_{i<n} β(sᵢ)]`.
  When transitions are action-independent (the exogenous case),
  `Bₙ` collapses to the single-policy bound, whose value is the row
  sum of `(diag β Q)ⁿ` (`policyDiscountBound_eq_rowSum`); eventual
  discounting is then `max` row sum `< 1` for some `n`, the finite
  form of the spectral condition. The converse spectral implication
  `ρ(diag β Q) < 1 ⇒` eventual discounting (Gelfand/Perron–Frobenius)
  is **not** formalized here; it is the named residual gap.
* Equality is unpaid: `β ≡ 1` gives `Bₙ ≡ 1` for every `n`
  (`discountBound_eq_one_of_eq_one`), matching `ρ = 1` being excluded.
  And `β(s) > 1` is genuinely allowed: `B₁(s) = β(s)`
  (`discountBound_one`), so one-step contraction can fail while
  eventual discounting holds (checker example: `β = (2, 0)` with a
  swapping kernel has `B₂ = 0`; see
  `scripts/state_dependent_discount_check.py`).

## Main results

* `abs_iterate_bellmanSD_sub_le`: `|Tⁿv − Tⁿw|(s) ≤ Bₙ(s) ‖v − w‖`.
* `contractingWith_iterate_of_eventualDiscounting`: eventual
  discounting makes some iterate `Tⁿ` a contraction (eventual
  contraction), with no one-step contraction assumed.
* `existsUnique_fixedPoint_of_eventualDiscounting`: hence `T` itself
  has a unique fixed point, and block value iteration converges
  (`tendsto_iterate_block_of_eventualDiscounting`).
* `eventualDiscounting_of_forall_le`: the classical scalar theory is
  recovered at horizon `1` when `β ≤ β₀ < 1` pointwise.

Optimal-policy existence and Howard policy iteration under eventual
discounting (Stachurski–Zhang Theorem 2.1) are not claimed here.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming

open NNReal

namespace FiniteMarkovDecisionProblem

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)

/-- Objective with a state-dependent discount factor `β s`, which may
exceed `1`. -/
def objectiveSD (β : S → ℝ≥0) (v : S → ℝ) (s : S) (a : A) : ℝ :=
  D.reward s a + (β s : ℝ) * D.expectedContinuation v s a

/-- The Bellman operator with state-dependent discounting. -/
def bellmanSD (β : S → ℝ≥0) (v : S → ℝ) : S → ℝ :=
  fun s => (D.feasible s).sup' (D.feasible_nonempty s) (D.objectiveSD β v s)

theorem objectiveSD_le_bellmanSD (β : S → ℝ≥0) (v : S → ℝ) (s : S)
    {a : A} (ha : a ∈ D.feasible s) :
    D.objectiveSD β v s a ≤ D.bellmanSD β v s :=
  Finset.le_sup' _ ha

theorem exists_bellmanSD_eq (β : S → ℝ≥0) (v : S → ℝ) (s : S) :
    ∃ a ∈ D.feasible s, D.bellmanSD β v s = D.objectiveSD β v s a := by
  obtain ⟨a, ha, heq⟩ :=
    Finset.exists_mem_eq_sup' (D.feasible_nonempty s) (D.objectiveSD β v s)
  exact ⟨a, ha, heq⟩

/-- Worst-case expected discount product over `n` periods, uniform over
action sequences: `B₀ = 1`,
`Bₙ₊₁(s) = β(s) · maxₐ Σₛ' Q(s,a,s') Bₙ(s')`. In the exogenous
(action-independent) case this is `E_s[∏_{i<n} β(sᵢ)]`. -/
def discountBound (β : S → ℝ≥0) : ℕ → S → ℝ
  | 0, _ => 1
  | n + 1, s =>
      (β s : ℝ) * (D.feasible s).sup' (D.feasible_nonempty s)
        (fun a => ∑ s', D.transitionProb s a s' * discountBound β n s')

theorem discountBound_zero (β : S → ℝ≥0) (s : S) :
    D.discountBound β 0 s = 1 := rfl

theorem discountBound_succ (β : S → ℝ≥0) (n : ℕ) (s : S) :
    D.discountBound β (n + 1) s =
      (β s : ℝ) * (D.feasible s).sup' (D.feasible_nonempty s)
        (fun a => ∑ s', D.transitionProb s a s' * D.discountBound β n s') :=
  rfl

theorem discountBound_nonneg (β : S → ℝ≥0) (n : ℕ) (s : S) :
    0 ≤ D.discountBound β n s := by
  induction n generalizing s with
  | zero => simp [discountBound_zero]
  | succ n ih =>
      rw [discountBound_succ]
      refine mul_nonneg (β s).coe_nonneg ?_
      obtain ⟨a, ha⟩ := D.feasible_nonempty s
      refine le_trans ?_ (Finset.le_sup' _ ha)
      exact Finset.sum_nonneg fun s' _ =>
        mul_nonneg (D.transitionProb_nonneg s a s') (ih s')

/-- One-step bound is exactly `β s`: state-dependent discount above `1`
destroys one-step contraction, so eventual contraction is a genuine
weakening, not a reformulation. -/
theorem discountBound_one (β : S → ℝ≥0) (s : S) :
    D.discountBound β 1 s = (β s : ℝ) := by
  rw [discountBound_succ]
  have hconst : ∀ a ∈ D.feasible s,
      (∑ s', D.transitionProb s a s' * D.discountBound β 0 s') = 1 := by
    intro a _
    simp [discountBound_zero, D.transitionProb_sum s a]
  obtain ⟨a, ha, heq⟩ :=
    Finset.exists_mem_eq_sup' (D.feasible_nonempty s)
      (fun a => ∑ s', D.transitionProb s a s' * D.discountBound β 0 s')
  rw [heq, hconst a ha, mul_one]

/-- Equality boundary: `β ≡ 1` never eventually discounts. The strict
inequality in eventual discounting (equivalently `ρ < 1`, not `≤ 1`)
is essential. -/
theorem discountBound_eq_one_of_eq_one (n : ℕ) (s : S) :
    D.discountBound (fun _ => 1) n s = 1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      rw [discountBound_succ]
      have hconst : ∀ a ∈ D.feasible s,
          (∑ s', D.transitionProb s a s' *
            D.discountBound (fun _ => 1) n s') = 1 := by
        intro a _
        simp [ih, D.transitionProb_sum s a]
      obtain ⟨a, ha, heq⟩ :=
        Finset.exists_mem_eq_sup' (D.feasible_nonempty s)
          (fun a => ∑ s', D.transitionProb s a s' *
            D.discountBound (fun _ => 1) n s')
      rw [heq, hconst a ha]
      simp

/-- Eventual discounting: some horizon `n` has worst-case expected
discount product uniformly below `1`. -/
def EventualDiscounting (β : S → ℝ≥0) : Prop :=
  ∃ n : ℕ, ∃ κ : ℝ≥0, κ < 1 ∧ ∀ s, D.discountBound β n s ≤ (κ : ℝ)

/-- The classical scalar hypothesis is recovered at horizon one. -/
theorem eventualDiscounting_of_forall_le {β : S → ℝ≥0} {β₀ : ℝ≥0}
    (hβ₀ : β₀ < 1) (hβ : ∀ s, β s ≤ β₀) :
    D.EventualDiscounting β := by
  refine ⟨1, β₀, hβ₀, fun s => ?_⟩
  rw [discountBound_one]
  exact_mod_cast hβ s

/-! ### Eventual contraction -/

private theorem bellmanSD_sub_le (β : S → ℝ≥0) (v w : S → ℝ) (s : S) :
    D.bellmanSD β v s - D.bellmanSD β w s ≤
      (β s : ℝ) * (D.feasible s).sup' (D.feasible_nonempty s)
        (fun a => ∑ s', D.transitionProb s a s' * |v s' - w s'|) := by
  obtain ⟨a, ha, heq⟩ := D.exists_bellmanSD_eq β v s
  have hw := D.objectiveSD_le_bellmanSD β w s ha
  have hdiff : D.objectiveSD β v s a - D.objectiveSD β w s a =
      (β s : ℝ) * ∑ s', D.transitionProb s a s' * (v s' - w s') := by
    calc D.objectiveSD β v s a - D.objectiveSD β w s a
        = (β s : ℝ) * (D.expectedContinuation v s a -
            D.expectedContinuation w s a) := by
          unfold objectiveSD; ring
      _ = (β s : ℝ) * ∑ s', D.transitionProb s a s' * (v s' - w s') := by
          congr 1
          unfold expectedContinuation
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s' _ => by ring
  have hle : (β s : ℝ) * ∑ s', D.transitionProb s a s' * (v s' - w s') ≤
      (β s : ℝ) * (D.feasible s).sup' (D.feasible_nonempty s)
        (fun a => ∑ s', D.transitionProb s a s' * |v s' - w s'|) := by
    refine mul_le_mul_of_nonneg_left ?_ (β s).coe_nonneg
    refine le_trans ?_ (Finset.le_sup' _ ha)
    refine Finset.sum_le_sum fun s' _ => ?_
    exact mul_le_mul_of_nonneg_left (le_abs_self _)
      (D.transitionProb_nonneg s a s')
  rw [heq]
  linarith

theorem abs_bellmanSD_sub_le (β : S → ℝ≥0) (v w : S → ℝ) (s : S) :
    |D.bellmanSD β v s - D.bellmanSD β w s| ≤
      (β s : ℝ) * (D.feasible s).sup' (D.feasible_nonempty s)
        (fun a => ∑ s', D.transitionProb s a s' * |v s' - w s'|) := by
  rw [abs_le]
  constructor
  · have h := D.bellmanSD_sub_le β w v s
    have hsup : (D.feasible s).sup' (D.feasible_nonempty s)
          (fun a => ∑ s', D.transitionProb s a s' * |w s' - v s'|) =
        (D.feasible s).sup' (D.feasible_nonempty s)
          (fun a => ∑ s', D.transitionProb s a s' * |v s' - w s'|) := by
      congr 1
      funext a
      exact Finset.sum_congr rfl fun s' _ => by rw [abs_sub_comm]
    rw [hsup] at h
    linarith
  · exact D.bellmanSD_sub_le β v w s

/-- Weighted Lipschitz bound for iterates: the `n`-step Lipschitz
factor at `s` is the worst-case expected discount product `Bₙ(s)`. -/
theorem abs_iterate_bellmanSD_sub_le (β : S → ℝ≥0) (n : ℕ)
    (v w : S → ℝ) (s : S) :
    |(D.bellmanSD β)^[n] v s - (D.bellmanSD β)^[n] w s| ≤
      D.discountBound β n s * ‖v - w‖ := by
  induction n generalizing s with
  | zero =>
      simp only [Function.iterate_zero, id_eq, discountBound_zero, one_mul]
      have h := norm_le_pi_norm (v - w) s
      change ‖v s - w s‖ ≤ ‖v - w‖ at h
      rwa [Real.norm_eq_abs] at h
  | succ n ih =>
      have hstep : (D.bellmanSD β)^[n + 1] v =
          D.bellmanSD β ((D.bellmanSD β)^[n] v) :=
        Function.iterate_succ_apply' _ _ _
      have hstep' : (D.bellmanSD β)^[n + 1] w =
          D.bellmanSD β ((D.bellmanSD β)^[n] w) :=
        Function.iterate_succ_apply' _ _ _
      rw [hstep, hstep', discountBound_succ]
      refine (D.abs_bellmanSD_sub_le β _ _ s).trans ?_
      have hsup : (D.feasible s).sup' (D.feasible_nonempty s)
            (fun a => ∑ s', D.transitionProb s a s' *
              |(D.bellmanSD β)^[n] v s' - (D.bellmanSD β)^[n] w s'|) ≤
          ((D.feasible s).sup' (D.feasible_nonempty s)
            (fun a => ∑ s', D.transitionProb s a s' *
              D.discountBound β n s')) * ‖v - w‖ := by
        rw [Finset.sup'_le_iff]
        intro a ha
        have hsum : (∑ s', D.transitionProb s a s' *
              |(D.bellmanSD β)^[n] v s' - (D.bellmanSD β)^[n] w s'|) ≤
            (∑ s', D.transitionProb s a s' * D.discountBound β n s') *
              ‖v - w‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun s' _ => ?_
          calc D.transitionProb s a s' *
                |(D.bellmanSD β)^[n] v s' - (D.bellmanSD β)^[n] w s'|
              ≤ D.transitionProb s a s' *
                  (D.discountBound β n s' * ‖v - w‖) :=
                mul_le_mul_of_nonneg_left (ih s')
                  (D.transitionProb_nonneg s a s')
            _ = D.transitionProb s a s' * D.discountBound β n s' *
                  ‖v - w‖ := by ring
        exact hsum.trans (mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun a => ∑ s', D.transitionProb s a s' *
            D.discountBound β n s') ha) (norm_nonneg _))
      calc (β s : ℝ) * (D.feasible s).sup' (D.feasible_nonempty s)
            (fun a => ∑ s', D.transitionProb s a s' *
              |(D.bellmanSD β)^[n] v s' - (D.bellmanSD β)^[n] w s'|)
          ≤ (β s : ℝ) * (((D.feasible s).sup' (D.feasible_nonempty s)
              (fun a => ∑ s', D.transitionProb s a s' *
                D.discountBound β n s')) * ‖v - w‖) :=
            mul_le_mul_of_nonneg_left hsup (β s).coe_nonneg
        _ = (β s : ℝ) * (D.feasible s).sup' (D.feasible_nonempty s)
              (fun a => ∑ s', D.transitionProb s a s' *
                D.discountBound β n s') * ‖v - w‖ := by ring

/-- Eventual discounting implies eventual contraction: some iterate of
the Bellman operator is a contraction, even if `β s > 1` somewhere and
the operator itself is not. -/
theorem contractingWith_iterate_of_eventualDiscounting {β : S → ℝ≥0}
    (h : D.EventualDiscounting β) :
    ∃ n : ℕ, ∃ κ : ℝ≥0, κ < 1 ∧
      ContractingWith κ ((D.bellmanSD β)^[n]) := by
  obtain ⟨n, κ, hκ, hB⟩ := h
  refine ⟨n, κ, hκ, ⟨hκ, LipschitzWith.of_dist_le_mul fun v w => ?_⟩⟩
  rw [dist_eq_norm, dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg
    (mul_nonneg κ.coe_nonneg (norm_nonneg _))]
  intro s
  change ‖(D.bellmanSD β)^[n] v s - (D.bellmanSD β)^[n] w s‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (D.abs_iterate_bellmanSD_sub_le β n v w s).trans
    (mul_le_mul_of_nonneg_right (hB s) (norm_nonneg _))

/-- Under eventual discounting the state-dependent Bellman operator has
a unique fixed point: the fixed point of the contracting iterate is
fixed by the operator itself, and every operator fixed point is fixed
by the iterate. -/
theorem existsUnique_fixedPoint_of_eventualDiscounting {β : S → ℝ≥0}
    (h : D.EventualDiscounting β) :
    ∃! v : S → ℝ, D.bellmanSD β v = v := by
  obtain ⟨n, κ, _hκ, hcontr⟩ :=
    D.contractingWith_iterate_of_eventualDiscounting h
  set vstar := ContractingWith.fixedPoint ((D.bellmanSD β)^[n]) hcontr
  have hfixn : (D.bellmanSD β)^[n] vstar = vstar :=
    hcontr.fixedPoint_isFixedPt
  have hfix : D.bellmanSD β vstar = vstar := by
    apply hcontr.fixedPoint_unique
    calc (D.bellmanSD β)^[n] (D.bellmanSD β vstar)
        = (D.bellmanSD β)^[n + 1] vstar :=
          (Function.iterate_succ_apply _ _ _).symm
      _ = D.bellmanSD β ((D.bellmanSD β)^[n] vstar) :=
          Function.iterate_succ_apply' _ _ _
      _ = D.bellmanSD β vstar := by rw [hfixn]
  refine ⟨vstar, hfix, fun w hw => ?_⟩
  apply hcontr.fixedPoint_unique
  exact Function.iterate_fixed hw n

/-- Block value iteration converges to the unique fixed point. -/
theorem tendsto_iterate_block_of_eventualDiscounting {β : S → ℝ≥0}
    (h : D.EventualDiscounting β) (v : S → ℝ) :
    ∃ n : ℕ, ∃ vstar : S → ℝ, D.bellmanSD β vstar = vstar ∧
      Filter.Tendsto (fun q : ℕ => ((D.bellmanSD β)^[n])^[q] v)
        Filter.atTop (nhds vstar) := by
  obtain ⟨n, κ, _hκ, hcontr⟩ :=
    D.contractingWith_iterate_of_eventualDiscounting h
  obtain ⟨vstar, hfix, _huniq⟩ :=
    D.existsUnique_fixedPoint_of_eventualDiscounting h
  refine ⟨n, vstar, hfix, ?_⟩
  have hfixn : (D.bellmanSD β)^[n] vstar = vstar :=
    Function.iterate_fixed hfix n
  have hEq : vstar =
      ContractingWith.fixedPoint ((D.bellmanSD β)^[n]) hcontr :=
    hcontr.fixedPoint_unique hfixn
  rw [hEq]
  exact hcontr.tendsto_iterate_fixedPoint v

/-! ### Fixed-policy bound and the spectral matrix

For a fixed policy `π`, the expected discount product is the row sum of
`(diag β Q_π)ⁿ`. In the exogenous case `Q_π = Q` for every `π`, so
eventual discounting is exactly "some power of `diag β Q` has all row
sums `< 1`" — the finite form of `ρ(diag β Q) < 1`. Under
action-dependent transitions the uniform bound dominates each policy
bound, and checking one policy is not enough. -/

/-- Expected discount product under a fixed policy. -/
def policyDiscountBound (π : S → A) (β : S → ℝ≥0) : ℕ → S → ℝ
  | 0, _ => 1
  | n + 1, s =>
      (β s : ℝ) * ∑ s', D.transitionProb s (π s) s' *
        policyDiscountBound π β n s'

theorem policyDiscountBound_zero (π : S → A) (β : S → ℝ≥0) (s : S) :
    D.policyDiscountBound π β 0 s = 1 := rfl

theorem policyDiscountBound_succ (π : S → A) (β : S → ℝ≥0) (n : ℕ)
    (s : S) :
    D.policyDiscountBound π β (n + 1) s =
      (β s : ℝ) * ∑ s', D.transitionProb s (π s) s' *
        D.policyDiscountBound π β n s' := rfl

variable [DecidableEq S]

/-- The discounted transition matrix `diag β Q_π`. -/
def discountMatrix (π : S → A) (β : S → ℝ≥0) : Matrix S S ℝ :=
  fun s s' => (β s : ℝ) * D.transitionProb s (π s) s'

theorem policyDiscountBound_eq_rowSum (π : S → A) (β : S → ℝ≥0)
    (n : ℕ) (s : S) :
    D.policyDiscountBound π β n s =
      ∑ s', (D.discountMatrix π β ^ n) s s' := by
  induction n generalizing s with
  | zero =>
      simp [policyDiscountBound_zero, Matrix.one_apply]
  | succ n ih =>
      have hpow : D.discountMatrix π β ^ (n + 1) =
          D.discountMatrix π β * D.discountMatrix π β ^ n :=
        pow_succ' _ _
      calc D.policyDiscountBound π β (n + 1) s
          = ∑ s', (β s : ℝ) * D.transitionProb s (π s) s' *
              D.policyDiscountBound π β n s' := by
            rw [policyDiscountBound_succ, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s' _ => by ring
        _ = ∑ s', (β s : ℝ) * D.transitionProb s (π s) s' *
              ∑ s'', (D.discountMatrix π β ^ n) s' s'' := by
            exact Finset.sum_congr rfl fun s' _ => by rw [ih s']
        _ = ∑ s'', ∑ s', (β s : ℝ) * D.transitionProb s (π s) s' *
              (D.discountMatrix π β ^ n) s' s'' := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
        _ = ∑ s'', (D.discountMatrix π β ^ (n + 1)) s s'' := by
            refine Finset.sum_congr rfl fun s'' _ => ?_
            rw [hpow, Matrix.mul_apply]
            exact Finset.sum_congr rfl fun s' _ => rfl

omit [DecidableEq S] in
/-- The uniform bound dominates every fixed-policy bound. Hence, with
action-dependent transitions, eventual discounting for one policy does
not imply eventual discounting for the Bellman operator. -/
theorem policyDiscountBound_le_discountBound {π : S → A}
    (hπ : D.IsFeasiblePolicy π) (β : S → ℝ≥0) (n : ℕ) (s : S) :
    D.policyDiscountBound π β n s ≤ D.discountBound β n s := by
  induction n generalizing s with
  | zero => simp [policyDiscountBound_zero, discountBound_zero]
  | succ n ih =>
      rw [policyDiscountBound_succ, discountBound_succ]
      refine mul_le_mul_of_nonneg_left ?_ (β s).coe_nonneg
      refine le_trans ?_ (Finset.le_sup' _ (hπ s))
      exact Finset.sum_le_sum fun s' _ =>
        mul_le_mul_of_nonneg_left (ih s')
          (D.transitionProb_nonneg s (π s) s')

end FiniteMarkovDecisionProblem

end MathEconLib.DynamicProgramming
