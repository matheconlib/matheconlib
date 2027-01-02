/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman

import Mathlib.Tactic.Linarith

/-!
# Recovering prices from discounted action losses

An action loss is the cost of taking the action once and continuing optimally.
Observing a choice only reveals that its loss is zero. A table of numerical losses
is stronger evidence. Throughout, the action menus and transition laws are known.

* `policy_loss_mem_iff` tests an observed stationary choice and possibly incomplete
  loss information using a candidate value table. Use `Set.univ` for missing entries.
* `action_loss_eq_iff` tests exact loss data using equations on feasible pairs.
* `same_action_loss_iff` eliminates the unknown optimal value functions when
  comparing two rewards. The difference must be a discounted potential difference.
* `price_target_iff` tests any linear price target using only exposures and transitions.
  It allows unrestricted price vectors and assumes a compatible reference price.

See [#502](https://github.com/matheconlib/matheconlib/issues/502) on varying rewards
with fixed dynamics. Only the numerical loss results require observing magnitudes.
-/

@[expose] public section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0) (hβ : β < 1)

private theorem value_of_bounds (v : S → ℝ)
    (hu : ∀ s, ∀ a ∈ M.menu s, score M β v s a ≤ v s)
    (he : ∀ s, ∃ a ∈ M.menu s, score M β v s a = v s) :
    valueFunction M β hβ = v := by
  symm
  apply (contracts M β hβ).fixedPoint_unique
  funext s
  obtain ⟨a, ha, h⟩ := attained M β v s
  obtain ⟨b, hb, ht⟩ := he s
  exact le_antisymm (h.trans_le (hu s a ha)) (ht.symm.trans_le (score_le_bellman M β v s hb))

/-- Test an optimal response with additional restrictions on its rivals' losses.
Ties are allowed. For interval observations and linear prices the right hand side
uses only linear equalities and inequalities in prices and continuation values. -/
theorem policy_loss_mem_iff (π : S → A) (ha : ∀ s, π s ∈ M.menu s) (D : S → A → Set ℝ) :
    (let V := valueFunction M β hβ
     policyStep M β π V = V ∧ ∀ s, ∀ a ∈ M.menu s, V s - score M β V s a ∈ D s a) ↔
    ∃ v : S → ℝ, policyStep M β π v = v ∧ ∀ s, ∀ a ∈ M.menu s,
      score M β v s a ≤ v s ∧ v s - score M β v s a ∈ D s a := by
  constructor
  · rintro ⟨hp, hd⟩
    refine ⟨_, hp, fun s a ha' ↦ ⟨?_, hd s a ha'⟩⟩
    simpa only [fixed M β hβ] using score_le_bellman M β (valueFunction M β hβ) s ha'
  · rintro ⟨v, hp, hd⟩
    have he := value_of_bounds M β hβ v (fun s a h ↦ (hd s a h).1)
      (fun s ↦ ⟨π s, ha s, congrFun hp s⟩)
    rw [he]
    exact ⟨hp, fun s a h ↦ (hd s a h).2⟩

/-- Exact data must be nonnegative and have a zero in every menu. After these
checks, a single system of equations characterizes rationalizability. -/
theorem action_loss_eq_iff (d : S → A → ℝ) :
    (∀ s, ∀ a ∈ M.menu s,
      valueFunction M β hβ s - score M β (valueFunction M β hβ) s a = d s a) ↔
    (∀ s, ∀ a ∈ M.menu s, 0 ≤ d s a) ∧ (∀ s, ∃ a ∈ M.menu s, d s a = 0) ∧
    ∃ v : S → ℝ, ∀ s, ∀ a ∈ M.menu s,
      v s - (β : ℝ) * (M.row s a).expect v = M.reward s a + d s a := by
  constructor
  · intro h
    refine ⟨?_, ?_, valueFunction M β hβ, ?_⟩
    · intro s a ha
      rw [← h s a ha]
      apply sub_nonneg.mpr
      simpa only [fixed M β hβ] using score_le_bellman M β (valueFunction M β hβ) s ha
    · intro s
      obtain ⟨a, ha, he⟩ := attained M β (valueFunction M β hβ) s
      refine ⟨a, ha, ?_⟩
      rw [← h s a ha, ← he, fixed, sub_self]
    · intro s a ha
      rw [← h s a ha, score]
      linarith
  · rintro ⟨hn, hz, v, hv⟩
    have h (s : S) (a : A) (ha : a ∈ M.menu s) : v s - score M β v s a = d s a := by
      rw [score]
      linarith only [hv s a ha]
    suffices valueFunction M β hβ = v by rwa [this]
    refine value_of_bounds M β hβ v (fun s a ha ↦ sub_nonneg.mp ((h s a ha).symm ▸ hn s a ha)) ?_
    intro s
    obtain ⟨a, ha, he⟩ := hz s
    exact ⟨a, ha, (sub_eq_zero.mp ((h s a ha).trans he)).symm⟩

/-- Two reward tables yield exactly the same numerical losses on the feasible menus
if and only if their difference can be absorbed into continuation values. -/
theorem same_action_loss_iff (r : S → A → ℝ) :
    let N := { M with reward := r }
    (∀ s, ∀ a ∈ M.menu s,
      valueFunction N β hβ s - score N β (valueFunction N β hβ) s a =
      valueFunction M β hβ s - score M β (valueFunction M β hβ) s a) ↔
    ∃ p : S → ℝ, ∀ s, ∀ a ∈ M.menu s,
      r s a - M.reward s a = p s - (β : ℝ) * (M.row s a).expect p := by
  intro N
  let V := valueFunction M β hβ
  let d := fun s a ↦ V s - score M β V s a
  have hd := (action_loss_eq_iff M β hβ d).mp (fun _ _ _ ↦ rfl)
  change (∀ s, ∀ a ∈ N.menu s, _ = d s a) ↔ _
  rw [action_loss_eq_iff]
  constructor
  · rintro ⟨_, _, v, hv⟩
    refine ⟨fun i ↦ v i - V i, fun s a ha ↦ ?_⟩
    rw [FinDist.expect_sub]
    specialize hv s a ha
    dsimp only [N, d, score] at hv
    linarith
  · rintro ⟨p, hp⟩
    refine ⟨hd.1, hd.2.1, p + V, fun s a ha ↦ ?_⟩
    dsimp only [N, d, score, Pi.add_apply]
    rw [FinDist.expect_add]
    linarith only [hp s a ha]

/-- Each action costs a linear charge `c s a p` at prices `p`. For unrestricted
prices, a linear target is identified from all feasible action losses exactly when
it vanishes on every price change equivalent to a discounted potential difference.
The test on the right is independent of gross rewards and the reference prices. -/
theorem price_target_iff {P T : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup T] [Module ℝ T] (c : S → A → P →ₗ[ℝ] ℝ) (L : P →ₗ[ℝ] T) (p : P) :
    let net := fun q : P ↦ { M with reward := fun s a ↦ M.reward s a - c s a q }
    let V := fun q ↦ valueFunction (net q) β hβ
    let loss := fun q s a ↦ V q s - score (net q) β (V q) s a
    (∀ q, (∀ s, ∀ a ∈ M.menu s, loss q s a = loss p s a) → L q = L p) ↔
    ∀ (x : P) (u : S → ℝ), (∀ s, ∀ a ∈ M.menu s,
      c s a x = u s - (β : ℝ) * (M.row s a).expect u) → L x = 0 := by
  intro net V loss
  have same (q : P) :
      (∀ s, ∀ a ∈ M.menu s, loss q s a = loss p s a) ↔
      ∃ u : S → ℝ, ∀ s, ∀ a ∈ M.menu s,
        c s a (p - q) = u s - (β : ℝ) * (M.row s a).expect u := by
    have h := same_action_loss_iff (net p) β hβ (net q).reward
    simp only [net, sub_sub_sub_cancel_left, map_sub] at h ⊢
    exact h
  constructor
  · intro h x u hu
    have he := h (p - x) ((same _).mpr ⟨u, by rwa [sub_sub_cancel]⟩)
    rw [map_sub, sub_eq_self] at he
    exact he
  · intro h q hq
    obtain ⟨u, hu⟩ := (same q).mp hq
    exact (sub_eq_zero.mp ((map_sub L p q).symm.trans (h _ u hu))).symm

end MathEconLib.DynamicProgramming.StochasticBellman
