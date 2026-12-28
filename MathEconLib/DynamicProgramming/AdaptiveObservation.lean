/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Sequential surveys and audits

At most n more tests can be bought. The state can record the full history,
including a residual budget. The menu enforces affordability, and the transition
updates that budget. A test fee enters net payoff once, before the response.
The stopping payoff can be the value of the best currently available policy.

Backward induction follows Bellman, *Dynamic Programming* (1957). The survey
application isolates the option to order further tests after a response.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.AdaptiveObservation

open MathEconLib.Probability

variable {S A R : Type*} [Fintype R]
  (stop : S → ℝ) (menu : S → Finset A) (fee : S → A → ℝ)
  (law : S → A → FinDist R) (next : S → A → R → S)

/-- Attainable expected net payoffs. One test must be chosen before its response,
but subsequent choices can depend on the realized response. -/
def payoffs : ℕ → S → Set ℝ
  | 0, s => {stop s}
  | n + 1, s => {v | v = stop s ∨ ∃ a ∈ menu s, ∃ f : R → ℝ,
      (∀ r, f r ∈ payoffs n (next s a r)) ∧ (law s a).expect f - fee s a = v}

local notation "P" => payoffs stop menu fee law next

/-- Given attained continuation values, the attainable frontier is the best of
stopping and the individual expected test values net of fees. -/
theorem step {n : ℕ} {V : S → ℝ} (h : ∀ t, IsGreatest (P n t) (V t)) (s : S) (v : ℝ) :
    IsGreatest (P (n + 1) s) v ↔
      IsGreatest (insert (stop s) ((fun a ↦ (law s a).expect (V ∘ next s a) - fee s a) ''
        (↑(menu s) : Set A))) v := by
  let score := fun a ↦ (law s a).expect (V ∘ next s a) - fee s a
  have sub : insert (stop s) (score '' (↑(menu s) : Set A)) ⊆ P (n + 1) s := by
    rintro _ (rfl | ⟨a, ha, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a, ha, V ∘ next s a, fun r ↦ (h _).1, rfl⟩
  have bound : ∀ x ∈ P (n + 1) s, ∃ y ∈ insert (stop s) (score '' (↑(menu s) : Set A)),
      x ≤ y := by
    rintro _ (rfl | ⟨a, ha, f, hf, rfl⟩)
    · exact ⟨_, Or.inl rfl, le_rfl⟩
    · exact ⟨score a, Or.inr ⟨a, ha, rfl⟩, sub_le_sub
        ((law s a).expect_mono f (V ∘ next s a) fun r ↦ (h _).2 (hf r)) le_rfl⟩
  constructor
  · intro hv
    obtain ⟨y, hy, he⟩ := bound v hv.1
    exact ⟨(le_antisymm he (hv.2 (sub hy))).symm ▸ hy, fun _ hx ↦ hv.2 (sub hx)⟩
  · intro hv
    refine ⟨sub hv.1, ?_⟩
    intro x hx
    obtain ⟨y, hy, he⟩ := bound x hx
    exact he.trans (hv.2 hy)

/-- Every finite horizon admits an optimal contingent plan, even at empty menus. -/
theorem attain (n : ℕ) (s : S) : ∃ v, IsGreatest (P n s) v := by
  classical
  induction n generalizing s with
  | zero => exact ⟨stop s, by simp [payoffs, IsGreatest, upperBounds]⟩
  | succ n ih =>
    choose V h using ih
    let score := fun a ↦ (law s a).expect (V ∘ next s a) - fee s a
    let m := insert (stop s) ((menu s).image score)
    obtain ⟨v, hv, hu⟩ := m.exists_max_image id (Finset.insert_nonempty _ _)
    refine ⟨v, (step stop menu fee law next h s v).mpr ?_⟩
    have he : (↑m : Set ℝ) = insert (stop s) (score '' (↑(menu s) : Set A)) := by
      simp [m]
    rw [← he]
    exact ⟨hv, fun x hx ↦ hu x hx⟩

/-- Stop exactly when no test earns more than its fee, counting the option to
order further tests. Equality permits both decisions. -/
theorem stop_iff {n : ℕ} {V : S → ℝ} (h : ∀ t, IsGreatest (P n t) (V t)) (s : S) :
    IsGreatest (P (n + 1) s) (stop s) ↔
      ∀ a ∈ menu s, (law s a).expect (V ∘ next s a) - stop s ≤ fee s a := by
  rw [step stop menu fee law next h]
  constructor
  · intro hv a ha
    have he : (law s a).expect (V ∘ next s a) - fee s a ≤ stop s :=
      hv.2 (Or.inr ⟨a, ha, rfl⟩)
    linarith
  · intro hb
    refine ⟨Or.inl rfl, ?_⟩
    rintro _ (rfl | ⟨a, ha, rfl⟩)
    · exact le_rfl
    · dsimp only
      linarith only [hb a ha]

/-- A longer horizon preserves every feasible plan, since stopping is optional. -/
theorem horizon_subset (n : ℕ) (s : S) : P n s ⊆ P (n + 1) s := by
  induction n generalizing s with
  | zero =>
    intro v hv
    exact Or.inl (show v = stop s from hv)
  | succ n ih =>
    rintro v (he | ⟨a, ha, f, hf, he⟩)
    · exact Or.inl he
    · exact Or.inr ⟨a, ha, f, fun r ↦ ih _ (hf r), he⟩

/-- Any attained downstream value weakly dominates immediate action. -/
theorem stop_le {n : ℕ} {V : S → ℝ} (h : ∀ t, IsGreatest (P n t) (V t)) (s : S) :
    stop s ≤ V s := by
  apply (h s).2
  cases n with
  | zero => exact rfl
  | succ => exact Or.inl rfl

/-- The maximum fee for a first observation splits into its one-step value
and the expected value of retaining future tests. -/
theorem fee_split (V : S → ℝ) (s : S) (a : A) :
    (law s a).expect (V ∘ next s a) - stop s =
      ((law s a).expect (stop ∘ next s a) - stop s) +
      (law s a).expect (fun r ↦ V (next s a r) - stop (next s a r)) := by
  rw [FinDist.expect_sub]
  simp only [Function.comp_def]
  linarith

/-- Further tests strictly raise willingness to pay for the first observation
exactly when some positive-probability response makes stopping suboptimal. -/
theorem strict_premium_iff {n : ℕ} {V : S → ℝ} (h : ∀ t, IsGreatest (P n t) (V t))
    (s : S) (a : A) :
    (law s a).expect (stop ∘ next s a) - stop s <
      (law s a).expect (V ∘ next s a) - stop s ↔
    ∃ r, 0 < (law s a).pmf r ∧ stop (next s a r) < V (next s a r) := by
  rw [fee_split stop law next V s a, lt_add_iff_pos_right, FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  have hv := stop_le stop menu fee law next h
  constructor
  · intro hp
    by_contra! hn
    apply hp.not_ge
    apply Finset.sum_nonpos
    intro r _
    rcases ((law s a).nonneg r).eq_or_lt with he | he
    · rw [← he, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.mpr (hn r he))
  · rintro ⟨r, hp, hg⟩
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg ((law s a).nonneg i) (sub_nonneg.mpr (hv _)))
      ⟨r, Finset.mem_univ _, mul_pos hp (sub_pos.mpr hg)⟩

/-- A one-step rule stops too early exactly when all immediate tests fail its
strict hurdle but at least one clears that hurdle with future decisions. -/
theorem premature_stop_iff {n : ℕ} {V : S → ℝ} (h : ∀ t, IsGreatest (P n t) (V t))
    (s : S) :
    (IsGreatest (P 1 s) (stop s) ∧ ¬ IsGreatest (P (n + 1) s) (stop s)) ↔
      (∀ a ∈ menu s, (law s a).expect (stop ∘ next s a) - stop s ≤ fee s a) ∧
      ∃ a ∈ menu s, fee s a < (law s a).expect (V ∘ next s a) - stop s := by
  have hz : ∀ t, IsGreatest (P 0 t) (stop t) := by
    intro t
    simp [payoffs, IsGreatest, upperBounds]
  rw [stop_iff stop menu fee law next hz, stop_iff stop menu fee law next h]
  simp only [not_forall, not_le, exists_prop]

end MathEconLib.DynamicProgramming.AdaptiveObservation
