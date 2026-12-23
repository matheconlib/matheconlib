/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import MathEconLibTest.GameTheory.Stochastic.Payoffs

/-!
# A uniform equilibrium payoff

The machine's uniform equilibrium payoff is one in both states. Starting at once loses only the
first reward, which matters little in a long game or to a patient owner. Postponing the start until
the game is over is not an approximate equilibrium.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory MathEconLib.GameTheory.Stochastic

namespace MathEconLibTest.GameTheory.Stochastic

universe u v w

/-! ### Signature pins -/

section Pins

variable {I : Type u} {S : Type v} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type w} [∀ s i, Fintype (A s i)] (G : Game A)

example (E : (ℕ → ℝ) → ℝ) (s : S) (i : I) (σ : Profile A) :
    (G.evaluated E s).payoff i σ = E (G.stream s σ i) := rfl

example (E : (ℕ → ℝ) → ℝ) (v : S → I → ℝ) (ε : ℝ) (σ : Profile A) :
    G.Delivers E v ε σ = ∀ s, (∀ i, |E (G.stream s σ i) - v s i| ≤ ε) ∧
      (G.evaluated E s).nashProblem.IsEquilibriumWith (fun _ x y ↦ x ≤ y + ε) σ := rfl

example (E : (ℕ → ℝ) → ℝ) (v : S → I → ℝ) (ε : ℝ) (σ : Profile A) :
    G.Delivers E v ε σ ↔ ∀ s i, |E (G.stream s σ i) - v s i| ≤ ε ∧
      ∀ τ : Strategy A i, E (G.stream s (Function.update σ i τ) i) ≤ E (G.stream s σ i) + ε :=
  G.delivers_iff E v ε σ

/-- One profile and both cutoffs precede the initial state, the player and the deviation. -/
example (v : S → I → ℝ) : G.IsUniformEquilibriumPayoff v ↔
    ∀ ε : ℝ, 0 < ε → ∃ (σ : Profile A) (N : ℕ) (l₀ : ℝ), 0 < N ∧ 0 < l₀ ∧ l₀ < 1 ∧
      (∀ n ≥ N, ∀ s i, |average (G.stream s σ i) n - v s i| ≤ ε ∧
        ∀ τ : Strategy A i, average (G.stream s (Function.update σ i τ) i) n ≤
          average (G.stream s σ i) n + ε) ∧
      (∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ s i, |discounted (G.stream s σ i) l - v s i| ≤ ε ∧
        ∀ τ : Strategy A i, discounted (G.stream s (Function.update σ i τ) i) l ≤
          discounted (G.stream s σ i) l + ε) := by
  simp only [Game.IsUniformEquilibriumPayoff, Game.delivers_iff]

end Pins

/-! ### The machine -/

theorem stage_mem (σ : Profile Actions) (t : ℕ) (h : History Actions) (s : Bool) :
    0 ≤ machine.stage σ () t h s ∧ machine.stage σ () t h s ≤ 1 := by
  induction t generalizing h s with
  | zero => cases s <;> simp [Game.stage, machine, FinDist.expect_const]
  | succ t ih =>
    refine ⟨FinDist.expect_nonneg _ _ fun a ↦ FinDist.expect_nonneg _ _ fun s' ↦ (ih _ s').1, ?_⟩
    refine (FinDist.expect_mono _ _ (fun _ ↦ 1) fun a ↦ ?_).trans_eq (FinDist.expect_const _ _)
    exact (FinDist.expect_mono _ _ (fun _ ↦ 1) fun s' ↦ (ih _ s').2).trans_eq
      (FinDist.expect_const _ _)

theorem average_le_one (x : ℕ → ℝ) (hx : ∀ t, x t ≤ 1) (n : ℕ) : average x n ≤ 1 := by
  refine div_le_one_of_le₀ ?_ n.cast_nonneg
  simpa using Finset.sum_le_card_nsmul (Finset.range n) x 1 fun t _ ↦ hx t

theorem hasSum_weights {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1) :
    HasSum (fun t : ℕ ↦ l * (1 - l) ^ t) 1 := by
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hl') (sub_lt_self 1 hl)).mul_left l
  rwa [sub_sub_cancel, mul_inv_cancel₀ hl.ne'] at h

theorem discounted_le_one (x : ℕ → ℝ) (hx : ∀ t, 0 ≤ x t ∧ x t ≤ 1) {l : ℝ} (hl : 0 < l)
    (hl' : l ≤ 1) : discounted x l ≤ 1 := by
  have weight (t : ℕ) : 0 ≤ l * (1 - l) ^ t :=
    mul_nonneg hl.le (pow_nonneg (sub_nonneg.mpr hl') t)
  have le (t : ℕ) : l * (1 - l) ^ t * x t ≤ l * (1 - l) ^ t :=
    mul_le_of_le_one_right (weight t) (hx t).2
  have sum := hasSum_weights hl hl'
  exact (Summable.tsum_le_tsum le
    (Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (weight t) (hx t).1) le sum.summable)
    sum.summable).trans_eq sum.tsum_eq

/-- If no strategy earns more than one and `startAt 0` earns at least `1 - ε`, it delivers one. -/
theorem delivers_one {E : (ℕ → ℝ) → ℝ} {ε : ℝ}
    (upper : ∀ s σ, E (machine.stream s σ ()) ≤ 1)
    (lower : ∀ s, 1 - ε ≤ E (machine.stream s (startAt 0) ())) :
    machine.Delivers E (fun _ _ ↦ 1) ε (startAt 0) := by
  rw [Game.delivers_iff]
  rintro s ⟨⟩
  exact ⟨abs_le.mpr ⟨by linarith [lower s], by linarith [upper s (startAt 0), lower s]⟩,
    fun τ ↦ by linarith [upper s (Function.update (startAt 0) () τ), lower s]⟩

theorem average_startAt_zero_ge {n : ℕ} (hn : 0 < n) :
    1 - 1 / (n : ℝ) ≤ average (machine.stream false (startAt 0) ()) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have pos : (0 : ℝ) < m + 1 := by positivity
  simp only [average, stream_startAt, Finset.sum_range_succ', Nat.succ_pos, ite_true,
    lt_irrefl, ite_false, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, add_zero,
    Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  refine le_of_eq ?_
  field_simp
  ring

/-- The owner's uniform equilibrium payoff is one, whether or not the machine is running. -/
theorem machine_uniform : machine.IsUniformEquilibriumPayoff (fun _ _ ↦ 1) := by
  intro ε hε
  have upper (s : Bool) (σ : Profile Actions) (t : ℕ) := stage_mem σ t [] s
  have running : machine.stream true (startAt 0) () = fun _ ↦ 1 :=
    funext fun t ↦ stage_running _ t []
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have posN : (0 : ℝ) < N := (one_div_pos.mpr hε).trans hN
  refine ⟨startAt 0, N, min (1 / 2) ε, by exact_mod_cast posN, by positivity,
    (min_le_left _ _).trans_lt (by norm_num), fun n hn ↦ ?_, fun l hl hle ↦ ?_⟩
  · have le : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have posn : (0 : ℝ) < n := posN.trans_le le
    have small : 1 / (n : ℝ) ≤ ε := (one_div_le posn hε).mpr (hN.le.trans le)
    refine delivers_one (fun s σ ↦ average_le_one _ (fun t ↦ (upper s σ t).2) n) ?_
    rintro (_ | _)
    · linarith [average_startAt_zero_ge (Nat.cast_pos.mp posn)]
    · simp only [running, average, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        div_self posn.ne']
      linarith
  · have le_one : l ≤ 1 := (hle.trans (min_le_left _ _)).trans (by norm_num)
    refine delivers_one (fun s σ ↦ discounted_le_one _ (upper s σ) hl le_one) ?_
    rintro (_ | _)
    · linarith [discounted_startAt_zero hl le_one, hle.trans (min_le_right _ _)]
    · simp only [running, discounted, mul_one, (hasSum_weights hl le_one).tsum_eq]
      linarith

/-- Postponing the start until the last of four stages delivers no target within one half: starting
at once is a deviation that gains three quarters. -/
example (v : Bool → Unit → ℝ) :
    ¬ machine.Delivers (fun x ↦ average x 4) v (1 / 2) (startAt 3) := by
  rw [Game.delivers_iff]
  intro h
  have gain := (h false ()).2 (startAt 0 ())
  have update : Function.update (startAt 3) () (startAt 0 ()) = startAt 0 :=
    funext fun _ ↦ Function.update_self _ _ _
  have late : average (machine.stream false (startAt 3) ()) 4 = 0 := by
    simp only [average, stream_startAt, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [update, average_startAt_zero, late] at gain
  norm_num at gain

end MathEconLibTest.GameTheory.Stochastic
