/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Game
import Mathlib.Tactic.Linarith

/-!
# An exact finite solution for acyclic payoff interactions

If profit differences depend only on firms at lower levels, simultaneous
responses forget the initial probability profile one level at a time. After
all levels have been reached, the iterate is the unique equilibrium. The
nonzero influence bounds need not be small relative to the positive noise.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  {U : Payoff A} {τ : I → ℝ} {C : I → I → ℝ} {level : I → ℕ}
  (ht : ∀ i, 0 < τ i)
  (hC : ∀ i a b, BoundedDiff (fun x ↦ U i a x - U i b x) (C i))
  (hz : ∀ i j, ¬ level j < level i → C i j = 0)

include ht hC hz in
/-- A firm's response depends only on the probability vectors at lower levels. -/
theorem reply_eq_of_lower_eq {p q : Profile A}
    (hp : ∀ i, Simplex (p i)) (hq : ∀ i, Simplex (q i)) (i : I)
    (he : ∀ j, level j < level i → p j = q j) : reply U τ p i = reply U τ q i := by
  have hb := reply_bound ht hC hp hq i
  have hs : (∑ j, C i j / 2 * gap (p j) (q j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : level j < level i
    · rw [he j hj, gap_eq_zero.mpr rfl, mul_zero]
    · rw [hz i j hj, zero_div, zero_mul]
  rw [hs] at hb
  apply gap_eq_zero.mp
  have hn := gap_nonneg (reply U τ p i) (reply U τ q i)
  nlinarith [ht i]

private theorem iterate_simplex {p : Profile A} (hp : ∀ i, Simplex (p i)) (n : ℕ) :
    ∀ i, Simplex ((reply U τ)^[n] p i) := by
  cases n with
  | zero => exact hp
  | succ n => rw [Function.iterate_succ_apply']; exact reply_simplex U τ _

include ht hC hz in
/-- After n updates, firms below level n have forgotten the simplex seed. -/
theorem reply_iterate_eq_below {p q : Profile A}
    (hp : ∀ i, Simplex (p i)) (hq : ∀ i, Simplex (q i)) (n : ℕ) :
    ∀ i, level i < n → (reply U τ)^[n] p i = (reply U τ)^[n] q i := by
  induction n with
  | zero => intro i hi; exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    intro i hi
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact reply_eq_of_lower_eq ht hC hz (iterate_simplex hp n) (iterate_simplex hq n)
      i fun j hj ↦ ih j (lt_of_lt_of_le hj (Nat.lt_succ_iff.mp hi))

include ht hC hz in
/-- An iterate reaching every dependency level is an exact equilibrium. -/
theorem reply_iterate_fixed {N : ℕ} (hN : ∀ i, level i < N)
    {p : Profile A} (hp : ∀ i, Simplex (p i)) :
    reply U τ ((reply U τ)^[N] p) = (reply U τ)^[N] p := by
  rw [← Function.iterate_succ_apply' (reply U τ) N p, Function.iterate_succ_apply]
  exact funext fun i ↦ reply_iterate_eq_below ht hC hz (reply_simplex U τ p) hp N i (hN i)

include ht hC hz in
/-- The unique equilibrium has the finite formula F^[N] p for any simplex seed p. -/
theorem reply_eq_iff_iterate {N : ℕ} (hN : ∀ i, level i < N)
    {p : Profile A} (hp : ∀ i, Simplex (p i)) (q : Profile A) :
    reply U τ q = q ↔ q = (reply U τ)^[N] p := by
  constructor
  · intro hq
    have hs : ∀ i, Simplex (q i) := by rw [← hq]; exact reply_simplex U τ q
    rw [← Function.iterate_fixed hq N]
    exact funext fun i ↦ reply_iterate_eq_below ht hC hz hs hp N i (hN i)
  · rintro rfl
    exact reply_iterate_fixed ht hC hz hN hp

include ht hC hz in
/-- Acyclic interactions yield exactly one equilibrium, without a contraction bound. -/
theorem existsUnique_reply_of_levels {N : ℕ} (hN : ∀ i, level i < N) :
    ∃! p, reply U τ p = p := by
  let p := reply U τ 0
  exact ⟨(reply U τ)^[N] p, reply_iterate_fixed ht hC hz hN (reply_simplex U τ 0),
    fun q hq ↦ (reply_eq_iff_iterate ht hC hz hN (reply_simplex U τ 0) q).mp hq⟩

end MathEconLib.Examples.Econometrics.QuantalPricing
