/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Probability.FinDist.Expect

/-! # Finite history laws for successive draws

A kernel supplies a distribution for the next draw at each realized history.
The initial history is empty. Each transition appends one draw, with no
independence assumption on the resulting sequence.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

/-- A history of exactly `n` draws, with the most recent draw in the last coordinate. -/
abbrev History (A : Type*) : ℕ → Type _
  | 0 => PUnit
  | n + 1 => History A n × A

namespace History

variable {A : Type*} [Fintype A]

instance instFintype (n : ℕ) : Fintype (History A n) :=
  match n with
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 =>
    letI := instFintype n
    inferInstanceAs (Fintype (History A n × A))

/-- A next-draw distribution for each history. -/
abbrev Kernel (A : Type*) [Fintype A] := ∀ n, History A n → FinDist A

/-- The law of the first `n` draws, multiplying prefix mass by the next-draw mass.
The kernel specifies the transition even at a history of probability zero. -/
noncomputable def law (k : Kernel A) : ∀ n, FinDist (History A n)
  | 0 => by classical exact FinDist.pure PUnit.unit
  | n + 1 => ⟨fun ha ↦ law k n ha.1 * k n ha.1 ha.2,
    fun ha ↦ mul_nonneg ((law k n).nonneg ha.1) ((k n ha.1).nonneg ha.2), by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← pmf_eq_coe, sum_one, mul_one]⟩

/-- Integrating over a new draw and then over its prefix agrees with integration over
the extended history. -/
theorem expect_law_succ {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (k : Kernel A) (n : ℕ) (f : History A (n + 1) → V) :
    (law k (n + 1)).expect f = (law k n).expect (fun h ↦ (k n h).expect (fun a ↦ f (h, a))) := by
  simp only [expect_eq_sum, pmf_eq_coe]
  rw [Fintype.sum_prod_type]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro a _
  change ((law k n) h * k n h a) • f (h, a) = _
  exact mul_smul _ _ _

omit [Fintype A] in
/-- The first `t` draws of a history with at least `t` draws. -/
def takePrefix : ∀ {T t : ℕ}, t ≤ T → History A T → History A t
  | 0, t, ht, h => (Nat.eq_zero_of_le_zero ht).symm ▸ h
  | T + 1, t, ht, h =>
    if hs : t ≤ T then takePrefix hs h.1
    else (show T + 1 = t by omega) ▸ h

omit [Fintype A] in
@[simp] theorem takePrefix_self {T : ℕ} (h : History A T) : takePrefix le_rfl h = h := by
  cases T <;> simp [takePrefix]

omit [Fintype A] in
/-- A prefix ending before the most recent draw ignores that draw. -/
theorem takePrefix_succ {T t : ℕ} (ht : t ≤ T) (h : History A T) (a : A) :
    takePrefix (ht.trans (Nat.le_succ T)) (h, a) = takePrefix ht h := by
  simp only [takePrefix, dite_eq_left ht]

variable {V : Type*} [AddMonoid V]

/-- Sum an increment evaluated at each prefix and its next draw. -/
def cumulative (f : ∀ n, History A n → A → V) : ∀ n, History A n → V
  | 0, _ => 0
  | n + 1, ha => cumulative f n ha.1 + f n ha.1 ha.2

end History
end MathEconLib.Probability.FinDist
