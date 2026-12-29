/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import MathEconLib

/-!
# The increasing concave order through the public import

Compile-time pins for `FinDist.IncreasingConcaveLE`, its expected-utility characterization, the
finite hinge decomposition and finite-sum linearity of expectation, reached only through the
public root `MathEconLib`. The two lotteries live on atom types in independent universes.

The regression checks the direction of the order. A fair coin on payoffs `0` and `2` is below the
sure payoff `1`, which has the same mean. The reverse fails at the threshold `1`, where the coin's
expected shortfall is `1/2` and the sure payoff's is `0`. Through the characterization, the
increasing, concave utility `z ↦ min z 1` has expectation `1/2` under the coin and `1` under the
sure payoff.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

universe uα uβ

namespace MathEconLibTest.FinDistIncreasingConcave

/-! ### Pins -/

section Pins

variable {α : Type uα} {β : Type uβ} [Fintype α] [Fintype β]

example {ι : Type*} {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (d : FinDist α) (s : Finset ι) (f : ι → α → V) :
    d.expect (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, d.expect (f i) :=
  FinDist.expect_finset_sum d s f

example (d : FinDist α) (x : α → ℝ) (e : FinDist β) (y : β → ℝ) :
    FinDist.IncreasingConcaveLE d x e y ↔
      ∀ t : ℝ, e.expect (fun b ↦ max (t - y b) 0) ≤ d.expect (fun a ↦ max (t - x a) 0) :=
  Iff.rfl

example {d : FinDist α} {x : α → ℝ} {e : FinDist β} {y : β → ℝ} :
    FinDist.IncreasingConcaveLE d x e y ↔
      ∀ u : ℝ → ℝ, Monotone u → ConcaveOn ℝ Set.univ u →
        d.expect (u ∘ x) ≤ e.expect (u ∘ y) :=
  FinDist.increasingConcaveLE_iff_expect_le

example {d : FinDist α} {x : α → ℝ} {e : FinDist β} {y : β → ℝ}
    (h : FinDist.IncreasingConcaveLE d x e y) : d.expect x ≤ e.expect y :=
  h.expect_le

example {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ) (P : Finset ℝ) (hP : ↑P ⊆ s) :
    ∃ (a c : ℝ) (w : ℝ → ℝ), (∀ k, 0 ≤ w k) ∧
      (∀ z ∈ P, φ z = c + a * z + ∑ k ∈ P, w k * max (k - z) 0) ∧
      (MonotoneOn φ P → 0 ≤ a) ∧ (AntitoneOn φ P → a ≤ 0) :=
  hφ.exists_eq_affine_add_sum_hinge P hP

end Pins

/-! ### A fair coin versus a sure payoff -/

/-- The fair coin pays `2` on `true` and `0` on `false`. -/
def coinPayoff (b : Bool) : ℝ := if b then 2 else 0

/-- Under the uniform law on `Bool`, an expectation averages the two payoffs. -/
lemma expect_uniform_bool (f : Bool → ℝ) :
    (FinDist.uniform : FinDist Bool).expect f = (f true + f false) / 2 := by
  rw [FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.pmf_eq_coe, FinDist.pmf_eq_coe,
    FinDist.uniform_apply, FinDist.uniform_apply, Fintype.card_bool, smul_eq_mul, smul_eq_mul]
  ring

/-- **Direction check.** The fair coin on `0` and `2` is below the sure payoff `1`. -/
theorem coin_le_sure :
    FinDist.IncreasingConcaveLE (FinDist.uniform : FinDist Bool) coinPayoff
      (FinDist.pure ()) (fun _ ↦ 1) := by
  intro t
  rw [FinDist.expect_pure, expect_uniform_bool]
  simp only [coinPayoff, ite_true, Bool.false_eq_true, ite_false, sub_zero]
  refine max_le ?_ (div_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (by norm_num))
  linarith [le_max_left (t - 2) 0, le_max_left t 0]

/-- The reverse fails at the threshold `1`: the coin has expected shortfall `1/2` there, and the
sure payoff has none. -/
theorem not_sure_le_coin :
    ¬ FinDist.IncreasingConcaveLE (FinDist.pure ()) (fun _ ↦ 1)
      (FinDist.uniform : FinDist Bool) coinPayoff := by
  intro h
  have h1 := h 1
  rw [FinDist.expect_pure, expect_uniform_bool] at h1
  norm_num [coinPayoff] at h1

/-- The two lotteries have the same mean, `1`. -/
example : (FinDist.uniform : FinDist Bool).expect coinPayoff = (FinDist.pure ()).expect
    (fun _ ↦ (1 : ℝ)) := by
  rw [expect_uniform_bool, FinDist.expect_pure]
  norm_num [coinPayoff]

/-- **Expected utility.** The increasing, concave utility `z ↦ min z 1` has expectation `1/2`
under the coin and `1` under the sure payoff, consistent with the characterization. -/
example :
    (FinDist.uniform : FinDist Bool).expect ((fun z : ℝ ↦ min z 1) ∘ coinPayoff) = 1 / 2 ∧
      (FinDist.pure ()).expect ((fun z : ℝ ↦ min z 1) ∘ fun _ ↦ (1 : ℝ)) = 1 ∧
      (FinDist.uniform : FinDist Bool).expect ((fun z : ℝ ↦ min z 1) ∘ coinPayoff) ≤
        (FinDist.pure ()).expect ((fun z : ℝ ↦ min z 1) ∘ fun _ ↦ (1 : ℝ)) := by
  refine ⟨?_, ?_, FinDist.increasingConcaveLE_iff_expect_le.mp coin_le_sure _
    (fun _ _ h ↦ min_le_min h le_rfl)
    ((concaveOn_id convex_univ).inf (concaveOn_const 1 convex_univ))⟩
  · rw [expect_uniform_bool]
    norm_num [coinPayoff]
  · rw [FinDist.expect_pure]
    norm_num

end MathEconLibTest.FinDistIncreasingConcave
