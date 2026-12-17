/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import MathEconLib

/-!
# The increasing concave order through the public import

Compile-time pins for `FinDist.IncreasingConcaveLE`, its expected-utility characterization and the
finite hinge decomposition, reached only through the public root `MathEconLib`. The two lotteries
live on atom types in independent universes. The mixture pin also uses an independent index type.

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

example {ι : Type*} [Fintype ι] (weights : FinDist ι)
    (left : ι → FinDist α) (x : α → ℝ) (right : ι → FinDist β) (y : β → ℝ)
    (h : ∀ i, 0 < weights.pmf i → FinDist.IncreasingConcaveLE (left i) x (right i) y) :
    FinDist.IncreasingConcaveLE (weights.finMixture left) x (weights.finMixture right) y :=
  FinDist.increasingConcaveLE_finMixture weights left x right y h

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
  rcases le_total t 0 with h0 | h0
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right h0]
    norm_num
  rcases le_total t 1 with h1 | h1
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left h0]
    linarith
  rcases le_total t 2 with h2 | h2
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_left h0]
    linarith
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left h0]
    linarith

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

/-- The comparison fails at `false`, where the left lottery pays sure `2` and the right
pays sure `1`. This component has zero mixing weight, so the mixtures are still ordered. -/
example :
    let weights : FinDist Bool := FinDist.pure true
    let left : Bool → FinDist Bool := fun b ↦ if b then FinDist.uniform else FinDist.pure true
    let right : Bool → FinDist Unit := fun _ ↦ FinDist.pure ()
    ¬ FinDist.IncreasingConcaveLE (left false) coinPayoff (right false) (fun _ ↦ 1) ∧
      FinDist.IncreasingConcaveLE (weights.finMixture left) coinPayoff
        (weights.finMixture right) (fun _ ↦ 1) := by
  intro weights left right
  refine ⟨?_, FinDist.increasingConcaveLE_finMixture weights left coinPayoff right (fun _ ↦ 1) ?_⟩
  · intro h
    have hmean := h.expect_le
    norm_num [left, right, coinPayoff, FinDist.expect_pure] at hmean
  · intro b hb
    cases b
    · simp [weights] at hb
    · simpa [left, right] using coin_le_sure

end MathEconLibTest.FinDistIncreasingConcave
