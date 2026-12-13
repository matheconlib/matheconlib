/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.Groves
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine maximizers and weighted Groves transfers

On the unrestricted quasilinear domain every agent's type is a valuation `vᵢ : A → ℝ` of the
outcomes. An outcome rule is an affine maximizer when it always selects a maximizer of the
weighted welfare `Σᵢ kᵢ vᵢ(a) + C(a)` for some nonnegative, nonzero weights `k` and outcome
constants `C`. Ties are allowed: the selection need only be one of the maximizers. Roberts'
theorem says that with finitely many agents and a finite set of at least three outcomes, every onto
rule that is weakly monotone on each agent's slice is of this form. This file sets up the
definitions and the positive-weight converse.

Weighted Groves transfers implement a rule when its maximizing weights are strictly positive and
its offsets are own-report invariant. Agent `i` receives the other agents' weighted welfare plus
one copy of `C`, both divided by `kᵢ`, minus an offset that does not depend on `i`'s own report.
Scaling `i`'s utility by `kᵢ` gives the weighted welfare at `i`'s true type, less `kᵢ` times the
offset, so truthful reporting is dominant. Ties are harmless because all maximizers give the same
weighted welfare. With a zero weight the converse fails: an agent with weight zero does not
influence the welfare comparison, and ties can be broken against that agent's report.

The efficient rules are the affine maximizers with unit weights and no constants, and weighted
Groves transfers with these parameters are the Groves transfers of `MathEconLib.Mechanism.Groves`.

## Main definitions

* `DirectMechanism.Quasilinear.affineWelfare k C v a`: the weighted welfare
  `Σᵢ kᵢ vᵢ(a) + C(a)`.
* `DirectMechanism.Quasilinear.IsAffineMaximizer f`: `f` maximizes some weighted welfare with
  nonnegative, nonzero weights.
* `DirectMechanism.Quasilinear.affineGroves f k C h`: the rule `f` with weighted Groves transfers
  and offsets `h`.

## Main statements

* `DirectMechanism.IsEfficient.isAffineMaximizer`: with at least one agent, an efficient rule on
  the unrestricted domain is an affine maximizer with unit weights and no constants.
* `DirectMechanism.Quasilinear.mul_utility_affineGroves`: scaling agent `i`'s utility under
  weighted Groves transfers by `kᵢ` gives the weighted welfare at `i`'s true type, less `kᵢ` times
  the offset.
* `DirectMechanism.Quasilinear.isDSIC_affineGroves`: weighted Groves transfers implement a rule
  when its maximizing weights are strictly positive and its offsets are own-report invariant.
* `DirectMechanism.Quasilinear.affineGroves_one_zero`: with unit weights and no constants,
  weighted Groves transfers are Groves transfers.

## References

* Kevin Roberts (1979), *The characterization of implementable choice rules*, in J.-J. Laffont
  (ed.), *Aggregation and Revelation of Preferences*, North-Holland, 321–348.
* Ron Lavi, Ahuva Mu'alem and Noam Nisan (2009), *Two simplified proofs for Roberts' theorem*,
  *Social Choice and Welfare* **32**(3), 407–423.
  [DOI: 10.1007/s00355-008-0331-y](https://doi.org/10.1007/s00355-008-0331-y).

## Tags

mechanism design, affine maximizer, Roberts' theorem, Groves mechanism, weighted welfare,
dominant-strategy incentive compatibility, quasilinear utility
-/

@[expose] public section

namespace MathEconLib.Mechanism.DirectMechanism

namespace Quasilinear

variable {I A : Type*} [Fintype I]

/-- The weighted welfare `Σᵢ kᵢ vᵢ(a) + C(a)` of outcome `a` at the valuation profile `v`. -/
def affineWelfare (k : I → ℝ) (C : A → ℝ) (v : I → A → ℝ) (a : A) : ℝ :=
  ∑ i, k i * v i a + C a

/-- `f` is an affine maximizer: at every valuation profile it selects a maximizer of the weighted
welfare `affineWelfare k C` for some fixed weights `k`, nonnegative and not all zero, and fixed
outcome constants `C`. Ties are allowed. -/
def IsAffineMaximizer (f : (I → A → ℝ) → A) : Prop :=
  ∃ (k : I → ℝ) (C : A → ℝ), 0 ≤ k ∧ k ≠ 0 ∧ ∀ v, IsMaxOn (affineWelfare k C v) Set.univ (f v)

/-- With unit weights and no constants, weighted welfare is total value on the unrestricted
domain. -/
theorem affineWelfare_one_zero (v : I → A → ℝ) :
    affineWelfare 1 0 v =
      (QuasilinearEnvironment.ofPrivate fun _ (t : A → ℝ) a ↦ t a).totalValue v := by
  funext a
  simp [affineWelfare]

end Quasilinear

open Quasilinear in
/-- With at least one agent, an efficient rule on the unrestricted domain is an affine maximizer
with unit weights and no constants. The agent is needed for the unit weights to be nonzero. -/
theorem IsEfficient.isAffineMaximizer {I A : Type*} [Fintype I] [Nonempty I]
    {M : DirectMechanism I (fun _ ↦ A → ℝ) A}
    (hM : IsEfficient (.ofPrivate fun _ t a ↦ t a) M) : IsAffineMaximizer M.outcome :=
  ⟨1, 0, zero_le_one, one_ne_zero, fun v ↦ by simpa only [affineWelfare_one_zero] using hM v⟩

namespace Quasilinear

variable {I A : Type*} [Fintype I] [DecidableEq I]

/-- The rule `f` with weighted Groves transfers. Agent `i` receives the other agents' weighted
welfare plus the outcome constant, both at the selected outcome and divided by `k i`, net of the
offset `h i v`. -/
noncomputable def affineGroves (f : (I → A → ℝ) → A) (k : I → ℝ) (C : A → ℝ)
    (h : I → (I → A → ℝ) → ℝ) : DirectMechanism I (fun _ ↦ A → ℝ) A where
  outcome := f
  transfer i v := (∑ j ∈ Finset.univ.erase i, k j * v j (f v) + C (f v)) / k i - h i v

variable (f : (I → A → ℝ) → A) (k : I → ℝ) (C : A → ℝ) (h : I → (I → A → ℝ) → ℝ)

@[simp] theorem outcome_affineGroves : (affineGroves f k C h).outcome = f := rfl

theorem transfer_affineGroves (i : I) (v : I → A → ℝ) :
    (affineGroves f k C h).transfer i v =
      (∑ j ∈ Finset.univ.erase i, k j * v j (f v) + C (f v)) / k i - h i v := rfl

/-- The payment charged by weighted Groves transfers is the offset less the other agents'
weighted welfare and the outcome constant, divided by the agent's weight. -/
theorem payment_affineGroves (i : I) (v : I → A → ℝ) :
    (affineGroves f k C h).payment i v =
      h i v - (∑ j ∈ Finset.univ.erase i, k j * v j (f v) + C (f v)) / k i := neg_sub _ _

variable {f k C h}

/-- Scaling agent `i`'s utility under weighted Groves transfers by a nonzero weight `k i` gives the
weighted welfare of the selected outcome, with `i`'s true type in place of `i`'s report, less
`k i` times the offset. -/
theorem mul_utility_affineGroves {i : I} (hk : k i ≠ 0) (θ r : I → A → ℝ) :
    k i * (QuasilinearEnvironment.ofPrivate fun _ (t : A → ℝ) a ↦ t a).utility
        (affineGroves f k C h) i θ r =
      affineWelfare k C (Function.update r i (θ i)) (f r) - k i * h i r := by
  have hsum : ∑ j, k j * Function.update r i (θ i) j (f r) =
      k i * θ i (f r) + ∑ j ∈ Finset.univ.erase i, k j * r j (f r) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [QuasilinearEnvironment.utility_eq_value_add_transfer,
    QuasilinearEnvironment.value_ofPrivate, outcome_affineGroves, transfer_affineGroves,
    affineWelfare, hsum]
  field_simp
  ring

/-- **Weighted Groves transfers implement positive-weight affine maximizers.** If every weight is
positive, the rule selects a maximizer of `affineWelfare k C` at every report, and changing an
agent's own report leaves that agent's offset unchanged, then truthful reporting is dominant. -/
theorem isDSIC_affineGroves (hk : ∀ i, 0 < k i)
    (hmax : ∀ v, IsMaxOn (affineWelfare k C v) Set.univ (f v))
    (hoff : ∀ i (r : I → A → ℝ) (t : A → ℝ), h i (Function.update r i t) = h i r) :
    IsDSIC (.ofPrivate fun _ t a ↦ t a) (affineGroves f k C h) := by
  intro i θ r
  have hr := mul_utility_affineGroves (f := f) (C := C) (h := h) (hk i).ne' θ r
  have hs := mul_utility_affineGroves (f := f) (C := C) (h := h) (hk i).ne' θ
    (Function.update r i (θ i))
  rw [Function.update_idem, hoff] at hs
  have hle := isMaxOn_iff.1 (hmax (Function.update r i (θ i))) (f r) (Set.mem_univ _)
  refine le_of_mul_le_mul_left ?_ (hk i)
  rw [hr, hs]
  linarith

/-- With unit weights and no constants, weighted Groves transfers are the Groves transfers of
total value on the unrestricted domain. -/
theorem affineGroves_one_zero :
    affineGroves f 1 0 h = groves (.ofPrivate fun _ t a ↦ t a) f h := by
  ext i v
  · rfl
  · simp [transfer_affineGroves, groves]

end Quasilinear

end MathEconLib.Mechanism.DirectMechanism

end
