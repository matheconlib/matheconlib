/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLibExamples.Econometrics.DiDAdjustment
import MathEconLib.ForMathlib.Analysis.Convex.DotProduct

/-!
# Sensitivity of finite DiD adjustment to regression error

Fix the two covariate laws, the reference regression and the candidate weights. As the
candidate regression varies, the coefficient of each error is the target mass left
unmatched by the weighted controls. The bounds are sharp when the stratum errors may
vary independently. They need no overlap. Reading the remainder as an ATT bias still
requires identification, and fixed-input sampling bounds require a separate sampling law.

The stratum-specific bound and the balance criterion follow Tetsuya Kaji’s
[suggestion](https://github.com/matheconlib/matheconlib/issues/2008#issuecomment-8213890779).
-/

public section

open MathEconLib.Probability Set

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Adjustment

variable {X : Type*} [Fintype X] (p q : FinDist X) (b ρ : X → ℝ)

private theorem image_remainder_eq (S : Set (X → ℝ)) :
    (fun r ↦ remainder p q b r ρ) '' {r | b - r ∈ S} =
      (fun e ↦ (fun x ↦ p x - q x * ρ x) ⬝ᵥ e) '' S := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨b - r, hr, rfl⟩
  · rintro _ ⟨e, he, rfl⟩
    refine ⟨b - e, ?_, ?_⟩
    · change b - (b - e) ∈ S
      rwa [sub_sub_cancel]
    · change (fun x ↦ p x - q x * ρ x) ⬝ᵥ (b - (b - e)) = _
      rw [sub_sub_cancel]

/-- Exact signed remainder range for asymmetric bounds on true minus fitted means. -/
theorem image_remainder_of_le (l u : X → ℝ) (h : l ≤ u) :
    (fun r ↦ remainder p q b r ρ) '' {r | b - r ∈ Icc l u} =
      Icc (∑ x, min ((p x - q x * ρ x) * l x) ((p x - q x * ρ x) * u x))
          (∑ x, max ((p x - q x * ρ x) * l x) ((p x - q x * ρ x) * u x)) := by
  rw [image_remainder_eq, image_dotProduct_Icc_of_le _ _ _ h]

/-- Symmetric error bounds give a sharp radius weighted by absolute mass imbalances. -/
theorem image_remainder (B : X → ℝ) (hB : 0 ≤ B) :
    (fun r ↦ remainder p q b r ρ) '' {r | b - r ∈ Icc (-B) B} =
      Icc (-(∑ x, |p x - q x * ρ x| * B x)) (∑ x, |p x - q x * ρ x| * B x) := by
  rw [image_remainder_eq, image_dotProduct_Icc _ _ hB]

/-- For fixed weights, knowing the regression on a set suffices uniformly in the
remaining predictions exactly when every other stratum balances. -/
theorem remainder_zero_forall_iff (S : Set X) :
    (∀ r, EqOn r b S → remainder p q b r ρ = 0) ↔
      ∀ x, x ∉ S → q x * ρ x = p x := by
  classical
  constructor
  · intro h x hx
    have hr : EqOn (b - Pi.single x 1) b S := by
      intro y hy
      simp [Pi.single_eq_of_ne (show y ≠ x from fun he ↦ hx (he ▸ hy))]
    have hz := h _ hr
    change (fun y ↦ p y - q y * ρ y) ⬝ᵥ (b - (b - Pi.single x 1)) = 0 at hz
    rw [sub_sub_cancel, dotProduct_single, mul_one] at hz
    exact (sub_eq_zero.mp hz).symm
  · intro h r hr
    apply remainder_zero_of_stratum
    intro x
    by_cases hx : x ∈ S
    · exact .inr (hr hx)
    · exact .inl (h x hx)

end MathEconLib.Examples.Econometrics.StaggeredDiD.Adjustment
