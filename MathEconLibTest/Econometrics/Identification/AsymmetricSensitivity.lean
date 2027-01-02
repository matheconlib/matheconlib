/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-! # Linear sensitivity with asymmetric error bounds through the public import -/

open MathEconLib.Identification Set

variable {ι B : Type*} [Fintype ι] [AddCommGroup B] [Module ℝ B]
  {A : B →ₗ[ℝ] ι → ℝ} {L : B →ₗ[ℝ] ℝ} {l u p : ι → ℝ} {t : ℝ}

example (hlu : l ≤ u) :
    (∃ b, p - A b ∈ Icc l u) ↔
      ∀ w : ι → ℝ, (∀ b, w ⬝ᵥ A b = 0) →
        w ⬝ᵥ p ∈ Icc (∑ i, min (w i * l i) (w i * u i))
          (∑ i, max (w i * l i) (w i * u i)) :=
  exists_sub_mem_Icc_iff_forall_dotProduct hlu

example (hlu : l ≤ u) :
    t ∈ identifiedSet (univ ×ˢ Icc l u) (fun m : B × (ι → ℝ) ↦ A m.1 + m.2)
        (fun m ↦ L m.1) p ↔
      (∀ w : ι → ℝ, (∀ b, w ⬝ᵥ A b = 0) →
        w ⬝ᵥ p ∈ Icc (∑ i, min (w i * l i) (w i * u i))
          (∑ i, max (w i * l i) (w i * u i))) ∧
      ∀ w : ι → ℝ, (∀ b, w ⬝ᵥ A b = L b) →
        w ⬝ᵥ p - t ∈ Icc (∑ i, min (w i * l i) (w i * u i))
          (∑ i, max (w i * l i) (w i * u i)) :=
  mem_identifiedSet_Icc_iff_and hlu
