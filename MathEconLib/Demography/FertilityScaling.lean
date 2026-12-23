/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Demography.StablePopulation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fertility scaling: comparative statics of the intrinsic growth factor

Scaling every fertility rate by a positive factor scales the Euler–Lotka sum and the net
reproduction rate by the same factor. The intrinsic growth factor is therefore strictly
increasing in the fertility scale: a uniform proportional rise in fertility at every age
strictly raises long-run population growth, and a uniform proportional fall strictly lowers it.
At scale one nothing changes. This is the comparative-statics companion to
`MathEconLib.Demography.StablePopulation`; convergence of arbitrary initial populations is
not claimed.

## Main statements

* `lotkaSum_scaleFertility`: the Euler–Lotka sum scales with fertility.
* `netReproduction_scaleFertility`: the net reproduction rate scales with fertility.
* `existsUnique_lotkaSum_scaleFertility_inv_eq_one`: scaled fertility has a unique
  intrinsic growth factor.
* `lt_of_scaleFertility_lt`: a larger fertility scale gives a strictly larger intrinsic
  growth factor.
-/

@[expose] public section

namespace MathEconLib.Demography

open Finset

/-- Fertility scaled uniformly by `c` at every age. -/
def scaleFertility (c : ℝ) (F : ℕ → ℝ) (a : ℕ) : ℝ := c * F a

theorem lotkaSum_scaleFertility (n : ℕ) (c : ℝ) (F s : ℕ → ℝ) (x : ℝ) :
    lotkaSum n (scaleFertility c F) s x = c * lotkaSum n F s x := by
  simp only [lotkaSum, scaleFertility, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  ring

theorem netReproduction_scaleFertility (n : ℕ) (c : ℝ) (F s : ℕ → ℝ) :
    netReproduction n (scaleFertility c F) s = c * netReproduction n F s := by
  simp only [netReproduction, scaleFertility, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  ring

/-- Positively scaled fertility inherits nonnegative net maternity and a positive term,
so its intrinsic growth factor exists and is unique. -/
theorem existsUnique_lotkaSum_scaleFertility_inv_eq_one {n : ℕ} {F s : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hnn : ∀ a ∈ range n, 0 ≤ F a * survivorship s a)
    (hpos : ∃ a ∈ range n, 0 < F a * survivorship s a) :
    ∃! lam : ℝ, 0 < lam ∧ lotkaSum n (scaleFertility c F) s lam⁻¹ = 1 := by
  refine existsUnique_lotkaSum_inv_eq_one (fun a ha => ?_) ?_
  · have h := mul_nonneg hc.le (hnn a ha)
    simpa [scaleFertility, mul_assoc] using h
  · obtain ⟨a, ha, h⟩ := hpos
    exact ⟨a, ha, by simpa [scaleFertility, mul_assoc] using mul_pos hc h⟩

/-- **Fertility comparative statics.** If `0 < c < d`, the intrinsic growth factor at
fertility scale `d` is strictly larger than at scale `c`. In particular, scaling fertility
up from `1` strictly raises long-run growth and scaling it down strictly lowers it; the
boundary `c = d` is equality by uniqueness of the root. -/
theorem lt_of_scaleFertility_lt {n : ℕ} {F s : ℕ → ℝ} {c d lam mu : ℝ}
    (hnn : ∀ a ∈ range n, 0 ≤ F a * survivorship s a)
    (hpos : ∃ a ∈ range n, 0 < F a * survivorship s a)
    (hc : 0 < c) (hcd : c < d)
    (hlam : 0 < lam) (hmu : 0 < mu)
    (hroot_c : lotkaSum n (scaleFertility c F) s lam⁻¹ = 1)
    (hroot_d : lotkaSum n (scaleFertility d F) s mu⁻¹ = 1) :
    lam < mu := by
  rw [lotkaSum_scaleFertility] at hroot_c hroot_d
  have hlotka_lam : lotkaSum n F s lam⁻¹ = c⁻¹ := by
    field_simp at hroot_c ⊢
    linarith [hroot_c]
  have hlotka_mu : lotkaSum n F s mu⁻¹ = d⁻¹ := by
    have hd : 0 < d := hc.trans hcd
    field_simp at hroot_d ⊢
    linarith [hroot_d]
  have hlt : lotkaSum n F s mu⁻¹ < lotkaSum n F s lam⁻¹ := by
    rw [hlotka_mu, hlotka_lam]
    exact inv_strictAnti₀ hc hcd
  have hinv : mu⁻¹ < lam⁻¹ :=
    (strictMonoOn_lotkaSum hnn hpos).lt_iff_lt
      (Set.mem_Ici.mpr (inv_pos.mpr hmu).le)
      (Set.mem_Ici.mpr (inv_pos.mpr hlam).le) |>.mp hlt
  exact inv_lt_inv₀ hmu hlam |>.mp hinv

end MathEconLib.Demography
