/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-!
# Min-entropy: controls

Controls for `MathEconLib.Probability.FinDist.MinEntropy` (the source
API of anthropics/crypto-notes notes 000197/000198, CC0-1.0).

* Positive: the fair coin (uniform on `Fin 2`) has max probability
  `1/2`, min-entropy `log 2`, and is a `1`-source in bits.
* Falsifier (one-way bound): the constant map sends the fair coin to a
  point mass — max probability jumps from `1/2` to `1` and min-entropy
  drops from `log 2` to `0`. So `minEntropy_map_le` cannot be reversed:
  deterministic processing destroys, never creates, min-entropy.
* Boundary: a point mass has min-entropy `0` (also a library lemma;
  audited here).
-/

set_option linter.privateModule false

open MathEconLib.Probability

namespace MathEconLibTest.Probability.FinDistMinEntropy

/-- The fair coin: max probability `1/2`, min-entropy `log 2`. -/
example : (FinDist.uniform (α := Fin 2)).maxProb = 1 / 2 ∧
    (FinDist.uniform (α := Fin 2)).minEntropy = Real.log 2 := by
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  constructor
  · rw [FinDist.maxProb_uniform, hcard]
    norm_num
  · rw [FinDist.minEntropy, FinDist.maxProb_uniform, hcard, Real.log_inv, neg_neg]

/-- The fair coin is a `1`-source in bits: no outcome has mass above
`2^{-1} = 1/2`. -/
example : (FinDist.uniform (α := Fin 2)).HasMinEntropy 1 := by
  rw [FinDist.hasMinEntropy_iff_maxProb]
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  rw [FinDist.maxProb_uniform, hcard]
  norm_num [Real.rpow_neg_one]

/-- **Falsifier: the pushforward bound is one-way.** The constant map
collapses the fair coin to a point mass on `Unit`: the max probability
of the image is `1`, not `≤ 1/2`, and its min-entropy is `0 < log 2`.
Any claimed inequality `maxProb (d.map f) ≤ maxProb d` or
`minEntropy d ≤ minEntropy (d.map f)` is false in general. -/
example :
    let m := (FinDist.uniform (α := Fin 2)).map (fun _ ↦ ())
    m.maxProb = 1 ∧ m.minEntropy = 0 ∧
      (FinDist.uniform (α := Fin 2)).minEntropy = Real.log 2 := by
  have hpmf : ∀ d : FinDist Unit, d.pmf () = 1 := by
    intro d
    have h := d.sum_one
    rwa [Finset.univ_unique, Finset.sum_singleton] at h
  have hmax : ∀ d : FinDist Unit, d.maxProb = 1 := by
    intro d
    apply le_antisymm d.maxProb_le_one
    have h := d.pmf_le_maxProb ()
    rwa [hpmf d] at h
  refine ⟨hmax _, ?_, ?_⟩
  · rw [FinDist.minEntropy, hmax]
    simp
  · have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    rw [FinDist.minEntropy, FinDist.maxProb_uniform, hcard, Real.log_inv, neg_neg]

-- Audit the dependencies of the public declarations in CI.
#print axioms FinDist.maxProb
#print axioms FinDist.pmf_le_maxProb
#print axioms FinDist.exists_isMode_maxProb
#print axioms FinDist.maxProb_pos
#print axioms FinDist.maxProb_le_one
#print axioms FinDist.minEntropy_nonneg
#print axioms FinDist.hasMinEntropy_iff_maxProb
#print axioms FinDist.hasMinEntropy_iff_minEntropy
#print axioms FinDist.maxProb_le_maxProb_map
#print axioms FinDist.minEntropy_map_le
#print axioms FinDist.inv_card_support_le_maxProb
#print axioms FinDist.maxProb_pure
#print axioms FinDist.minEntropy_pure
#print axioms FinDist.maxProb_uniform

end MathEconLibTest.Probability.FinDistMinEntropy
