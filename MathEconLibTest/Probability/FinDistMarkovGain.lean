/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Probability.FinDist.MarkovGain
import Mathlib.Tactic.NormNum

/-!
# Training followed by one of two permanent jobs

Training pays zero and leads with equal probability to wages two and six.
The gain in training is four and the normalized bias is minus four.
-/

open MathEconLib.Probability FinDist

-- These regression tests export no declarations.
set_option linter.privateModule false

namespace MarkovGainTest

private noncomputable def jobs : Option Bool → FinDist (Option Bool)
  | none => mixture ⟨1 / 2, by constructor <;> norm_num⟩
      (FinDist.pure (some false)) (FinDist.pure (some true))
  | some i => FinDist.pure (some i)

private noncomputable def wage : Option Bool → ℝ
  | none => 0
  | some false => 2
  | some true => 6

private noncomputable def gain : Option Bool → ℝ
  | none => 4
  | some i => wage (some i)

private noncomputable def bias : Option Bool → ℝ
  | none => -4
  | some _ => 0

private theorem harmonic (i : Option Bool) : (jobs i).expect gain = gain i := by
  cases i <;> norm_num [jobs, expect_mixture, expect_pure, gain, wage]

private theorem equation (i : Option Bool) :
    wage i + ((jobs i).expect bias - bias i) = gain i := by
  cases i <;> norm_num [jobs, expect_mixture, expect_pure, gain, wage, bias]

example (p : (Option Bool → ℝ) × (Option Bool → ℝ))
    (hg : ∀ i, (jobs i).expect p.1 = p.1 i)
    (hv : ∀ i, wage i + ((jobs i).expect p.2 - p.2 i) = p.1 i)
    (hn : ∃ w : Option Bool → ℝ, ∀ i, p.2 i = w i - (jobs i).expect w) :
    p = (gain, bias) := by
  apply (existsUnique_gain_bias jobs wage).unique ⟨hg, hv, hn⟩
  refine ⟨harmonic, equation, bias, ?_⟩
  intro i
  change bias i = bias i - (jobs i).expect bias
  cases i <;> norm_num [jobs, expect_mixture, expect_pure, bias]

example : ¬ ∃ (a : ℝ) (v : Option Bool → ℝ),
    ∀ i, wage i + ((jobs i).expect v - v i) = a := by
  rintro ⟨a, v, hv⟩
  have e := harmonic_gain_unique jobs harmonic
    (g := gain) (h := fun _ ↦ a) (fun i ↦ (jobs i).expect_const a) equation hv
  have h := (congrFun e (some true)).trans (congrFun e (some false)).symm
  norm_num [gain, wage] at h

example (d : ℕ → FinDist (Option Bool)) (hd : ∀ n, finMixture (d n) jobs = d (n + 1))
    (start : d 0 = FinDist.pure none) :
    |(∑ n ∈ Finset.range 1, (d n).expect wage) - 1 * (d 0).expect gain| = 4 ∧
      ∀ N : ℕ, |(∑ n ∈ Finset.range N, (d n).expect wage) - N * (d 0).expect gain| ≤ 4 := by
  constructor
  · norm_num [start, expect_pure, wage, gain]
  · apply sum_reward_gain_error jobs harmonic equation d hd
    intro i j
    cases i <;> cases j <;> norm_num [bias]

example (d : ℕ → FinDist (Option Bool)) (hd : ∀ n, finMixture (d n) jobs = d (n + 1))
    (start : d 0 = FinDist.pure none) :
    Filter.Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, (d n).expect wage) / N)
      Filter.atTop (nhds 4) := by
  have e : (d 0).expect gain = 4 := by rw [start, expect_pure]; rfl
  rw [← e]
  exact average_reward_tendsto_gain jobs harmonic equation d hd

end MarkovGainTest
