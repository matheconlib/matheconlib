/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import MathEconLib.Probability.ScoreRegretTotalVariation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Total variation and mutual information via the posterior tilt

Tilt parametrization after anthropics/crypto-notes note 000133
(statistical difference / posterior tilt; CC0-1.0).

Given two distributions `p q : FinDist α`, a sample from the equal mixture
`μ = (p + q) / 2` tilts an observer's belief about which of the two produced
it by `θ(a) = (p a - q a) / (p a + q a)`: `θ = 0` for an uninformative
sample and `θ = ±1` for a sample that makes the source certain. This file
proves the two identities of note 000133 in the fork's existing API
(`tvDist` is the total variation of `ScoreRegretTotalVariation`):

* **Tilt identity.** `tvDist p q = E_μ |θ|` — total variation is the
  `V`-shaped function `|θ|` averaged under the equal mixture.
* **Information as a `U`.** The mutual information of the equal-prior binary
  experiment (a fair bit selects `p` or `q`; the observer sees the sample)
  is `E_μ u(θ)` for the explicit U-shaped kernel
  `u(t) = ((1+t)/2) log(1+t) + ((1-t)/2) log(1-t))`.

The fork previously had no mutual-information definition; `binaryMI` here
is that definition for the binary experiment, stated directly as a
log-likelihood sum in the same convention as `logRegret` (`0 * log 0 = 0`
is automatic since `Real.log 0 = 0`), and the tilt form is the theorem
`binaryMI_eq_expect_tiltU`, not a second definition.

Boundary behaviour: `θ ≡ 0` when `p = q`, and `|θ| = 1` on the support of
the mixture when `p` and `q` have disjoint supports, where `tvDist = 1`.

Concrete coin/erasure controls and the signed-combination separation of
note 000133 (`35 * I_noisy - 4 * I_clean` at its printed constants) are in
`MathEconLibTest/Probability/TiltIdentity.lean`.

## References

* anthropics/crypto-notes, note 000133: "Statistical Difference is in SZK
  for all constant thresholds" (CC0-1.0).
* Sahai and Vadhan, "A complete problem for statistical zero knowledge",
  JACM 50(2) (2003) — polarization background.

## Tags

total variation, posterior tilt, mutual information, statistical
difference, finite distributions
-/

@[expose] public section

open Finset

namespace MathEconLib.Probability

variable {α : Type*} [Fintype α]

/-- The equal mixture `(p + q) / 2` of two finite distributions: the law of
a sample when a fair bit selects between `p` and `q`. -/
noncomputable def equalMixture (p q : FinDist α) : FinDist α :=
  FinDist.mixture ⟨1 / 2, by constructor <;> norm_num⟩ p q

/-- The equal mixture's mass is the average of the two masses. -/
lemma equalMixture_pmf (p q : FinDist α) (a : α) :
    (equalMixture p q).pmf a = (p.pmf a + q.pmf a) / 2 := by
  rw [equalMixture, FinDist.mixture_pmf]
  norm_num
  ring

/-- The posterior tilt of a sample `a` between `p` and `q`:
`θ(a) = (p a - q a) / (p a + q a)`, with `θ(a) = 0` where both masses
vanish. It is the posterior advantage `2 * P(source = p | a) - 1`. -/
noncomputable def tilt (p q : FinDist α) (a : α) : ℝ :=
  if p.pmf a + q.pmf a = 0 then 0
  else (p.pmf a - q.pmf a) / (p.pmf a + q.pmf a)

/-- Both masses vanish at a point where their sum vanishes. -/
private lemma pmf_eq_zero_of_add_eq_zero {p q : FinDist α} {a : α}
    (h : p.pmf a + q.pmf a = 0) : p.pmf a = 0 ∧ q.pmf a = 0 :=
  ⟨le_antisymm (by linarith [p.nonneg a, q.nonneg a]) (p.nonneg a),
    le_antisymm (by linarith [p.nonneg a, q.nonneg a]) (q.nonneg a)⟩

/-- Pointwise tilt identity: `μ(a) * |θ(a)| = (1/2) * |p a - q a|`. -/
theorem equalMixture_pmf_mul_abs_tilt (p q : FinDist α) (a : α) :
    (equalMixture p q).pmf a * |tilt p q a| =
      (1 / 2) * |p.pmf a - q.pmf a| := by
  by_cases h : p.pmf a + q.pmf a = 0
  · obtain ⟨hp, hq⟩ := pmf_eq_zero_of_add_eq_zero h
    rw [tilt, ite_eq_left h, equalMixture_pmf, hp, hq]
    simp
  · have hpos : 0 < p.pmf a + q.pmf a :=
      lt_of_le_of_ne (add_nonneg (p.nonneg a) (q.nonneg a)) (Ne.symm h)
    rw [equalMixture_pmf, tilt, ite_eq_right h, abs_div,
      abs_of_nonneg hpos.le]
    field_simp

/-- **Tilt identity (note 000133).** Total variation is the average of
`|θ|` under the equal mixture: `tvDist p q = ∑ a, μ a * |θ a|`. -/
theorem tvDist_eq_sum_abs_tilt (p q : FinDist α) :
    tvDist p q = ∑ a, (equalMixture p q).pmf a * |tilt p q a| := by
  rw [Finset.sum_congr rfl
    (fun a _ => equalMixture_pmf_mul_abs_tilt p q a), ← Finset.mul_sum]
  rfl

/-- **Tilt identity**, stated with the fork's expectation operator. -/
theorem tvDist_eq_expect_abs_tilt (p q : FinDist α) :
    tvDist p q =
      (equalMixture p q).expect (fun a => |tilt p q a|) := by
  rw [tvDist_eq_sum_abs_tilt]
  simp [FinDist.expect, smul_eq_mul]

/-- The U-shaped kernel of note 000133:
`u(t) = ((1+t)/2) * log(1+t) + ((1-t)/2) * log(1-t)`, in nats. It vanishes
at `t = 0` and equals `log 2` at `t = ±1`. -/
noncomputable def tiltU (t : ℝ) : ℝ :=
  ((1 + t) / 2) * Real.log (1 + t) + ((1 - t) / 2) * Real.log (1 - t)

/-- The kernel `u` is even: the two sources are symmetric. -/
lemma tiltU_neg (t : ℝ) : tiltU (-t) = tiltU t := by
  unfold tiltU
  rw [show (1 : ℝ) + -t = 1 - t by ring, show (1 : ℝ) - -t = 1 + t by ring,
    add_comm]

/-- **Mutual information of the equal-prior binary experiment.** A fair bit
selects `p` (bit `0`) or `q` (bit `1`); `binaryMI p q` is the mutual
information between the bit and a sample, in nats, as a log-likelihood sum
in the convention of `logRegret`. This is the fork's mutual-information
definition for this experiment; its tilt form is
`binaryMI_eq_expect_tiltU`. -/
noncomputable def binaryMI (p q : FinDist α) : ℝ :=
  ∑ a, ((1 / 2) * p.pmf a * Real.log (2 * p.pmf a / (p.pmf a + q.pmf a)) +
    (1 / 2) * q.pmf a * Real.log (2 * q.pmf a / (p.pmf a + q.pmf a)))

/-- Pointwise information identity: `μ(a) * u(θ(a))` is the `a`-summand of
`binaryMI`. -/
theorem equalMixture_pmf_mul_tiltU_tilt (p q : FinDist α) (a : α) :
    (equalMixture p q).pmf a * tiltU (tilt p q a) =
      (1 / 2) * p.pmf a * Real.log (2 * p.pmf a / (p.pmf a + q.pmf a)) +
      (1 / 2) * q.pmf a * Real.log (2 * q.pmf a / (p.pmf a + q.pmf a)) := by
  by_cases h : p.pmf a + q.pmf a = 0
  · obtain ⟨hp, hq⟩ := pmf_eq_zero_of_add_eq_zero h
    rw [tilt, ite_eq_left h, equalMixture_pmf, hp, hq]
    simp [tiltU]
  · have h1 : 1 + tilt p q a = 2 * p.pmf a / (p.pmf a + q.pmf a) := by
      rw [tilt, ite_eq_right h]
      field_simp
      ring
    have h2 : 1 - tilt p q a = 2 * q.pmf a / (p.pmf a + q.pmf a) := by
      rw [tilt, ite_eq_right h]
      field_simp
      ring
    rw [equalMixture_pmf, tiltU, h1, h2]
    field_simp

/-- **Information as a `U` of the tilt (note 000133).** The mutual
information of the equal-prior binary experiment is the average of the
U-shaped kernel `u(θ)` under the equal mixture. -/
theorem binaryMI_eq_sum_tiltU (p q : FinDist α) :
    binaryMI p q =
      ∑ a, (equalMixture p q).pmf a * tiltU (tilt p q a) := by
  unfold binaryMI
  exact Finset.sum_congr rfl
    (fun a _ => (equalMixture_pmf_mul_tiltU_tilt p q a).symm)

/-- **Information as a `U`**, stated with the fork's expectation operator. -/
theorem binaryMI_eq_expect_tiltU (p q : FinDist α) :
    binaryMI p q =
      (equalMixture p q).expect (fun a => tiltU (tilt p q a)) := by
  rw [binaryMI_eq_sum_tiltU]
  simp [FinDist.expect, smul_eq_mul]

/-- Boundary: the tilt of a distribution against itself vanishes. -/
theorem tilt_self (p : FinDist α) (a : α) : tilt p p a = 0 := by
  unfold tilt
  split_ifs with h
  · rfl
  · rw [sub_self, zero_div]

/-- Boundary: distributions with disjoint supports are at total variation
distance `1`. -/
theorem tvDist_eq_one_of_disjoint (p q : FinDist α)
    (h : ∀ a, p.pmf a = 0 ∨ q.pmf a = 0) : tvDist p q = 1 := by
  have hpt : ∀ a, |p.pmf a - q.pmf a| = p.pmf a + q.pmf a := by
    intro a
    rcases h a with hp | hq
    · rw [hp, zero_sub, abs_neg, abs_of_nonneg (q.nonneg a), zero_add]
    · rw [hq, sub_zero, abs_of_nonneg (p.nonneg a), add_zero]
  unfold tvDist
  rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_add_distrib,
    p.sum_one, q.sum_one]
  norm_num

/-- Boundary: under disjoint supports, `|θ| = 1` at every point of positive
mixture mass. -/
theorem abs_tilt_eq_one_of_disjoint {p q : FinDist α}
    (h : ∀ a, p.pmf a = 0 ∨ q.pmf a = 0) (a : α)
    (ha : p.pmf a + q.pmf a ≠ 0) : |tilt p q a| = 1 := by
  rcases h a with hp | hq
  · have hq' : q.pmf a ≠ 0 := by
      intro hq0
      exact ha (by rw [hp, hq0, add_zero])
    rw [tilt, ite_eq_right ha, hp, zero_sub, zero_add, neg_div, div_self hq',
      abs_neg, abs_one]
  · have hp' : p.pmf a ≠ 0 := by
      intro hp0
      exact ha (by rw [hp0, hq, add_zero])
    rw [tilt, ite_eq_right ha, hq, sub_zero, add_zero, div_self hp', abs_one]

/-- Boundary consistency: under disjoint supports, the tilt expectation is
`∑ a, μ a = 1`, matching `tvDist_eq_one_of_disjoint` through the tilt
identity. -/
theorem sum_abs_tilt_eq_one_of_disjoint (p q : FinDist α)
    (h : ∀ a, p.pmf a = 0 ∨ q.pmf a = 0) :
    ∑ a, (equalMixture p q).pmf a * |tilt p q a| = 1 := by
  have hpt : ∀ a, (equalMixture p q).pmf a * |tilt p q a| =
      (equalMixture p q).pmf a := by
    intro a
    by_cases ha : p.pmf a + q.pmf a = 0
    · obtain ⟨hp, hq⟩ := pmf_eq_zero_of_add_eq_zero ha
      rw [tilt, ite_eq_left ha, equalMixture_pmf, hp, hq]
      simp
    · rw [abs_tilt_eq_one_of_disjoint h a ha, mul_one]
  rw [Finset.sum_congr rfl (fun a _ => hpt a)]
  exact (equalMixture p q).sum_one

end MathEconLib.Probability
