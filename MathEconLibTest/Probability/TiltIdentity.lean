/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.TiltIdentity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Controls for the tilt identity (note 000133)

Evidence-style controls for `MathEconLib.Probability.TiltIdentity`, after
anthropics/crypto-notes note 000133 (CC0-1.0).

* Positive: the coin pair (distance `0.6`) and the erasure pair (distance
  `0.4`) of the note, with total variation computed exactly, and the four
  mutual informations of the note's table in closed form.
* Falsifier: the tilt computed against `p` alone (not the equal mixture)
  fails on the erasure pair — its mixture average is `1/10`, not `0.4`.
* Boundary: identical distributions (tilt `0`, TV `0`) and disjoint
  supports (tilt `±1`, TV `1`).
* Signed combination: at the note's printed constants,
  `35 * I_noisy - 4 * I_clean` separates the pairs (`1.195` vs `1.042` in
  bits) although each information alone orders them wrongly. The printed
  values were recomputed from the closed forms below: in bits the coin
  combination is `1.1953…` and the erasure combination is `1.0421…`,
  matching the note's table; the Lean statements are in nats, with the
  bit readings `> 1.18` and `< 1.05` proved from rational bounds on
  `log 2, log 3, log 5, log 7, log 13`.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLibTest.TiltIdentity

/-! ## The note's two pairs -/

/-- Coin pair, bit-`0` side: the sample agrees with the bit with
probability `4/5`. -/
noncomputable def coinHi : FinDist (Fin 2) :=
  ⟨fun a => if a = 0 then 4 / 5 else 1 / 5, by
    refine ⟨fun a => ?_, ?_⟩
    · by_cases ha : a = 0 <;> simp [ha] <;> norm_num
    · rw [Fin.sum_univ_two]; simp; norm_num⟩

/-- Coin pair, bit-`1` side. -/
noncomputable def coinLo : FinDist (Fin 2) :=
  ⟨fun a => if a = 0 then 1 / 5 else 4 / 5, by
    refine ⟨fun a => ?_, ?_⟩
    · by_cases ha : a = 0 <;> simp [ha] <;> norm_num
    · rw [Fin.sum_univ_two]; simp; norm_num⟩

/-- Noisy-copy coin pair, noisy-bit-`0` side: the sample agrees with the
noisy copy (the bit flipped a quarter of the time) with probability
`13/20 = 4/5 * 3/4 + 1/5 * 1/4`. -/
noncomputable def coinHiN : FinDist (Fin 2) :=
  ⟨fun a => if a = 0 then 13 / 20 else 7 / 20, by
    refine ⟨fun a => ?_, ?_⟩
    · by_cases ha : a = 0 <;> simp [ha] <;> norm_num
    · rw [Fin.sum_univ_two]; simp; norm_num⟩

/-- Noisy-copy coin pair, noisy-bit-`1` side. -/
noncomputable def coinLoN : FinDist (Fin 2) :=
  ⟨fun a => if a = 0 then 7 / 20 else 13 / 20, by
    refine ⟨fun a => ?_, ?_⟩
    · by_cases ha : a = 0 <;> simp [ha] <;> norm_num
    · rw [Fin.sum_univ_two]; simp; norm_num⟩

/-- Erasure pair, bit-`1` side: the sample is the bit itself with
probability `2/5`, and otherwise the blank outcome `2`. -/
noncomputable def erasHi : FinDist (Fin 3) :=
  ⟨fun a => if a = 0 then 0 else if a = 1 then 2 / 5 else 3 / 5, by
    refine ⟨fun a => ?_, ?_⟩
    · fin_cases a <;> simp <;> norm_num
    · rw [Fin.sum_univ_three]; simp; norm_num⟩

/-- Erasure pair, bit-`0` side. -/
noncomputable def erasLo : FinDist (Fin 3) :=
  ⟨fun a => if a = 0 then 2 / 5 else if a = 1 then 0 else 3 / 5, by
    refine ⟨fun a => ?_, ?_⟩
    · fin_cases a <;> simp <;> norm_num
    · rw [Fin.sum_univ_three]; simp; norm_num⟩

/-- Noisy-copy erasure pair, noisy-bit-`1` side: the revealed sample equals
the noisy copy's bit with the erasure probabilities tilted by the flip. -/
noncomputable def erasHiN : FinDist (Fin 3) :=
  ⟨fun a => if a = 0 then 1 / 10 else if a = 1 then 3 / 10 else 3 / 5, by
    refine ⟨fun a => ?_, ?_⟩
    · fin_cases a <;> simp <;> norm_num
    · rw [Fin.sum_univ_three]; simp; norm_num⟩

/-- Noisy-copy erasure pair, noisy-bit-`0` side. -/
noncomputable def erasLoN : FinDist (Fin 3) :=
  ⟨fun a => if a = 0 then 3 / 10 else if a = 1 then 1 / 10 else 3 / 5, by
    refine ⟨fun a => ?_, ?_⟩
    · fin_cases a <;> simp <;> norm_num
    · rw [Fin.sum_univ_three]; simp; norm_num⟩

lemma coinHi_pmf_zero : coinHi.pmf 0 = 4 / 5 := by rfl
lemma coinHi_pmf_one : coinHi.pmf 1 = 1 / 5 := by rfl
lemma coinLo_pmf_zero : coinLo.pmf 0 = 1 / 5 := by rfl
lemma coinLo_pmf_one : coinLo.pmf 1 = 4 / 5 := by rfl
lemma coinHiN_pmf_zero : coinHiN.pmf 0 = 13 / 20 := by rfl
lemma coinHiN_pmf_one : coinHiN.pmf 1 = 7 / 20 := by rfl
lemma coinLoN_pmf_zero : coinLoN.pmf 0 = 7 / 20 := by rfl
lemma coinLoN_pmf_one : coinLoN.pmf 1 = 13 / 20 := by rfl
lemma erasHi_pmf_zero : erasHi.pmf 0 = 0 := by rfl
lemma erasHi_pmf_one : erasHi.pmf 1 = 2 / 5 := by rfl
lemma erasHi_pmf_two : erasHi.pmf 2 = 3 / 5 := by rfl
lemma erasLo_pmf_zero : erasLo.pmf 0 = 2 / 5 := by rfl
lemma erasLo_pmf_one : erasLo.pmf 1 = 0 := by rfl
lemma erasLo_pmf_two : erasLo.pmf 2 = 3 / 5 := by rfl
lemma erasHiN_pmf_zero : erasHiN.pmf 0 = 1 / 10 := by rfl
lemma erasHiN_pmf_one : erasHiN.pmf 1 = 3 / 10 := by rfl
lemma erasHiN_pmf_two : erasHiN.pmf 2 = 3 / 5 := by rfl
lemma erasLoN_pmf_zero : erasLoN.pmf 0 = 3 / 10 := by rfl
lemma erasLoN_pmf_one : erasLoN.pmf 1 = 1 / 10 := by rfl
lemma erasLoN_pmf_two : erasLoN.pmf 2 = 3 / 5 := by rfl

/-! ## Positive controls: exact distances -/

/-- The coin pair has distance `3/5 = 0.6`, as in the note's table. -/
theorem tvDist_coin : tvDist coinHi coinLo = 3 / 5 := by
  unfold tvDist
  rw [Fin.sum_univ_two, coinHi_pmf_zero, coinHi_pmf_one, coinLo_pmf_zero,
    coinLo_pmf_one]
  norm_num

/-- The erasure pair has distance `2/5 = 0.4`, as in the note's table. -/
theorem tvDist_erasure : tvDist erasHi erasLo = 2 / 5 := by
  unfold tvDist
  rw [Fin.sum_univ_three, erasHi_pmf_zero, erasHi_pmf_one, erasHi_pmf_two,
    erasLo_pmf_zero, erasLo_pmf_one, erasLo_pmf_two]
  norm_num

/-- The tilt identity on the coin pair, evaluated: the mixture average of
`|θ|` is the distance `3/5`. -/
theorem sum_abs_tilt_coin :
    ∑ a, (equalMixture coinHi coinLo).pmf a * |tilt coinHi coinLo a| =
      3 / 5 := by
  rw [← tvDist_eq_sum_abs_tilt, tvDist_coin]

/-! ## Falsifier: tilt against `p` alone -/

/-- The tilt computed against `p` alone, `(p - q) / (2p)` — *not* the
posterior tilt, which is computed against the equal mixture. -/
noncomputable def tiltAgainst {α : Type*} [Fintype α] (p q : FinDist α)
    (a : α) : ℝ :=
  if p.pmf a = 0 then 0 else (p.pmf a - q.pmf a) / (2 * p.pmf a)

/-- Falsifier: on the erasure pair, the `p`-alone tilt averages to `1/10`
under the mixture, not to the distance `2/5` — the mixture normalization
in `tilt` is load-bearing. -/
theorem sum_tiltAgainst_erasure :
    ∑ a, (equalMixture erasHi erasLo).pmf a *
      |tiltAgainst erasHi erasLo a| = 1 / 10 := by
  rw [Fin.sum_univ_three]
  simp only [equalMixture_pmf, tiltAgainst, erasHi_pmf_zero, erasHi_pmf_one,
    erasHi_pmf_two, erasLo_pmf_zero, erasLo_pmf_one, erasLo_pmf_two]
  norm_num

/-- The falsifier's value differs from the true distance. -/
theorem tiltAgainst_ne_tvDist_erasure :
    (∑ a, (equalMixture erasHi erasLo).pmf a *
      |tiltAgainst erasHi erasLo a|) ≠ tvDist erasHi erasLo := by
  rw [sum_tiltAgainst_erasure, tvDist_erasure]
  norm_num

/-! ## Boundary controls -/

/-- Boundary: identical distributions have zero distance and zero tilt. -/
theorem boundary_self (p : FinDist (Fin 2)) :
    tvDist p p = 0 ∧ ∀ a, tilt p p a = 0 :=
  ⟨by simp [tvDist], fun a => tilt_self p a⟩

/-- Boundary: opposite point masses have distance `1`. -/
theorem tvDist_pure_pure :
    tvDist (FinDist.pure 0 : FinDist (Fin 2)) (FinDist.pure 1) = 1 := by
  refine tvDist_eq_one_of_disjoint _ _ (fun a => ?_)
  fin_cases a <;> simp [FinDist.pure_pmf]

/-- Boundary: opposite point masses have `|θ| = 1` on the mixture support. -/
theorem abs_tilt_pure_pure :
    |tilt (FinDist.pure 0 : FinDist (Fin 2)) (FinDist.pure 1) 0| = 1 := by
  refine abs_tilt_eq_one_of_disjoint (fun a => ?_) 0 (by
    simp [FinDist.pure_pmf])
  fin_cases a <;> simp [FinDist.pure_pmf]

/-! ## The four informations of the note's table, in closed form -/

/-- Tilt values on the coin pair: `θ = ±3/5`, mixture uniform. -/
theorem binaryMI_coin : binaryMI coinHi coinLo = tiltU (3 / 5) := by
  have ht0 : tilt coinHi coinLo 0 = 3 / 5 := by
    rw [tilt, ite_eq_right (by rw [coinHi_pmf_zero, coinLo_pmf_zero]; norm_num),
      coinHi_pmf_zero, coinLo_pmf_zero]
    norm_num
  have ht1 : tilt coinHi coinLo 1 = -3 / 5 := by
    rw [tilt, ite_eq_right (by rw [coinHi_pmf_one, coinLo_pmf_one]; norm_num),
      coinHi_pmf_one, coinLo_pmf_one]
    norm_num
  have hm0 : (equalMixture coinHi coinLo).pmf 0 = 1 / 2 := by
    rw [equalMixture_pmf, coinHi_pmf_zero, coinLo_pmf_zero]; norm_num
  have hm1 : (equalMixture coinHi coinLo).pmf 1 = 1 / 2 := by
    rw [equalMixture_pmf, coinHi_pmf_one, coinLo_pmf_one]; norm_num
  rw [binaryMI_eq_sum_tiltU, Fin.sum_univ_two, hm0, hm1, ht0, ht1]
  have hneg := tiltU_neg (3 / 5 : ℝ)
  linarith

/-- Tilt values on the noisy coin pair: `θ = ±3/10`, mixture uniform. -/
theorem binaryMI_coinN : binaryMI coinHiN coinLoN = tiltU (3 / 10) := by
  have ht0 : tilt coinHiN coinLoN 0 = 3 / 10 := by
    rw [tilt, ite_eq_right (by rw [coinHiN_pmf_zero, coinLoN_pmf_zero]; norm_num),
      coinHiN_pmf_zero, coinLoN_pmf_zero]
    norm_num
  have ht1 : tilt coinHiN coinLoN 1 = -3 / 10 := by
    rw [tilt, ite_eq_right (by rw [coinHiN_pmf_one, coinLoN_pmf_one]; norm_num),
      coinHiN_pmf_one, coinLoN_pmf_one]
    norm_num
  have hm0 : (equalMixture coinHiN coinLoN).pmf 0 = 1 / 2 := by
    rw [equalMixture_pmf, coinHiN_pmf_zero, coinLoN_pmf_zero]; norm_num
  have hm1 : (equalMixture coinHiN coinLoN).pmf 1 = 1 / 2 := by
    rw [equalMixture_pmf, coinHiN_pmf_one, coinLoN_pmf_one]; norm_num
  rw [binaryMI_eq_sum_tiltU, Fin.sum_univ_two, hm0, hm1, ht0, ht1]
  have hneg := tiltU_neg (3 / 10 : ℝ)
  linarith

/-- On the erasure pair, `θ ∈ {-1, 0, 1}` and `u(±1) = log 2`, `u(0) = 0`. -/
theorem binaryMI_erasure : binaryMI erasHi erasLo = (2 / 5) * Real.log 2 := by
  have ht0 : tilt erasHi erasLo 0 = -1 := by
    rw [tilt, ite_eq_right (by rw [erasHi_pmf_zero, erasLo_pmf_zero]; norm_num),
      erasHi_pmf_zero, erasLo_pmf_zero]
    norm_num
  have ht1 : tilt erasHi erasLo 1 = 1 := by
    rw [tilt, ite_eq_right (by rw [erasHi_pmf_one, erasLo_pmf_one]; norm_num),
      erasHi_pmf_one, erasLo_pmf_one]
    norm_num
  have ht2 : tilt erasHi erasLo 2 = 0 := by
    rw [tilt, ite_eq_right (by rw [erasHi_pmf_two, erasLo_pmf_two]; norm_num),
      erasHi_pmf_two, erasLo_pmf_two]
    norm_num
  have hm0 : (equalMixture erasHi erasLo).pmf 0 = 1 / 5 := by
    rw [equalMixture_pmf, erasHi_pmf_zero, erasLo_pmf_zero]; norm_num
  have hm1 : (equalMixture erasHi erasLo).pmf 1 = 1 / 5 := by
    rw [equalMixture_pmf, erasHi_pmf_one, erasLo_pmf_one]; norm_num
  have hm2 : (equalMixture erasHi erasLo).pmf 2 = 3 / 5 := by
    rw [equalMixture_pmf, erasHi_pmf_two, erasLo_pmf_two]; norm_num
  have hu1 : tiltU 1 = Real.log 2 := by
    unfold tiltU
    norm_num [Real.log_zero]
  have hu0 : tiltU 0 = 0 := by
    unfold tiltU
    norm_num [Real.log_one]
  rw [binaryMI_eq_sum_tiltU, Fin.sum_univ_three, hm0, hm1, hm2, ht0, ht1, ht2,
    tiltU_neg, hu1, hu0]
  ring

/-- On the noisy erasure pair, `θ ∈ {-1/2, 0, 1/2}` with mixture weights
`1/5, 3/5, 1/5`. -/
theorem binaryMI_erasureN :
    binaryMI erasHiN erasLoN = (2 / 5) * tiltU (1 / 2) := by
  have ht0 : tilt erasHiN erasLoN 0 = -1 / 2 := by
    rw [tilt, ite_eq_right (by rw [erasHiN_pmf_zero, erasLoN_pmf_zero]; norm_num),
      erasHiN_pmf_zero, erasLoN_pmf_zero]
    norm_num
  have ht1 : tilt erasHiN erasLoN 1 = 1 / 2 := by
    rw [tilt, ite_eq_right (by rw [erasHiN_pmf_one, erasLoN_pmf_one]; norm_num),
      erasHiN_pmf_one, erasLoN_pmf_one]
    norm_num
  have ht2 : tilt erasHiN erasLoN 2 = 0 := by
    rw [tilt, ite_eq_right (by rw [erasHiN_pmf_two, erasLoN_pmf_two]; norm_num),
      erasHiN_pmf_two, erasLoN_pmf_two]
    norm_num
  have hm0 : (equalMixture erasHiN erasLoN).pmf 0 = 1 / 5 := by
    rw [equalMixture_pmf, erasHiN_pmf_zero, erasLoN_pmf_zero]; norm_num
  have hm1 : (equalMixture erasHiN erasLoN).pmf 1 = 1 / 5 := by
    rw [equalMixture_pmf, erasHiN_pmf_one, erasLoN_pmf_one]; norm_num
  have hm2 : (equalMixture erasHiN erasLoN).pmf 2 = 3 / 5 := by
    rw [equalMixture_pmf, erasHiN_pmf_two, erasLoN_pmf_two]; norm_num
  have hu0 : tiltU 0 = 0 := by
    unfold tiltU
    norm_num [Real.log_one]
  rw [binaryMI_eq_sum_tiltU, Fin.sum_univ_three, hm0, hm1, hm2, ht0, ht1, ht2]
  have hneg := tiltU_neg (1 / 2 : ℝ)
  linarith

/-! ## Closed forms for `tiltU` and the logarithms -/

theorem tiltU_three_fifths :
    tiltU (3 / 5) = (4 / 5) * Real.log (8 / 5) + (1 / 5) * Real.log (2 / 5) := by
  rw [tiltU, show (1 : ℝ) + 3 / 5 = 8 / 5 by norm_num,
    show (1 : ℝ) - 3 / 5 = 2 / 5 by norm_num,
    show (8 / 5 : ℝ) / 2 = 4 / 5 by norm_num,
    show (2 / 5 : ℝ) / 2 = 1 / 5 by norm_num]

theorem tiltU_three_tenths :
    tiltU (3 / 10) =
      (13 / 20) * Real.log (13 / 10) + (7 / 20) * Real.log (7 / 10) := by
  rw [tiltU, show (1 : ℝ) + 3 / 10 = 13 / 10 by norm_num,
    show (1 : ℝ) - 3 / 10 = 7 / 10 by norm_num,
    show (13 / 10 : ℝ) / 2 = 13 / 20 by norm_num,
    show (7 / 10 : ℝ) / 2 = 7 / 20 by norm_num]

theorem tiltU_one_half :
    tiltU (1 / 2) = (3 / 4) * Real.log (3 / 2) + (1 / 4) * Real.log (1 / 2) := by
  rw [tiltU, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num,
    show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]

theorem log_eight_fifths : Real.log (8 / 5) = 3 * Real.log 2 - Real.log 5 := by
  rw [show (8 / 5 : ℝ) = 2 ^ 3 / 5 by norm_num,
    Real.log_div (by positivity) (by norm_num), Real.log_pow]
  push_cast
  ring

theorem log_two_fifths : Real.log (2 / 5) = Real.log 2 - Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num)]

theorem log_thirteen_tenths :
    Real.log (13 / 10) = Real.log 13 - Real.log 2 - Real.log 5 := by
  rw [show (13 / 10 : ℝ) = 13 / (2 * 5) by norm_num,
    Real.log_div (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]
  ring

theorem log_seven_tenths :
    Real.log (7 / 10) = Real.log 7 - Real.log 2 - Real.log 5 := by
  rw [show (7 / 10 : ℝ) = 7 / (2 * 5) by norm_num,
    Real.log_div (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]
  ring

theorem log_three_halves : Real.log (3 / 2) = Real.log 3 - Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num)]

theorem log_half : Real.log (1 / 2) = -Real.log 2 := by
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]

/-! ## Rational bounds on the prime logarithms

Each bound comes from one near-power ratio `p ^ k ≈ 2 ^ m`: writing the
ratio's logarithm as `k * log p - m * log 2` and squeezing it with
`1 - 1/y ≤ log y ≤ y - 1`, plus the ten-digit bounds on `log 2`. -/

private theorem log_three_bounds :
    (1.09860 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.09863 := by
  have hup : Real.log (531441 / 524288 : ℝ) ≤ 0.01365 := by
    refine le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
  have hlo : (0.01345 : ℝ) ≤ Real.log (531441 / 524288 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 524288 / 531441 by norm_num)
    rw [show (524288 / 531441 : ℝ) = (531441 / 524288)⁻¹ by norm_num,
      Real.log_inv] at h
    linarith
  have heq : Real.log (531441 / 524288 : ℝ)
      = 12 * Real.log 3 - 19 * Real.log 2 := by
    rw [show (531441 : ℝ) = 3 ^ 12 by norm_num,
      show (524288 : ℝ) = 2 ^ 19 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_pow]
    push_cast
    ring
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private theorem log_five_bounds :
    (1.60934 : ℝ) < Real.log 5 ∧ Real.log 5 < 1.60954 := by
  have hup : Real.log (125 / 128 : ℝ) ≤ -0.02343 := by
    refine le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
  have hlo : (-0.024 : ℝ) ≤ Real.log (125 / 128 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 128 / 125 by norm_num)
    rw [show (128 / 125 : ℝ) = (125 / 128)⁻¹ by norm_num,
      Real.log_inv] at h
    linarith
  have heq : Real.log (125 / 128 : ℝ) = 3 * Real.log 5 - 7 * Real.log 2 := by
    rw [show (125 : ℝ) = 5 ^ 3 by norm_num,
      show (128 : ℝ) = 2 ^ 7 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_pow]
    push_cast
    ring
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private theorem log_seven_bounds :
    (1.94584 : ℝ) < Real.log 7 ∧ Real.log 7 < 1.94598 := by
  have hup : Real.log (16807 / 16384 : ℝ) ≤ 0.02582 := by
    refine le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
  have hlo : (0.02516 : ℝ) ≤ Real.log (16807 / 16384 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 16384 / 16807 by norm_num)
    rw [show (16384 / 16807 : ℝ) = (16807 / 16384)⁻¹ by norm_num,
      Real.log_inv] at h
    linarith
  have heq : Real.log (16807 / 16384 : ℝ)
      = 5 * Real.log 7 - 14 * Real.log 2 := by
    rw [show (16807 : ℝ) = 7 ^ 5 by norm_num,
      show (16384 : ℝ) = 2 ^ 14 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_pow]
    push_cast
    ring
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private theorem log_thirteen_bounds :
    (2.564948 : ℝ) < Real.log 13 ∧ Real.log 13 < 2.564950 := by
  have hup : Real.log (137858491849 / 137438953472 : ℝ) ≤ 0.003053 := by
    refine le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
  have hlo : (0.003043 : ℝ) ≤ Real.log (137858491849 / 137438953472 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 137438953472 / 137858491849 by norm_num)
    rw [show (137438953472 / 137858491849 : ℝ)
        = (137858491849 / 137438953472)⁻¹ by norm_num, Real.log_inv] at h
    linarith
  have heq : Real.log (137858491849 / 137438953472 : ℝ)
      = 10 * Real.log 13 - 37 * Real.log 2 := by
    rw [show (137858491849 : ℝ) = 13 ^ 10 by norm_num,
      show (137438953472 : ℝ) = 2 ^ 37 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_pow]
    push_cast
    ring
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-! ## The signed combination separates the pairs -/

/-- The signed combination `35 * I_noisy - 4 * I_clean` of note 000133
ranks the coin pair above the erasure pair, although each information
alone ranks them in the opposite order. -/
theorem signed_combination_separates :
    35 * binaryMI erasHiN erasLoN - 4 * binaryMI erasHi erasLo <
      35 * binaryMI coinHiN coinLoN - 4 * binaryMI coinHi coinLo := by
  rw [binaryMI_coin, binaryMI_coinN, binaryMI_erasure, binaryMI_erasureN,
    tiltU_three_fifths, tiltU_three_tenths, tiltU_one_half,
    log_eight_fifths, log_two_fifths, log_thirteen_tenths, log_seven_tenths,
    log_three_halves, log_half]
  linarith [log_three_bounds.1, log_three_bounds.2, log_five_bounds.1,
    log_five_bounds.2, log_seven_bounds.1, log_seven_bounds.2,
    log_thirteen_bounds.1, log_thirteen_bounds.2, Real.log_two_gt_d9,
    Real.log_two_lt_d9]

/-- Bit reading for the coin pair: the combination exceeds `1.18` bits
(the note's table value is `1.195`). -/
theorem coin_combination_gt :
    (1.18 : ℝ) * Real.log 2 <
      35 * binaryMI coinHiN coinLoN - 4 * binaryMI coinHi coinLo := by
  rw [binaryMI_coin, binaryMI_coinN, tiltU_three_fifths, tiltU_three_tenths,
    log_eight_fifths, log_two_fifths, log_thirteen_tenths, log_seven_tenths]
  linarith [log_five_bounds.1, log_five_bounds.2, log_seven_bounds.1,
    log_thirteen_bounds.1, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- Bit reading for the erasure pair: the combination is below `1.05`
bits (the note's table value is `1.042`). -/
theorem erasure_combination_lt :
    35 * binaryMI erasHiN erasLoN - 4 * binaryMI erasHi erasLo <
      (1.05 : ℝ) * Real.log 2 := by
  rw [binaryMI_erasure, binaryMI_erasureN, tiltU_one_half, log_three_halves,
    log_half]
  linarith [log_three_bounds.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

end MathEconLibTest.TiltIdentity
