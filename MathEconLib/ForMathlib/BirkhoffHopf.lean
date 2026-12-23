/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The Birkhoff-Hopf contraction in logs

For a finite nonzero measure `m` on `I` and a kernel `A : J → I → ℝ` whose entries lie between two
positive constants, the operator `v ↦ fun j ↦ log (∫ i, A j i * exp (v i) ∂m)` contracts the spread
(supremum minus infimum) of the difference of two bounded measurable functions. If every cross
ratio `A j i * A ℓ k / (A j k * A ℓ i)` is at most `q ^ 2`, a spread `s` becomes at most
`2 * log ((q * exp (s / 2) + 1) / (q + exp (s / 2)))`, which is at most `(q - 1) / (q + 1) * s`.

In terms of the positive functions `x = exp v` and `y = exp w`, the spread of `v - w` is Hilbert's
projective distance between `x` and `y`. The index types `I` and `J` are unrelated, so the finite
specialization covers rectangular matrices.

## Main definitions

* `MathEconLib.BirkhoffHopf.spread`: Supremum minus infimum of a function with bounded range.
* `MathEconLib.BirkhoffHopf.KernelBounds`: Measurable rows and uniform positive bounds.
* `MathEconLib.BirkhoffHopf.CrossRatioBound`: Every cross ratio is at most `q ^ 2`.
* `MathEconLib.BirkhoffHopf.logIntegral`: The log-integral operator.
* `MathEconLib.BirkhoffHopf.modulus`: The nonlinear bound on the output spread.

## Main statements

* `MathEconLib.BirkhoffHopf.isBounded_range_logIntegral`: The operator preserves bounded ranges.
* `MathEconLib.BirkhoffHopf.modulus_lt_linear`: The nonlinear bound is strictly below the linear
  bound when `1 < q` and the spread is positive.
* `MathEconLib.BirkhoffHopf.modulus_lt_two_mul_log`: The nonlinear bound stays below `2 * log q`.
* `MathEconLib.BirkhoffHopf.spread_logIntegral_sub_le` and
  `MathEconLib.BirkhoffHopf.spread_logIntegral_sub_le_linear`: The nonlinear and linear contraction
  estimates for positive kernels.
* `MathEconLib.BirkhoffHopf.spread_logMulVec_sub_le` and
  `MathEconLib.BirkhoffHopf.spread_logMulVec_sub_le_linear`: The same estimates for
  `log (A *ᵥ exp v)` with a positive rectangular matrix `A`.

## Implementation notes

The contraction theorems hold for every admissible `q`, not only the smallest one. They give upper
bounds on the contraction. The optimality of the coefficient `(q - 1) / (q + 1)` for the smallest
admissible `q` is not formalized.

The proof normalizes the weights `A j i * exp (w i)` in each row, so that any two rows average the
same function with values in `[0, 1]`. The cross-ratio hypothesis restricts the two averages, and
one scalar inequality bounds every pair of rows by the same number. No extremum has to be attained.

## References

* Garrett Birkhoff (1957), *Extensions of Jentzsch's Theorem*, *Transactions of the American
  Mathematical Society* **85**(1), 219–227, Section 4, Lemma 1.
  [DOI: 10.1090/S0002-9947-1957-0087058-6](https://doi.org/10.1090/S0002-9947-1957-0087058-6).
  The linear estimate, stated here in logs for uniformly positive kernels.
* Samuel N. Cohen and Eliana Fausti, *Hyperbolic contractivity and the Hilbert metric on probability
  measures*, Theorem 2.6 and Remark 4. [arXiv:2309.02413](https://arxiv.org/abs/2309.02413).
  The nonlinear estimate in terms of the hyperbolic tangent of a quarter of Hilbert's distance.
* Antoine Gautier and Francesco Tudisco (2019), *The contractivity of cone-preserving multilinear
  mappings*, Theorem 2.5. [arXiv:1808.04180](https://arxiv.org/abs/1808.04180).
  The Birkhoff-Hopf theorem in the projective metric, including the optimal constant.

## Tags

Birkhoff-Hopf theorem, Hilbert metric, projective metric, contraction, positive kernel, cross ratio
-/

@[expose] public noncomputable section

open MeasureTheory

namespace MathEconLib.BirkhoffHopf

variable {I J S : Type*}

/-! ## Definitions -/

/-- The spread of a real-valued function: its supremum minus its infimum when the range is bounded,
see `spread_eq_iSup_sub_iInf`. On an unbounded range `Metric.diam` returns zero, so statements about
`spread` are meaningful only for functions with bounded range. -/
def spread (v : S → ℝ) : ℝ :=
  Metric.diam (Set.range v)

/-- Regularity of a positive kernel: each row is measurable, and all entries lie between two
positive constants that do not depend on the row or the column. -/
def KernelBounds [MeasurableSpace I] (A : J → I → ℝ) : Prop :=
  (∀ j, Measurable (A j)) ∧ ∃ a b : ℝ, 0 < a ∧ ∀ j i, a ≤ A j i ∧ A j i ≤ b

/-- For a positive kernel `A`, `CrossRatioBound A q` means that every cross ratio
`A j i * A ℓ k / (A j k * A ℓ i)` is at most `q ^ 2`. The bound is `q ^ 2` rather than `q`, so the
contraction coefficient is `(q - 1) / (q + 1)`. -/
def CrossRatioBound (A : J → I → ℝ) (q : ℝ) : Prop :=
  ∀ (j ℓ : J) (i k : I), A j i * A ℓ k ≤ q ^ 2 * (A j k * A ℓ i)

/-- The log-integral operator `v ↦ log ∫ A j i * exp (v i) dm(i)`. The definition takes raw data.
For `KernelBounds A`, a finite nonzero measure and a bounded measurable `v`, the integrand is
integrable and the integral is positive. -/
def logIntegral [MeasurableSpace I] (m : Measure I) (A : J → I → ℝ) (v : I → ℝ) (j : J) : ℝ :=
  Real.log (∫ i, A j i * Real.exp (v i) ∂m)

/-- The nonlinear Birkhoff-Hopf bound on the output spread, as a function of the input spread `s`.
Only `1 ≤ q` and `0 ≤ s` arise in the contraction theorems. -/
def modulus (q s : ℝ) : ℝ :=
  2 * Real.log ((q * Real.exp (s / 2) + 1) / (q + Real.exp (s / 2)))

/-! ## Spread -/

theorem spread_nonneg (v : S → ℝ) : 0 ≤ spread v := by
  exact Metric.diam_nonneg

/-- On a bounded range, the spread is the supremum minus the infimum. -/
theorem spread_eq_iSup_sub_iInf {v : S → ℝ} (hv : Bornology.IsBounded (Set.range v)) :
    spread v = (⨆ s, v s) - ⨅ s, v s := by
  exact Real.diam_eq hv

/-- Any two values of a function with bounded range differ by at most its spread. -/
theorem abs_sub_le_spread {v : S → ℝ} (hv : Bornology.IsBounded (Set.range v)) (s t : S) :
    |v s - v t| ≤ spread v := by
  rw [← Real.dist_eq]
  exact Metric.dist_le_diam_of_mem hv (Set.mem_range_self s) (Set.mem_range_self t)

/-- A bound on all ordered differences bounds the spread. -/
theorem spread_le [Nonempty S] {v : S → ℝ} {c : ℝ} (h : ∀ s t, v s - v t ≤ c) :
    spread v ≤ c := by
  refine Metric.diam_le_of_forall_dist_le_of_nonempty (Set.range_nonempty v) ?_
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  rw [Real.dist_eq, abs_le]
  exact ⟨by simpa only [neg_sub] using neg_le_neg (h t s), h s t⟩

/-- A function with bounded range has zero spread exactly when it is constant. -/
theorem spread_eq_zero_iff {v : S → ℝ} (hv : Bornology.IsBounded (Set.range v)) :
    spread v = 0 ↔ ∀ s t, v s = v t := by
  constructor
  · intro h s t
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (h ▸ abs_sub_le_spread hv s t))
  · intro h
    refine le_antisymm (Metric.diam_le_of_forall_dist_le le_rfl ?_) (spread_nonneg v)
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    rw [h s t, dist_self]

private theorem isBounded_range_sub {v w : S → ℝ} (hv : Bornology.IsBounded (Set.range v))
    (hw : Bornology.IsBounded (Set.range w)) : Bornology.IsBounded (Set.range (v - w)) := by
  obtain ⟨a, ha⟩ := hv.bddBelow
  obtain ⟨b, hb⟩ := hv.bddAbove
  obtain ⟨c, hc⟩ := hw.bddBelow
  obtain ⟨d, hd⟩ := hw.bddAbove
  apply isBounded_iff_bddBelow_bddAbove.mpr
  constructor
  · refine ⟨a - d, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact sub_le_sub (ha (Set.mem_range_self s)) (hd (Set.mem_range_self s))
  · refine ⟨b - c, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact sub_le_sub (hb (Set.mem_range_self s)) (hc (Set.mem_range_self s))

/-! ## Positive log integrals -/

section LogIntegral

variable [MeasurableSpace I] {m : Measure I} {A : J → I → ℝ} {v : I → ℝ}

/-- Uniform positive bounds supply an admissible `q`, for example the ratio of the upper bound to
the lower bound. -/
theorem KernelBounds.exists_crossRatioBound (hA : KernelBounds A) :
    ∃ q : ℝ, 1 ≤ q ∧ CrossRatioBound A q := by
  obtain ⟨_, a, b, ha, hA⟩ := hA
  let q : ℝ := max 1 (b / a)
  have hq : 1 ≤ q := le_max_left _ _
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hb : b ≤ q * a := (div_le_iff₀ ha).mp (le_max_right _ _)
  refine ⟨q, hq, fun j ℓ i k ↦ ?_⟩
  have h₁ : A j i ≤ q * A j k :=
    (hA j i).2.trans (hb.trans (mul_le_mul_of_nonneg_left (hA j k).1 hq₀))
  have h₂ : A ℓ k ≤ q * A ℓ i :=
    (hA ℓ k).2.trans (hb.trans (mul_le_mul_of_nonneg_left (hA ℓ i).1 hq₀))
  calc
    A j i * A ℓ k ≤ (q * A j k) * (q * A ℓ i) :=
      mul_le_mul h₁ h₂ (ha.le.trans (hA ℓ k).1)
        (mul_nonneg hq₀ (ha.le.trans (hA j k).1))
    _ = q ^ 2 * (A j k * A ℓ i) := by ring

private theorem integrable_kernel_mul_exp [IsFiniteMeasure m] (hA : KernelBounds A)
    (hv : Measurable v) (bv : Bornology.IsBounded (Set.range v)) (j : J) :
    Integrable (fun i ↦ A j i * Real.exp (v i)) m := by
  obtain ⟨hAmeas, a, b, ha, hA⟩ := hA
  obtain ⟨β, hβ⟩ := bv.bddAbove
  have hmeas : Measurable (fun i ↦ A j i * Real.exp (v i)) := (hAmeas j).mul hv.exp
  refine Integrable.of_bound hmeas.aestronglyMeasurable (b * Real.exp β) (ae_of_all _ ?_)
  intro i
  have hAi : 0 ≤ A j i := ha.le.trans (hA j i).1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hAi (Real.exp_pos _).le)]
  exact mul_le_mul (hA j i).2 (Real.exp_le_exp.mpr (hβ (Set.mem_range_self i)))
    (Real.exp_pos _).le (hAi.trans (hA j i).2)

/-- The row integrals have uniform bounds with a strictly positive lower bound. -/
private theorem exists_bounds_integral_kernel_mul_exp [IsFiniteMeasure m] (hm : m ≠ 0)
    (hA : KernelBounds A) (hv : Measurable v) (bv : Bornology.IsBounded (Set.range v)) :
    ∃ l u : ℝ, 0 < l ∧ ∀ j, l ≤ (∫ i, A j i * Real.exp (v i) ∂m) ∧
      (∫ i, A j i * Real.exp (v i) ∂m) ≤ u := by
  have hInt := integrable_kernel_mul_exp (m := m) hA hv bv
  obtain ⟨_, a, b, ha, hab⟩ := hA
  obtain ⟨α, hα⟩ := bv.bddBelow
  obtain ⟨β, hβ⟩ := bv.bddAbove
  have : NeZero m := ⟨hm⟩
  have hmass : 0 < m.real Set.univ := measureReal_univ_pos
  refine ⟨m.real Set.univ * (a * Real.exp α), m.real Set.univ * (b * Real.exp β),
    mul_pos hmass (mul_pos ha (Real.exp_pos _)), fun j ↦ ?_⟩
  constructor
  · have hle : (∫ _ : I, a * Real.exp α ∂m) ≤ ∫ i, A j i * Real.exp (v i) ∂m :=
      integral_mono (integrable_const _) (hInt j) fun i ↦
        mul_le_mul (hab j i).1 (Real.exp_le_exp.mpr (hα (Set.mem_range_self i)))
          (Real.exp_pos _).le (ha.le.trans (hab j i).1)
    simpa only [integral_const, smul_eq_mul] using hle
  · have hle : (∫ i, A j i * Real.exp (v i) ∂m) ≤ ∫ _ : I, b * Real.exp β ∂m :=
      integral_mono (hInt j) (integrable_const _) fun i ↦
        mul_le_mul (hab j i).2 (Real.exp_le_exp.mpr (hβ (Set.mem_range_self i)))
          (Real.exp_pos _).le ((ha.le.trans (hab j i).1).trans (hab j i).2)
    simpa only [integral_const, smul_eq_mul] using hle

private theorem integral_kernel_mul_exp_pos [IsFiniteMeasure m] (hm : m ≠ 0) (hA : KernelBounds A)
    (hv : Measurable v) (bv : Bornology.IsBounded (Set.range v)) (j : J) :
    0 < ∫ i, A j i * Real.exp (v i) ∂m := by
  obtain ⟨_, _, hl, hbounds⟩ := exists_bounds_integral_kernel_mul_exp (m := m) hm hA hv bv
  exact hl.trans_le (hbounds j).1

/-- The log-integral operator maps bounded measurable functions to functions with bounded range. -/
theorem isBounded_range_logIntegral [IsFiniteMeasure m] (hm : m ≠ 0) (hA : KernelBounds A)
    (hv : Measurable v) (bv : Bornology.IsBounded (Set.range v)) :
    Bornology.IsBounded (Set.range (logIntegral m A v)) := by
  obtain ⟨l, u, hl, hbounds⟩ := exists_bounds_integral_kernel_mul_exp (m := m) hm hA hv bv
  refine (isCompact_Icc (a := Real.log l) (b := Real.log u)).isBounded.subset ?_
  rintro _ ⟨j, rfl⟩
  obtain ⟨hjl, hju⟩ := hbounds j
  exact ⟨Real.log_le_log hl hjl, Real.log_le_log (hl.trans_le hjl) hju⟩

end LogIntegral

/-! ## The scalar bound -/

@[simp]
theorem modulus_zero (q : ℝ) : modulus q 0 = 0 := by
  simp [modulus]

@[simp]
theorem modulus_one (s : ℝ) : modulus 1 s = 0 := by
  simp [modulus, add_comm]

private theorem ratio_le_sq {q u p r : ℝ} (hq : 1 ≤ q) (hu : 1 ≤ u) (hr : 0 ≤ r)
    (hpr : p * (1 - r) ≤ q ^ 2 * (r * (1 - p))) :
    (1 + (u ^ 2 - 1) * p) / (1 + (u ^ 2 - 1) * r) ≤ ((q * u + 1) / (q + u)) ^ 2 := by
  let B (t : ℝ) := 1 + (u ^ 2 - 1) * t
  let D := 1 + (q ^ 2 - 1) * r
  have hq₂ : 0 ≤ q ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ hq)
  have hu₂ : 0 ≤ u ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ hu)
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hq₂ hr)
  have hBr : 0 < B r := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hu₂ hr)
  have hsum : 0 < q + u := add_pos (zero_lt_one.trans_le hq) (zero_lt_one.trans_le hu)
  have hDp : D * p ≤ q ^ 2 * r := by
    dsimp [D]
    nlinarith only [hpr]
  have hDB : D * B p ≤ 1 + (q ^ 2 * u ^ 2 - 1) * r := calc
    D * B p = D + (u ^ 2 - 1) * (D * p) := by dsimp [B]; ring
    _ ≤ D + (u ^ 2 - 1) * (q ^ 2 * r) := by gcongr
    _ = 1 + (q ^ 2 * u ^ 2 - 1) * r := by dsimp [D]; ring
  have hsq : (q * u + 1) ^ 2 * B r * D - (q + u) ^ 2 * (1 + (q ^ 2 * u ^ 2 - 1) * r) =
      (q ^ 2 - 1) * (u ^ 2 - 1) * ((q * u + 1) * r - 1) ^ 2 := by
    dsimp [B, D]
    ring
  have hcleared : (q + u) ^ 2 * (1 + (q ^ 2 * u ^ 2 - 1) * r) ≤ (q * u + 1) ^ 2 * B r * D := by
    apply sub_nonneg.mp
    rw [hsq]
    exact mul_nonneg (mul_nonneg hq₂ hu₂) (sq_nonneg _)
  change B p / B r ≤ ((q * u + 1) / (q + u)) ^ 2
  rw [div_pow]
  apply (div_le_div_iff₀ hBr (pow_pos hsum 2)).2
  apply (mul_le_mul_iff_left₀ hD).1
  calc
    B p * (q + u) ^ 2 * D = (q + u) ^ 2 * (D * B p) := by ring
    _ ≤ (q + u) ^ 2 * (1 + (q ^ 2 * u ^ 2 - 1) * r) :=
      mul_le_mul_of_nonneg_left hDB (sq_nonneg _)
    _ ≤ (q * u + 1) ^ 2 * B r * D := hcleared

private theorem log_sub_log_le_modulus {q s p r : ℝ} (hq : 1 ≤ q) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (hr : 0 ≤ r) (hpr : p * (1 - r) ≤ q ^ 2 * (r * (1 - p))) :
    Real.log (1 + (Real.exp s - 1) * p) - Real.log (1 + (Real.exp s - 1) * r) ≤ modulus q s := by
  let u := Real.exp (s / 2)
  have hu : 1 ≤ u := Real.one_le_exp_iff.mpr (div_nonneg hs (by norm_num))
  have hsq : u ^ 2 = Real.exp s := by
    dsimp [u]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hratio := ratio_le_sq hq hu hr hpr
  rw [hsq] at hratio
  have he : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs)
  have hp' : 0 < 1 + (Real.exp s - 1) * p :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg he hp)
  have hr' : 0 < 1 + (Real.exp s - 1) * r :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg he hr)
  rw [← Real.log_div hp'.ne' hr'.ne', modulus]
  simpa only [Real.log_pow, Nat.cast_two] using Real.log_le_log (div_pos hp' hr') hratio

/-- The derivative of the scalar bound for a positive cross-ratio parameter. -/
private theorem hasDerivAt_modulus {q : ℝ} (hq : 0 < q) (t : ℝ) :
    HasDerivAt (modulus q) ((q ^ 2 - 1) * Real.exp (t / 2) /
      ((q * Real.exp (t / 2) + 1) * (q + Real.exp (t / 2)))) t := by
  have ht : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have hexp := ht.exp
  have hnum := (hexp.const_mul q).add_const (1 : ℝ)
  have hden := hexp.const_add q
  have hn : 0 < q * Real.exp (t / 2) + 1 :=
    add_pos (mul_pos hq (Real.exp_pos _)) zero_lt_one
  have hd : 0 < q + Real.exp (t / 2) := add_pos hq (Real.exp_pos _)
  have h := ((hnum.div hden hd.ne').log (div_pos hn hd).ne').const_mul (2 : ℝ)
  change HasDerivAt (modulus q) _ t at h
  convert h using 1
  simp only [Pi.div_apply]
  field_simp [hn.ne', hd.ne']
  ring

/-- For `1 < q` and a positive spread, the nonlinear bound is strictly below the linear bound. -/
theorem modulus_lt_linear {q s : ℝ} (hq : 1 < q) (hs : 0 < s) :
    modulus q s < (q - 1) / (q + 1) * s := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (modulus q) _ hs
    (fun t _ ↦ (hasDerivAt_modulus hq₀ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_modulus hq₀ t)
  rw [modulus_zero, sub_zero, sub_zero] at hslope
  apply (div_lt_iff₀ hs).mp
  rw [← hslope]
  let u := Real.exp (t / 2)
  change (q ^ 2 - 1) * u / ((q * u + 1) * (q + u)) < (q - 1) / (q + 1)
  have hu : 1 < u := Real.one_lt_exp_iff.mpr (half_pos ht.1)
  have hu₀ : 0 < u := zero_lt_one.trans hu
  have hden : 0 < (q * u + 1) * (q + u) :=
    mul_pos (add_pos (mul_pos hq₀ hu₀) zero_lt_one) (add_pos hq₀ hu₀)
  have hprod : (q + 1) ^ 2 * u < (q * u + 1) * (q + u) := by
    apply sub_pos.mp
    calc
      (q * u + 1) * (q + u) - (q + 1) ^ 2 * u = q * (u - 1) ^ 2 := by ring
      _ > 0 := mul_pos hq₀ (pow_pos (sub_pos.mpr hu) 2)
  apply (div_lt_div_iff₀ hden (add_pos hq₀ zero_lt_one)).2
  calc
    (q ^ 2 - 1) * u * (q + 1) = (q - 1) * ((q + 1) ^ 2 * u) := by ring
    _ < (q - 1) * ((q * u + 1) * (q + u)) := mul_lt_mul_of_pos_left hprod (sub_pos.mpr hq)

private theorem modulus_le_linear {q s : ℝ} (hq : 1 ≤ q) (hs : 0 ≤ s) :
    modulus q s ≤ (q - 1) / (q + 1) * s := by
  rcases hq.eq_or_lt with hq' | hq'
  · subst q
    simp
  rcases hs.eq_or_lt with hs' | hs'
  · subst s
    simp
  exact (modulus_lt_linear hq' hs').le

/-- For `1 < q`, the nonlinear bound stays strictly below `2 * log q`, however large the input
spread. The comparison holds for every real argument, although only nonnegative arguments are
spreads. -/
theorem modulus_lt_two_mul_log {q : ℝ} (hq : 1 < q) (s : ℝ) : modulus q s < 2 * Real.log q := by
  let z := Real.exp (s / 2)
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hz : 0 < z := Real.exp_pos _
  have hden : 0 < q + z := add_pos hq₀ hz
  have hnum : 0 < q * z + 1 := add_pos (mul_pos hq₀ hz) zero_lt_one
  have hlt : q * z + 1 < q * (q + z) := calc
    q * z + 1 < q * z + q * q := add_lt_add_right (one_lt_mul_of_lt_of_le hq hq.le) _
    _ = q * (q + z) := by ring
  change 2 * Real.log ((q * z + 1) / (q + z)) < 2 * Real.log q
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos hnum hden) ((div_lt_iff₀ hden).mpr hlt)) (by norm_num)

/-! ## Contraction for positive kernels -/

section RowMeans

variable [MeasurableSpace I] {m : Measure I} {A : J → I → ℝ} {q : ℝ}

/-- A measurable factor valued in the unit interval preserves integrability. -/
private theorem integrable_mul_unit {f ξ : I → ℝ} (hf : Integrable f m)
    (hξm : Measurable ξ) (hξ : ∀ i, ξ i ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun i ↦ f i * ξ i) m := by
  refine hf.mul_bdd (c := 1) hξm.aestronglyMeasurable (ae_of_all m fun i ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hξ i).1]
  exact (hξ i).2

/-- The normalized mean of a function valued in the unit interval stays in that interval. -/
private theorem row_mean_mem {f ξ : I → ℝ} (hf : Integrable f m) (hf₀ : ∀ i, 0 ≤ f i)
    (hmass : 0 < ∫ i, f i ∂m) (hξm : Measurable ξ)
    (hξ : ∀ i, ξ i ∈ Set.Icc (0 : ℝ) 1) :
    ((∫ i, f i * ξ i ∂m) / (∫ i, f i ∂m)) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (integral_nonneg fun i ↦ mul_nonneg (hf₀ i) (hξ i).1) hmass.le, ?_⟩
  exact (div_le_one hmass).mpr (integral_mono (integrable_mul_unit hf hξm hξ) hf
    fun i ↦ mul_le_of_le_one_right (hf₀ i) (hξ i).2)

/-- The cross-ratio bound controls the odds of two normalized row means. -/
private theorem row_mean_odds_le {ξ : I → ℝ} (hInt : ∀ j, Integrable (A j) m)
    (hmass : ∀ j, 0 < ∫ i, A j i ∂m) (hr : CrossRatioBound A q)
    (hξm : Measurable ξ) (hξ : ∀ i, ξ i ∈ Set.Icc (0 : ℝ) 1) (j ℓ : J) :
    let p t := (∫ i, A t i * ξ i ∂m) / (∫ i, A t i ∂m)
    p j * (1 - p ℓ) ≤ q ^ 2 * (p ℓ * (1 - p j)) := by
  dsimp only
  let mass t := ∫ i, A t i ∂m
  let a t i := A t i * ξ i
  let b t i := A t i * (1 - ξ i)
  have ha (t : J) : Integrable (a t) m := integrable_mul_unit (hInt t) hξm hξ
  have hb (t : J) : Integrable (b t) m :=
    integrable_mul_unit (hInt t) (hξm.const_sub 1)
      (fun i ↦ ⟨sub_nonneg.mpr (hξ i).2, sub_le_self _ (hξ i).1⟩)
  -- Integrate the cross-ratio inequality in the two column variables successively.
  have hinner (i : I) :
      a j i * (∫ k, b ℓ k ∂m) ≤ (q ^ 2 * a ℓ i) * (∫ k, b j k ∂m) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono ((hb ℓ).const_mul _) ((hb j).const_mul _) fun k ↦ ?_
    calc
      a j i * b ℓ k = (A j i * A ℓ k) * (ξ i * (1 - ξ k)) := by
        dsimp only [a, b]
        ring
      _ ≤ (q ^ 2 * (A j k * A ℓ i)) * (ξ i * (1 - ξ k)) :=
        mul_le_mul_of_nonneg_right (hr j ℓ i k)
          (mul_nonneg (hξ i).1 (sub_nonneg.mpr (hξ k).2))
      _ = (q ^ 2 * a ℓ i) * b j k := by
        dsimp only [a, b]
        ring
  have hprod := integral_mono ((ha j).mul_const (∫ k, b ℓ k ∂m))
    (((ha ℓ).const_mul (q ^ 2)).mul_const (∫ k, b j k ∂m)) hinner
  simp only [integral_mul_const, integral_const_mul, mul_assoc] at hprod
  have hcompl (t : J) : 1 - (∫ i, a t i ∂m) / mass t = (∫ i, b t i ∂m) / mass t := by
    have hsub : (∫ i, b t i ∂m) = mass t - ∫ i, a t i ∂m := by
      simpa only [b, a, mul_sub, mul_one] using integral_sub (hInt t) (ha t)
    rw [hsub, sub_div, div_self (hmass t).ne']
  change (∫ i, a j i ∂m) / mass j * (1 - (∫ i, a ℓ i ∂m) / mass ℓ) ≤
    q ^ 2 * ((∫ i, a ℓ i ∂m) / mass ℓ * (1 - (∫ i, a j i ∂m) / mass j))
  rw [hcompl ℓ, hcompl j, div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc,
    mul_comm (mass ℓ) (mass j)]
  exact (div_le_div_iff_of_pos_right (mul_pos (hmass j) (hmass ℓ))).mpr hprod

variable [IsFiniteMeasure m] {v : I → ℝ}

/-- Adding a constant to the input adds the same constant to each log integral. -/
private theorem logIntegral_add_const (hm : m ≠ 0) (hA : KernelBounds A) (hv : Measurable v)
    (bv : Bornology.IsBounded (Set.range v)) (c : ℝ) (j : J) :
    logIntegral m A (fun i ↦ v i + c) j = logIntegral m A v j + c := by
  simp only [logIntegral, Real.exp_add, ← mul_assoc, integral_mul_const]
  rw [Real.log_mul (integral_kernel_mul_exp_pos hm hA hv bv j).ne' (Real.exp_pos c).ne',
    Real.log_exp]

end RowMeans

section Kernel

variable [MeasurableSpace I] [Nonempty J] {m : Measure I} [IsFiniteMeasure m] {A : J → I → ℝ}
  {q : ℝ} {v w : I → ℝ}

/-- **Birkhoff-Hopf contraction in logs, nonlinear form.** If every cross ratio of a uniformly
positive bounded kernel is at most `q ^ 2`, the log-integral operator maps two bounded measurable
functions whose difference has spread `s` to functions whose difference has spread at most
`modulus q s`. -/
theorem spread_logIntegral_sub_le (hm : m ≠ 0) (hA : KernelBounds A) (hq : 1 ≤ q)
    (hr : CrossRatioBound A q) (hv : Measurable v) (hw : Measurable w)
    (bv : Bornology.IsBounded (Set.range v)) (bw : Bornology.IsBounded (Set.range w)) :
    spread (logIntegral m A v - logIntegral m A w) ≤ modulus q (spread (v - w)) := by
  let _ : NeZero m := ⟨hm⟩
  let _ : Nonempty I := m.nonempty_of_neZero
  have bh := isBounded_range_sub bv bw
  let s := spread (v - w)
  have hs : 0 ≤ s := spread_nonneg _
  apply spread_le
  change ∀ j ℓ, (logIntegral m A v j - logIntegral m A w j) -
    (logIntegral m A v ℓ - logIntegral m A w ℓ) ≤ modulus q s
  by_cases hs₀ : s = 0
  · obtain ⟨i₀⟩ := ‹Nonempty I›
    have hconst := (spread_eq_zero_iff bh).mp hs₀
    let c := v i₀ - w i₀
    have hv_eq : v = fun i ↦ w i + c := by
      funext i
      exact sub_eq_iff_eq_add'.mp (hconst i i₀)
    intro j ℓ
    rw [hs₀, modulus_zero, hv_eq]
    simp only [logIntegral_add_const hm hA hw bw, add_sub_cancel_left, sub_self, le_refl]
  · let L := ⨅ i, v i - w i
    let scale := Real.exp s - 1
    let ξ (i : I) := (Real.exp (v i - w i - L) - 1) / scale
    have hscale : 0 < scale := sub_pos.mpr (Real.one_lt_exp_iff.mpr (hs.lt_of_ne' hs₀))
    have hξm : Measurable ξ := (((hv.sub hw).sub_const L).exp.sub_const 1).div_const scale
    have hξ (i : I) : ξ i ∈ Set.Icc (0 : ℝ) 1 := by
      have hlo : L ≤ v i - w i := ciInf_le bh.bddBelow i
      have hhi : v i - w i - L ≤ s := by
        dsimp only [s]
        rw [spread_eq_iSup_sub_iInf bh]
        exact sub_le_sub_right (le_ciSup bh.bddAbove i) L
      exact ⟨div_nonneg (sub_nonneg.mpr (Real.one_le_exp (sub_nonneg.mpr hlo))) hscale.le,
        (div_le_one hscale).mpr (sub_le_sub_right (Real.exp_le_exp.mpr hhi) 1)⟩
    let f (j : J) (i : I) := A j i * Real.exp (w i)
    let mass (j : J) := ∫ i, f j i ∂m
    let p (j : J) := (∫ i, f j i * ξ i ∂m) / mass j
    have hf (j : J) : Integrable (f j) m := integrable_kernel_mul_exp hA hw bw j
    have hmass (j : J) : 0 < mass j := integral_kernel_mul_exp_pos hm hA hw bw j
    have hf₀ (j : J) (i : I) : 0 ≤ f j i := by
      obtain ⟨_, a, _, ha, hab⟩ := hA
      exact mul_nonneg (ha.le.trans (hab j i).1) (Real.exp_pos _).le
    have hp (j : J) : p j ∈ Set.Icc (0 : ℝ) 1 :=
      row_mean_mem (hf j) (hf₀ j) (hmass j) hξm hξ
    have hcross : CrossRatioBound f q := by
      intro j ℓ i k
      calc
        f j i * f ℓ k = (A j i * A ℓ k) * (Real.exp (w i) * Real.exp (w k)) := by
          dsimp only [f]
          ring
        _ ≤ (q ^ 2 * (A j k * A ℓ i)) * (Real.exp (w i) * Real.exp (w k)) :=
          mul_le_mul_of_nonneg_right (hr j ℓ i k) (mul_nonneg (Real.exp_pos _).le
            (Real.exp_pos _).le)
        _ = q ^ 2 * (f j k * f ℓ i) := by
          dsimp only [f]
          ring
    -- Express each row integral in terms of its normalized mean.
    have hweight (i : I) : 1 + scale * ξ i = Real.exp (v i - w i - L) := by
      dsimp only [ξ]
      rw [mul_div_cancel₀ _ hscale.ne', add_sub_cancel]
    have hrow (j : J) :
        (∫ i, A j i * Real.exp (v i) ∂m) = Real.exp L * mass j * (1 + scale * p j) := by
      have hpoint (i : I) : A j i * Real.exp (v i) =
          Real.exp L * (f j i + scale * (f j i * ξ i)) := by
        have hexp : Real.exp (v i) = Real.exp L * Real.exp (w i) * (1 + scale * ξ i) := by
          rw [hweight, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        dsimp only [f]
        ring
      have hInt := integrable_mul_unit (hf j) hξm hξ
      simp_rw [hpoint]
      rw [integral_const_mul, integral_add (hf j) (hInt.const_mul scale), integral_const_mul]
      change Real.exp L * (mass j + scale * (∫ i, f j i * ξ i ∂m)) =
        Real.exp L * mass j * (1 + scale * ((∫ i, f j i * ξ i ∂m) / mass j))
      rw [mul_assoc, mul_add (mass j), mul_one, mul_left_comm (mass j) scale,
        mul_div_cancel₀ _ (hmass j).ne']
    have hlog (j : J) : logIntegral m A v j - logIntegral m A w j =
        L + Real.log (1 + scale * p j) := by
      have hpos : 0 < 1 + scale * p j :=
        add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hscale.le (hp j).1)
      unfold logIntegral
      rw [hrow j, Real.log_mul (mul_pos (Real.exp_pos _) (hmass j)).ne' hpos.ne',
        Real.log_mul (Real.exp_pos _).ne' (hmass j).ne', Real.log_exp]
      change L + Real.log (mass j) + Real.log (1 + scale * p j) - Real.log (mass j) =
        L + Real.log (1 + scale * p j)
      ring
    intro j ℓ
    rw [hlog j, hlog ℓ, add_sub_add_left_eq_sub]
    exact log_sub_log_le_modulus hq hs (hp j).1 (hp ℓ).1
      (row_mean_odds_le hf hmass hcross hξm hξ j ℓ)

/-- **Birkhoff-Hopf contraction in logs, linear form.** If every cross ratio of a uniformly positive
bounded kernel is at most `q ^ 2`, the log-integral operator contracts the spread of the difference
of two bounded measurable functions by the factor `(q - 1) / (q + 1)`. -/
theorem spread_logIntegral_sub_le_linear (hm : m ≠ 0) (hA : KernelBounds A) (hq : 1 ≤ q)
    (hr : CrossRatioBound A q) (hv : Measurable v) (hw : Measurable w)
    (bv : Bornology.IsBounded (Set.range v)) (bw : Bornology.IsBounded (Set.range w)) :
    spread (logIntegral m A v - logIntegral m A w) ≤ (q - 1) / (q + 1) * spread (v - w) := by
  exact (spread_logIntegral_sub_le hm hA hq hr hv hw bv bw).trans
    (modulus_le_linear hq (spread_nonneg _))

end Kernel

/-! ## Contraction for positive matrices -/

section Matrix

/-- A positive matrix on finite index types has uniform positive entry bounds. -/
private theorem kernelBounds_of_finite [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    [MeasurableSpace I] [MeasurableSingletonClass I] {A : J → I → ℝ}
    (hA : ∀ j i, 0 < A j i) : KernelBounds A := by
  let entries (p : J × I) := A p.1 p.2
  have hmin := Finite.isLeast_ciInf entries
  have hmax := Finite.isGreatest_ciSup entries
  obtain ⟨p, hp⟩ := hmin.1
  refine ⟨fun j ↦ measurable_of_finite (A j), (⨅ p, entries p), (⨆ p, entries p), ?_, ?_⟩
  · rw [← hp]
    exact hA p.1 p.2
  · exact fun j i ↦ ⟨hmin.2 (Set.mem_range_self (j, i)), hmax.2 (Set.mem_range_self (j, i))⟩

/-- Under counting measure, a row log integral is the log of the corresponding matrix product. -/
private theorem log_mulVec_eq_logIntegral_count [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (A : Matrix J I ℝ) (v : I → ℝ) (j : J) :
    Real.log (A.mulVec (Real.exp ∘ v) j) = logIntegral Measure.count A v j := by
  simp only [Matrix.mulVec_apply_eq_sum, Function.comp_apply, logIntegral, integral_count]

variable [Fintype I] [Nonempty I] [Finite J] [Nonempty J] {A : Matrix J I ℝ} {q : ℝ}

/-- **Birkhoff-Hopf contraction for a positive rectangular matrix, nonlinear form.** Rows are
indexed by `J` and columns by `I`. If every cross ratio of `A` is at most `q ^ 2`, the spread of
`log (A *ᵥ exp v) - log (A *ᵥ exp w)` over the rows is at most `modulus q s`, where `s` is the
spread of `v - w` over the columns. -/
theorem spread_logMulVec_sub_le (hA : ∀ j i, 0 < A j i) (hq : 1 ≤ q) (hr : CrossRatioBound A q)
    (v w : I → ℝ) :
    spread (fun j ↦ Real.log (A.mulVec (Real.exp ∘ v) j) -
      Real.log (A.mulVec (Real.exp ∘ w) j)) ≤ modulus q (spread (v - w)) := by
  let _ : MeasurableSpace I := ⊤
  simpa only [log_mulVec_eq_logIntegral_count, Pi.sub_def] using
    spread_logIntegral_sub_le Measure.count_ne_zero'' (kernelBounds_of_finite hA) hq hr
      (measurable_of_finite v) (measurable_of_finite w)
      (Set.finite_range v).isBounded (Set.finite_range w).isBounded

/-- **Birkhoff-Hopf contraction for a positive rectangular matrix, linear form.** If every cross
ratio of `A` is at most `q ^ 2`, the spread of `log (A *ᵥ exp v) - log (A *ᵥ exp w)` over the rows
is at most `(q - 1) / (q + 1)` times the spread of `v - w` over the columns. -/
theorem spread_logMulVec_sub_le_linear (hA : ∀ j i, 0 < A j i) (hq : 1 ≤ q)
    (hr : CrossRatioBound A q) (v w : I → ℝ) :
    spread (fun j ↦ Real.log (A.mulVec (Real.exp ∘ v) j) -
      Real.log (A.mulVec (Real.exp ∘ w) j)) ≤ (q - 1) / (q + 1) * spread (v - w) := by
  let _ : MeasurableSpace I := ⊤
  simpa only [log_mulVec_eq_logIntegral_count, Pi.sub_def] using
    spread_logIntegral_sub_le_linear Measure.count_ne_zero'' (kernelBounds_of_finite hA) hq hr
      (measurable_of_finite v) (measurable_of_finite w)
      (Set.finite_range v).isBounded (Set.finite_range w).isBounded

end Matrix

end MathEconLib.BirkhoffHopf
