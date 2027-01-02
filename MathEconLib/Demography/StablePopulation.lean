/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stable populations: the Euler–Lotka equation and old-age dependency

Following Sharpe and Lotka (1911) and Leslie (1945), a population is divided into finitely many
age classes `0, …, n - 1`. In each period, class `a` has fertility `F a`, the number of newborns per
member, and survives to class `a + 1` with probability `s a`. The Leslie update `leslieStep n F s`
sends an age vector `N` to the vector with births `∑ a < n, F a * N a` in class zero and `s i * N i`
in class `i + 1`. Survivorship `survivorship s a` is the probability of surviving from birth to age
`a`.

A *balanced growth path* with gross growth factor `λ` is an age vector that the Leslie update
multiplies by `λ` in every class below `n`. The results are:

* the age structure on a balanced growth path is determined by survival and growth alone: it is
  proportional to `survivorship s a * λ⁻¹ ^ a`;
* this vector grows at factor `λ > 0` exactly when the Euler–Lotka equation
  `∑ a < n, F a * survivorship s a * λ⁻¹ ^ (a + 1) = 1` holds;
* with nonnegative net maternity and at least one positive term, the Euler–Lotka equation has a
  unique positive root, the intrinsic growth factor;
* the intrinsic growth factor exceeds, equals or falls short of one exactly when the net
  reproduction rate `∑ a < n, F a * survivorship s a` does;
* in the stable age structure, the ratio of an older age group to a younger one is strictly
  decreasing in the growth factor. In particular, slower population growth raises the stable
  old-age dependency ratio, and a balanced pay-as-you-go pension with a fixed contribution rate
  pays a strictly lower replacement rate.

The variable `x = λ⁻¹` turns the Euler–Lotka sum into a polynomial with nonnegative coefficients and
zero constant term, so existence follows from the intermediate value theorem on an explicit interval
and uniqueness from strict monotonicity. No Perron–Frobenius theorem is used, and the Leslie matrix
need not be primitive. Convergence of arbitrary initial populations to the stable structure, which
does need primitivity (Lopez's strong ergodic theorem), is not claimed.

## Main statements

* `eq_mul_stableAgeVector_of_isBalancedGrowth`: balanced growth determines the age structure.
* `isBalancedGrowth_stableAgeVector_iff`: the stable vector grows at `λ` iff Euler–Lotka holds.
* `existsUnique_lotkaSum_inv_eq_one`: the intrinsic growth factor exists and is unique.
* `one_lt_iff_one_lt_netReproduction`, `eq_one_iff_netReproduction_eq_one`,
  `lt_one_iff_netReproduction_lt_one`: growth versus the net reproduction rate.
* `ageRatio_strictAntiOn`: older-to-younger ratios fall as growth rises.
* `replacementRate_strictMonoOn`: the balanced pay-as-you-go replacement rate rises with growth.

## References

F. R. Sharpe and Alfred J. Lotka (1911), *A Problem in Age-Distribution*, *Philosophical
Magazine* **21**(124), 435–438.
[DOI: 10.1080/14786440408637050](https://doi.org/10.1080/14786440408637050).

P. H. Leslie (1945), *On the Use of Matrices in Certain Population Mathematics*, *Biometrika*
**33**(3), 183–212. [DOI: 10.1093/biomet/33.3.183](https://doi.org/10.1093/biomet/33.3.183).

Nathan Keyfitz and Hal Caswell (2005), *Applied Mathematical Demography*, 3rd ed., Springer,
chapters 4–5 and 7. [DOI: 10.1007/b139042](https://doi.org/10.1007/b139042).

## Tags

demography, stable population, Leslie matrix, Euler–Lotka equation, dependency ratio, pensions
-/

@[expose] public section

namespace MathEconLib.Demography

open Finset

/-- Survivorship from birth to age `a` when `s i` is the survival probability from age `i` to age
`i + 1`. -/
def survivorship (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | a + 1 => survivorship s a * s a

@[simp] theorem survivorship_zero (s : ℕ → ℝ) : survivorship s 0 = 1 := rfl

@[simp] theorem survivorship_succ (s : ℕ → ℝ) (a : ℕ) :
    survivorship s (a + 1) = survivorship s a * s a := rfl

/-- The Leslie update on age vectors with classes `0, …, n - 1`: births enter class zero and
survivors of class `i` enter class `i + 1`. Values at ages `n` and above are not used by the
statements below. -/
def leslieStep (n : ℕ) (F s N : ℕ → ℝ) : ℕ → ℝ
  | 0 => ∑ a ∈ range n, F a * N a
  | i + 1 => s i * N i

/-- An age vector `N` is on a balanced growth path with factor `λ` if the Leslie update multiplies
every class below `n` by `λ`. -/
def IsBalancedGrowth (n : ℕ) (F s : ℕ → ℝ) (lam : ℝ) (N : ℕ → ℝ) : Prop :=
  ∀ i < n, leslieStep n F s N i = lam * N i

/-- The stable age vector at growth factor `λ`, normalized to one newborn. -/
noncomputable def stableAgeVector (s : ℕ → ℝ) (lam : ℝ) (a : ℕ) : ℝ :=
  survivorship s a * lam⁻¹ ^ a

/-- The Euler–Lotka sum in the discount variable `x = λ⁻¹`. -/
def lotkaSum (n : ℕ) (F s : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ a ∈ range n, F a * survivorship s a * x ^ (a + 1)

/-- The net reproduction rate: expected lifetime births per newborn. -/
def netReproduction (n : ℕ) (F s : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range n, F a * survivorship s a

theorem lotkaSum_one (n : ℕ) (F s : ℕ → ℝ) : lotkaSum n F s 1 = netReproduction n F s := by
  simp [lotkaSum, netReproduction]

theorem lotkaSum_zero (n : ℕ) (F s : ℕ → ℝ) : lotkaSum n F s 0 = 0 := by
  simp [lotkaSum]

/-- On a balanced growth path with nonzero growth factor, the age structure is proportional to the
stable age vector. Survival and growth determine it; fertility enters only through `λ`. -/
theorem eq_mul_stableAgeVector_of_isBalancedGrowth {n : ℕ} {F s N : ℕ → ℝ} {lam : ℝ}
    (hlam : lam ≠ 0) (h : IsBalancedGrowth n F s lam N) :
    ∀ a < n, N a = N 0 * stableAgeVector s lam a := by
  intro a
  induction a with
  | zero => intro _; simp [stableAgeVector]
  | succ a ih =>
    intro ha
    have hstep := h (a + 1) ha
    have hprev := ih (by omega)
    simp only [leslieStep] at hstep
    simp only [stableAgeVector, survivorship_succ, pow_succ] at hprev ⊢
    have hN : N (a + 1) = lam⁻¹ * (s a * N a) := by
      rw [hstep]; field_simp
    rw [hN, hprev]
    ring

/-- The stable age vector grows by `λ` in every class above zero, whatever the fertilities. -/
theorem leslieStep_stableAgeVector_succ (n : ℕ) (F s : ℕ → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (i : ℕ) :
    leslieStep n F s (stableAgeVector s lam) (i + 1) = lam * stableAgeVector s lam (i + 1) := by
  simp only [leslieStep, stableAgeVector, survivorship_succ, pow_succ]
  field_simp

/-- The stable age vector is on a balanced growth path with factor `λ ≠ 0` exactly when `λ` solves
the Euler–Lotka equation. -/
theorem isBalancedGrowth_stableAgeVector_iff {n : ℕ} (hn : 0 < n) (F s : ℕ → ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) :
    IsBalancedGrowth n F s lam (stableAgeVector s lam) ↔ lotkaSum n F s lam⁻¹ = 1 := by
  have hsum : lotkaSum n F s lam⁻¹ =
      lam⁻¹ * leslieStep n F s (stableAgeVector s lam) 0 := by
    simp only [lotkaSum, leslieStep, stableAgeVector, mul_sum, pow_succ]
    refine sum_congr rfl fun a _ => ?_
    ring
  constructor
  · intro h
    rw [hsum, h 0 hn]
    simp [stableAgeVector, hlam]
  · intro h i hi
    cases i with
    | zero =>
      have h0 : lam⁻¹ * leslieStep n F s (stableAgeVector s lam) 0 = 1 := hsum ▸ h
      have : leslieStep n F s (stableAgeVector s lam) 0 = lam := by
        field_simp at h0; linarith
      simp [this, stableAgeVector]
    | succ i => exact leslieStep_stableAgeVector_succ n F s hlam i

private theorem continuous_lotkaSum (n : ℕ) (F s : ℕ → ℝ) : Continuous (lotkaSum n F s) := by
  unfold lotkaSum
  fun_prop

/-- With nonnegative net maternity and one positive term, the Euler–Lotka sum is strictly
increasing in the discount variable on the nonnegative reals. -/
theorem strictMonoOn_lotkaSum {n : ℕ} {F s : ℕ → ℝ}
    (hnn : ∀ a ∈ range n, 0 ≤ F a * survivorship s a)
    (hpos : ∃ a ∈ range n, 0 < F a * survivorship s a) :
    StrictMonoOn (lotkaSum n F s) (Set.Ici 0) := by
  intro x hx y hy hxy
  obtain ⟨a₀, ha₀, hφ⟩ := hpos
  refine sum_lt_sum (fun a ha => ?_) ⟨a₀, ha₀, ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le _) (hnn a ha)
  · exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx (by omega)) hφ

/-- **Existence and uniqueness of the intrinsic growth factor.** With nonnegative net maternity
and one positive term, the Euler–Lotka equation has exactly one positive root. -/
theorem existsUnique_lotkaSum_inv_eq_one {n : ℕ} {F s : ℕ → ℝ}
    (hnn : ∀ a ∈ range n, 0 ≤ F a * survivorship s a)
    (hpos : ∃ a ∈ range n, 0 < F a * survivorship s a) :
    ∃! lam : ℝ, 0 < lam ∧ lotkaSum n F s lam⁻¹ = 1 := by
  have hmono := strictMonoOn_lotkaSum hnn hpos
  obtain ⟨a₀, ha₀, hφ⟩ := hpos
  set X : ℝ := max 1 (F a₀ * survivorship s a₀)⁻¹ with hX
  have hX1 : 1 ≤ X := le_max_left _ _
  have hXge : 1 ≤ lotkaSum n F s X := by
    have hterm : F a₀ * survivorship s a₀ * X ^ (a₀ + 1) ≤ lotkaSum n F s X :=
      single_le_sum (f := fun a => F a * survivorship s a * X ^ (a + 1))
        (fun a ha => mul_nonneg (hnn a ha) (by positivity)) ha₀
    have hpow : X ≤ X ^ (a₀ + 1) := le_self_pow₀ hX1 (by omega)
    have hinv : (F a₀ * survivorship s a₀)⁻¹ ≤ X := le_max_right _ _
    have h1 : 1 ≤ F a₀ * survivorship s a₀ * X := by
      have := mul_le_mul_of_nonneg_left hinv hφ.le
      rwa [mul_inv_cancel₀ hφ.ne'] at this
    calc (1 : ℝ) ≤ F a₀ * survivorship s a₀ * X := h1
      _ ≤ F a₀ * survivorship s a₀ * X ^ (a₀ + 1) := mul_le_mul_of_nonneg_left hpow hφ.le
      _ ≤ lotkaSum n F s X := hterm
  have hivt := intermediate_value_Icc (α := ℝ) (δ := ℝ) (f := lotkaSum n F s)
    (by linarith : (0 : ℝ) ≤ X) (continuous_lotkaSum n F s).continuousOn
  rw [lotkaSum_zero] at hivt
  obtain ⟨x, ⟨hx0, _⟩, hx⟩ := hivt ⟨zero_le_one, hXge⟩
  have hxpos : 0 < x := by
    rcases hx0.lt_or_eq with h | h
    · exact h
    · subst h; rw [lotkaSum_zero] at hx; exact absurd hx (by norm_num)
  refine ⟨x⁻¹, ⟨inv_pos.mpr hxpos, by rwa [inv_inv]⟩, ?_⟩
  rintro lam ⟨hlam, hl⟩
  have hinj : lam⁻¹ = x :=
    hmono.injOn (Set.mem_Ici.mpr (inv_pos.mpr hlam).le) (Set.mem_Ici.mpr hx0) (hl.trans hx.symm)
  rw [← hinj, inv_inv]

/-- The intrinsic growth factor exceeds one exactly when the net reproduction rate does. -/
theorem one_lt_iff_one_lt_netReproduction {n : ℕ} {F s : ℕ → ℝ}
    (hnn : ∀ a ∈ range n, 0 ≤ F a * survivorship s a)
    (hpos : ∃ a ∈ range n, 0 < F a * survivorship s a) {lam : ℝ} (hlam : 0 < lam)
    (hroot : lotkaSum n F s lam⁻¹ = 1) :
    1 < lam ↔ 1 < netReproduction n F s := by
  have key := (strictMonoOn_lotkaSum hnn hpos).lt_iff_lt
    (Set.mem_Ici.mpr (inv_pos.mpr hlam).le) (Set.mem_Ici.mpr zero_le_one)
  rw [hroot, lotkaSum_one] at key
  rw [← inv_lt_one₀ hlam, ← key]

/-- The intrinsic growth factor equals one exactly when the net reproduction rate does. -/
theorem eq_one_iff_netReproduction_eq_one {n : ℕ} {F s : ℕ → ℝ}
    (hnn : ∀ a ∈ range n, 0 ≤ F a * survivorship s a)
    (hpos : ∃ a ∈ range n, 0 < F a * survivorship s a) {lam : ℝ} (hlam : 0 < lam)
    (hroot : lotkaSum n F s lam⁻¹ = 1) :
    lam = 1 ↔ netReproduction n F s = 1 := by
  constructor
  · rintro rfl
    rw [← lotkaSum_one]
    simpa using hroot
  · intro h
    have h1 : (1 : ℝ) = lam⁻¹ := (strictMonoOn_lotkaSum hnn hpos).injOn
      (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (inv_pos.mpr hlam).le)
      (by rw [lotkaSum_one, h, hroot])
    exact inv_eq_one.mp h1.symm

/-- The intrinsic growth factor is below one exactly when the net reproduction rate is. -/
theorem lt_one_iff_netReproduction_lt_one {n : ℕ} {F s : ℕ → ℝ}
    (hnn : ∀ a ∈ range n, 0 ≤ F a * survivorship s a)
    (hpos : ∃ a ∈ range n, 0 < F a * survivorship s a) {lam : ℝ} (hlam : 0 < lam)
    (hroot : lotkaSum n F s lam⁻¹ = 1) :
    lam < 1 ↔ netReproduction n F s < 1 := by
  have key := (strictMonoOn_lotkaSum hnn hpos).lt_iff_lt
    (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (inv_pos.mpr hlam).le)
  rw [hroot, lotkaSum_one] at key
  rw [← one_lt_inv₀ hlam, ← key]

/-- The size of the age group `A` relative to one newborn in a stable population with weights `w`
(for instance `w = survivorship s`) and growth factor `λ`. -/
noncomputable def groupWeight (A : Finset ℕ) (w : ℕ → ℝ) (lam : ℝ) : ℝ :=
  ∑ a ∈ A, w a * lam⁻¹ ^ a

/-- The ratio of age group `O` to age group `W` in a stable population with growth factor `λ`.
With `w = survivorship s`, `O` the retirement ages and `W` the working ages, this is the stable
old-age dependency ratio. -/
noncomputable def ageRatio (O W : Finset ℕ) (w : ℕ → ℝ) (lam : ℝ) : ℝ :=
  groupWeight O w lam / groupWeight W w lam

theorem groupWeight_pos {A : Finset ℕ} {w : ℕ → ℝ} (hA : A.Nonempty) (hw : ∀ a ∈ A, 0 < w a)
    {lam : ℝ} (hlam : 0 < lam) : 0 < groupWeight A w lam :=
  sum_pos (fun a ha => mul_pos (hw a ha) (pow_pos (inv_pos.mpr hlam) a)) hA

theorem ageRatio_pos {O W : Finset ℕ} {w : ℕ → ℝ} (hO : O.Nonempty) (hW : W.Nonempty)
    (hwO : ∀ a ∈ O, 0 < w a) (hwW : ∀ b ∈ W, 0 < w b) {lam : ℝ} (hlam : 0 < lam) :
    0 < ageRatio O W w lam :=
  div_pos (groupWeight_pos hO hwO hlam) (groupWeight_pos hW hwW hlam)

/-- **Population aging.** If every age in `O` is older than every age in `W` and all weights are
positive, the stable ratio of `O` to `W` is strictly decreasing in the growth factor. Slower growth
raises the stable old-age dependency ratio. -/
theorem ageRatio_strictAntiOn {O W : Finset ℕ} {w : ℕ → ℝ} (hO : O.Nonempty) (hW : W.Nonempty)
    (hwO : ∀ a ∈ O, 0 < w a) (hwW : ∀ b ∈ W, 0 < w b) (hOW : ∀ a ∈ O, ∀ b ∈ W, b < a) :
    StrictAntiOn (ageRatio O W w) (Set.Ioi 0) := by
  intro lam hlam mu hmu hlt
  have hlam' : 0 < lam := hlam
  have hmu' : 0 < mu := hmu
  set x := lam⁻¹
  set y := mu⁻¹
  have hy : 0 < y := inv_pos.mpr hmu'
  have hyx : y < x := inv_strictAnti₀ hlam' hlt
  have hx : 0 < x := hy.trans hyx
  unfold ageRatio
  rw [div_lt_div_iff₀ (groupWeight_pos hW hwW hmu') (groupWeight_pos hW hwW hlam')]
  simp only [groupWeight, sum_mul_sum]
  refine sum_lt_sum_of_nonempty hO fun a ha => sum_lt_sum_of_nonempty hW fun b hb => ?_
  obtain ⟨k, rfl⟩ : ∃ k, a = b + k + 1 := ⟨a - b - 1, by have := hOW a ha b hb; omega⟩
  have hk : y ^ (k + 1) < x ^ (k + 1) := pow_lt_pow_left₀ hyx hy.le (by omega)
  have hc : 0 < w (b + k + 1) * w b * (x ^ b * y ^ b) :=
    mul_pos (mul_pos (hwO _ ha) (hwW b hb)) (mul_pos (pow_pos hx b) (pow_pos hy b))
  calc w (b + k + 1) * y ^ (b + k + 1) * (w b * x ^ b)
      = w (b + k + 1) * w b * (x ^ b * y ^ b) * y ^ (k + 1) := by ring
    _ < w (b + k + 1) * w b * (x ^ b * y ^ b) * x ^ (k + 1) := mul_lt_mul_of_pos_left hk hc
    _ = w (b + k + 1) * x ^ (b + k + 1) * (w b * y ^ b) := by ring

/-- The balanced pay-as-you-go replacement rate (benefit per retiree relative to the wage per
worker) at contribution rate `τ` when the dependency ratio is `D`: total contributions
`τ * wage * workers` are paid out equally to `D * workers` retirees. -/
noncomputable def replacementRate (τ D : ℝ) : ℝ := τ / D

/-- **Pensions and population growth.** At a fixed positive contribution rate, the balanced
pay-as-you-go replacement rate in the stable population is strictly increasing in the growth
factor. -/
theorem replacementRate_strictMonoOn {O W : Finset ℕ} {w : ℕ → ℝ} (hO : O.Nonempty)
    (hW : W.Nonempty) (hwO : ∀ a ∈ O, 0 < w a) (hwW : ∀ b ∈ W, 0 < w b)
    (hOW : ∀ a ∈ O, ∀ b ∈ W, b < a) {τ : ℝ} (hτ : 0 < τ) :
    StrictMonoOn (fun lam => replacementRate τ (ageRatio O W w lam)) (Set.Ioi 0) := by
  intro lam hlam mu hmu hlt
  exact div_lt_div_of_pos_left hτ (ageRatio_pos hO hW hwO hwW hmu)
    (ageRatio_strictAntiOn hO hW hwO hwW hOW hlam hmu hlt)

end MathEconLib.Demography
