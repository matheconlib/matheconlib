/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Switched finite opinion averaging

A sequence of finite transition rows acts on opinions by expectation. A common
stationary law preserves their weighted mean, including vector-valued opinions.
For scalar centered opinions, a lower bound on the sum of the frozen row variances
over a block gives a quantitative contraction when every self-transition has
a positive common lower bound.

The single-row square expansion implements the identity proposed in issue #512
as a private helper, not a parallel stationary-norm API. The dynamic certificate
adapts the incidence energy ledger in Svyable/500#509 to arbitrary finite rows,
without assuming symmetry or reversibility. Related: homogeneous total-variation
block mixing (#683/#1013), a different conclusion with a different distance.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace MathEconLib.Probability.FinDist

variable {I : Type*} [Fintype I]

/-- Expectation-based opinion updates, with possibly different rows at each time. -/
def opinionTrace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : ℕ → I → FinDist I) (x : I → V) : ℕ → I → V
  | 0 => x
  | t+1 => fun i => (P t i).expect (opinionTrace P x t)

/-- Common stationary law conserves the weighted mean, in any real module. -/
theorem expect_opinionTrace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (μ : FinDist I) (P : ℕ → I → FinDist I) (x : I → V) (m : ℕ)
    (hstat : ∀ t < m, finMixture μ (P t) = μ) :
    μ.expect (opinionTrace P x m) = μ.expect x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change μ.expect (fun i => (P m i).expect (opinionTrace P x m)) = _
    rw [← expect_finMixture, hstat m (Nat.lt_succ_self m)]
    exact ih (fun t ht => hstat t (Nat.lt_succ_of_lt ht))

/-- Shifted schedules compose chronologically, without a homogeneity assumption. -/
theorem opinionTrace_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : ℕ → I → FinDist I) (x : I → V) (n k : ℕ) :
    opinionTrace P x (n+k) =
      opinionTrace (fun t => P (n+t)) (opinionTrace P x n) k := by
  induction k with
  | zero => simp [opinionTrace]
  | succ k ih =>
    rw [Nat.add_succ]
    change (fun i => (P (n+k) i).expect (opinionTrace P x (n+k))) = _
    rw [ih]
    rfl

/-- Stationary weighted second moment, a seminorm squared if some masses vanish. -/
def opinionMoment (μ : FinDist I) (x : I → ℝ) : ℝ := μ.expect (fun i => x i ^ 2)

/-- Expected conditional spread of a finite row system at a trial opinion. -/
def opinionSpread (μ : FinDist I) (P : I → FinDist I) (x : I → ℝ) : ℝ :=
  μ.expect (fun i => (P i).expect (fun j => (x j - (P i).expect x)^2))

private theorem expect_real_sub (d : FinDist I) (f g : I → ℝ) :
    d.expect (fun i => f i-g i) = d.expect f-d.expect g := by
  simp [expect_eq_sum, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]

private theorem expect_centered_sq (d : FinDist I) (x : I → ℝ) :
    d.expect (fun i => (x i - d.expect x)^2) =
      d.expect (fun i => x i^2) - (d.expect x)^2 := by
  let m := d.expect x
  have hm : ∑ i, d.pmf i*x i = m := by simp [m,expect_eq_sum,smul_eq_mul]
  change d.expect (fun i => (x i-m)^2) = _
  simp only [expect_eq_sum, smul_eq_mul] at ⊢
  change (∑ i, d.pmf i*(x i-m)^2) = (∑ i, d.pmf i*x i^2)-m^2
  rw [show (∑ i, d.pmf i*(x i-m)^2) =
      ∑ i, (d.pmf i*x i^2 - 2*m*(d.pmf i*x i) + d.pmf i*m^2) from
    Finset.sum_congr rfl (fun i _ => by ring)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hm, d.sum_one]
  ring

private theorem spread_eq_loss (μ : FinDist I) (P : I → FinDist I) (x : I → ℝ)
    (hstat : finMixture μ P = μ) :
    opinionSpread μ P x = opinionMoment μ x -
      opinionMoment μ (fun i => (P i).expect x) := by
  unfold opinionSpread opinionMoment
  simp only [expect_centered_sq]
  rw [expect_real_sub, ← expect_finMixture, hstat]

private theorem spread_nonneg (μ : FinDist I) (P : I → FinDist I) (x : I → ℝ) :
    0 ≤ opinionSpread μ P x :=
  μ.expect_nonneg _ fun i => (P i).expect_nonneg _ fun _j => sq_nonneg _

private theorem moment_nonneg (μ : FinDist I) (x : I → ℝ) : 0 ≤ opinionMoment μ x :=
  μ.expect_nonneg _ fun _i => sq_nonneg _

/-- Exact cumulative dispersion dissipated along the actual switched trajectory. -/
theorem opinionTrace_loss (μ : FinDist I) (P : ℕ → I → FinDist I)
    (x : I → ℝ) (m : ℕ) (hstat : ∀ t < m, finMixture μ (P t) = μ) :
    (∑ t ∈ Finset.range m, opinionSpread μ (P t) (opinionTrace P x t)) =
      opinionMoment μ x - opinionMoment μ (opinionTrace P x m) := by
  induction m with
  | zero => simp [opinionTrace]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (fun t ht => hstat t (Nat.lt_succ_of_lt ht)),
      spread_eq_loss _ _ _ (hstat m (Nat.lt_succ_self m))]
    change _ = opinionMoment μ x -
      opinionMoment μ (fun i => (P m i).expect (opinionTrace P x m))
    ring

private theorem move_le_spread (μ : FinDist I) (P : I → FinDist I) (x : I → ℝ)
    (a : ℝ) (ha : ∀ i, a ≤ (P i).pmf i) :
    a*opinionMoment μ (fun i => (P i).expect x-x i) ≤ opinionSpread μ P x := by
  unfold opinionMoment opinionSpread
  simp only [expect_eq_sum, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h : (P i).pmf i * (x i-(P i).expect x)^2 ≤
      ∑ j, (P i).pmf j*(x j-(P i).expect x)^2 :=
    Finset.single_le_sum (f := fun j => (P i).pmf j*(x j-(P i).expect x)^2)
      (fun j _ => mul_nonneg ((P i).nonneg j) (sq_nonneg _))
      (Finset.mem_univ i)
  have h' := (mul_le_mul_of_nonneg_right (ha i) (sq_nonneg (x i-(P i).expect x))).trans h
  calc
    _ = μ.pmf i*(a*(x i-(P i).expect x)^2) := by
      simp only [expect_eq_sum,smul_eq_mul]
      ring
    _ ≤ _ := by
      simpa only [expect_eq_sum,smul_eq_mul] using mul_le_mul_of_nonneg_left h' (μ.nonneg i)

private theorem trace_diff (P : ℕ → I → FinDist I) (x : I → ℝ) (t : ℕ) (i : I) :
    opinionTrace P x t i - x i =
      ∑ r ∈ Finset.range t, (opinionTrace P x (r+1) i-opinionTrace P x r i) := by
  induction t with
  | zero => simp [opinionTrace]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring

private theorem move_block (μ : FinDist I) (P : ℕ → I → FinDist I) (x : I → ℝ)
    (t : ℕ) (a : ℝ) (ha : 0 ≤ a) (hself : ∀ r < t, ∀ i, a ≤ (P r i).pmf i) :
    a*opinionMoment μ (fun i => opinionTrace P x t i-x i) ≤
      (t:ℝ)*∑ r ∈ Finset.range t, opinionSpread μ (P r) (opinionTrace P x r) := by
  let d := fun r i => opinionTrace P x (r+1) i-opinionTrace P x r i
  have h1 : opinionMoment μ (fun i => opinionTrace P x t i-x i) ≤
      (t:ℝ)*∑ r ∈ Finset.range t, opinionMoment μ (d r) := by
    unfold opinionMoment
    simp only [expect_eq_sum, smul_eq_mul, trace_diff]
    calc
      _ ≤ ∑ i, μ.pmf i*((t:ℝ)*∑ r ∈ Finset.range t, (d r i)^2) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (μ.nonneg i)
        simpa [d] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
          (fun _ => (1:ℝ)) (fun r => d r i)
      _ = ∑ i, ∑ r ∈ Finset.range t, (t:ℝ)*(μ.pmf i*(d r i)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum]
  have h2 : (∑ r ∈ Finset.range t, a*opinionMoment μ (d r)) ≤
      ∑ r ∈ Finset.range t, opinionSpread μ (P r) (opinionTrace P x r) :=
    Finset.sum_le_sum fun r hr => move_le_spread μ (P r) (opinionTrace P x r) a
      (hself r (Finset.mem_range.mp hr))
  calc
    _ ≤ a*((t:ℝ)*∑ r ∈ Finset.range t, opinionMoment μ (d r)) :=
      mul_le_mul_of_nonneg_left h1 ha
    _ = (t:ℝ)*∑ r ∈ Finset.range t, a*opinionMoment μ (d r) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

private theorem expect_add_scaled (d : FinDist I) (f g : I → ℝ) :
    d.expect (fun i => 2*f i+2*g i) = 2*d.expect f+2*d.expect g := by
  simp only [expect_eq_sum, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem spread_compare (μ : FinDist I) (P : I → FinDist I) (x y : I → ℝ) :
    opinionSpread μ P x ≤ 2*opinionSpread μ P y +
      2*opinionSpread μ P (fun i => x i-y i) := by
  unfold opinionSpread
  rw [← expect_add_scaled]
  apply μ.expect_mono
  intro i
  rw [← expect_add_scaled]
  apply (P i).expect_mono
  intro j
  rw [expect_real_sub]
  nlinarith [sq_nonneg ((y j-(P i).expect y)-
    ((x j-y j)-((P i).expect x-(P i).expect y)))]

private theorem two_sum_range (m : ℕ) :
    2*(∑ t ∈ Finset.range m, (t:ℝ)) = (m:ℝ)*((m:ℝ)-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

/-- Quantitative block contraction from a lower bound on aggregate frozen
conditional spreads and a positive diagonal mass. No per-step strict mixing
or symmetry is assumed. The lower bound is on the stationary-centered space. -/
theorem opinionTrace_block_contraction (μ : FinDist I) (P : ℕ → I → FinDist I)
    (x : I → ℝ) (m : ℕ) (a gap : ℝ)
    (ha : 0 < a) (hstat : ∀ t < m, finMixture μ (P t) = μ)
    (hself : ∀ t < m, ∀ i, a ≤ (P t i).pmf i) (hzero : μ.expect x = 0)
    (hgap : ∀ y : I → ℝ, μ.expect y = 0 →
      gap*opinionMoment μ y ≤ ∑ t ∈ Finset.range m, opinionSpread μ (P t) y) :
    a*gap*opinionMoment μ x ≤
      (2*a + (m:ℝ)*((m:ℝ)-1)) *
      (opinionMoment μ x-opinionMoment μ (opinionTrace P x m)) := by
  let A := fun t => opinionSpread μ (P t) (opinionTrace P x t)
  let S := ∑ t ∈ Finset.range m, A t
  have hterm : ∀ t < m, a*opinionSpread μ (P t) x ≤
      2*a*A t + 2*(t:ℝ)*S := by
    intro t ht
    let y := opinionTrace P x t
    let d := fun i => x i-y i
    have hp : (∑ r ∈ Finset.range t, A r) ≤ S := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_subset_range.mpr ht.le
      · intro r _ _
        exact spread_nonneg _ _ _
    have hd : a*opinionMoment μ d ≤ (t:ℝ)*S := by
      have hm : opinionMoment μ d=opinionMoment μ (fun i => y i-x i) := by
        unfold opinionMoment
        congr 1
        funext i
        dsimp [d]
        ring
      rw [hm]
      exact (move_block μ P x t a ha.le (fun r hr => hself r (hr.trans ht))).trans
        (mul_le_mul_of_nonneg_left hp (by positivity))
    have hq : opinionSpread μ (P t) d ≤ opinionMoment μ d := by
      rw [spread_eq_loss _ _ _ (hstat t ht)]
      linarith [moment_nonneg μ (fun i => (P t i).expect d)]
    have h1 := mul_le_mul_of_nonneg_left (spread_compare μ (P t) x y) ha.le
    have h2 := mul_le_mul_of_nonneg_left hq ha.le
    change a*opinionSpread μ (P t) x ≤ 2*a*opinionSpread μ (P t) y + 2*(t:ℝ)*S
    linarith
  have hb := two_sum_range m
  have hs : a*(∑ t ∈ Finset.range m, opinionSpread μ (P t) x) ≤
      (2*a + (m:ℝ)*((m:ℝ)-1))*S := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ t ∈ Finset.range m, (2*a*A t + 2*(t:ℝ)*S) :=
        Finset.sum_le_sum fun t ht => hterm t (Finset.mem_range.mp ht)
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        change 2*a*S+2*(∑ t ∈ Finset.range m,(t:ℝ))*S = _
        rw [hb]
        ring
  have hl := mul_le_mul_of_nonneg_left (hgap x hzero) ha.le
  have h := hl.trans hs
  change a*(gap*opinionMoment μ x) ≤ _ at h
  have he : S = opinionMoment μ x-opinionMoment μ (opinionTrace P x m) :=
    opinionTrace_loss μ P x m hstat
  rw [he] at h
  linarith

end MathEconLib.Probability.FinDist
