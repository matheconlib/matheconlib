/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Finite-horizon risk for Markov rewards

The second moment of accumulated centered earnings is computed by backward
recursion. Its square root differs from the square root of the horizon times
the stationary innovation variance by at most the range of a Poisson potential.

The proof compares terminal squares before averaging. Adding the terminal
potential and subtracting the initial one converts the sum into centered
innovations. Their second moments add, even for periodic transitions.

## Main statements

* `FinDist.reward_rms_error_of_law`: sum the innovation variances under the evolving law.
* `FinDist.reward_rms_error`: uniform root mean square error at every horizon.
* `FinDist.reward_variance_rate`: the asymptotic variance per period.
-/

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] {μ : FinDist α} {P : α → FinDist α}

private theorem linear_bound (d : FinDist α) {f g : α → ℝ} {k l m : ℝ}
    (h : ∀ i, 0 < d.pmf i → k * f i ≤ l * g i + m) :
    k * d.expect f ≤ l * d.expect g + m := by
  have he := d.expect_mono_of_support (k • f) (l • g + fun _ ↦ m)
    fun i hi ↦ h i (Finset.mem_filter.mp hi).2
  rw [expect_smul, expect_add, expect_smul, expect_const] at he
  exact he

private theorem supported_next (hμ : finMixture μ P = μ)
    {i j : α} (hi : 0 < μ.pmf i) (hij : 0 < (P i).pmf j) : 0 < μ.pmf j := by
  rw [← hμ, finMixture_pmf]
  exact lt_of_lt_of_le (mul_pos hi hij) (Finset.single_le_sum
    (f := fun k ↦ μ.pmf k * (P k).pmf j)
    (fun k _ ↦ mul_nonneg (μ.nonneg k) ((P k).nonneg j)) (Finset.mem_univ i))

private theorem terminal_compare {S : α → Prop}
    (init : ∀ i, 0 < μ.pmf i → S i)
    (closed : ∀ i j, S i → 0 < (P i).pmf j → S j)
    (law : ℕ → FinDist α) (start : law 0 = μ)
    (next : ∀ n, law (n + 1) = finMixture (law n) P) {c v : α → ℝ}
    (hv : ∀ i, S i → c i + ((P i).expect v - v i) = 0)
    (F : ℕ → α → ℝ → ℝ) (h0 : ∀ i z, F 0 i z = z ^ 2)
    (hs : ∀ n i z, F (n + 1) i z = (P i).expect fun j ↦ F n j (z + c i))
    {k l m : ℝ} (bound : ∀ i j, S i → S j → ∀ z : ℝ,
      k * z ^ 2 ≤ l * (z + (v j - v i)) ^ 2 + m) (N : ℕ) :
    k * μ.expect (fun i ↦ F N i 0) ≤
      l * (∑ t ∈ Finset.range N, (law t).expect
        (fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2)) + m := by
  let V (i : α) := (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2
  let A : ℕ → α → ℝ := Nat.rec (fun _ ↦ 0) (fun _ a i ↦ V i + (P i).expect a)
  have avg (n t : ℕ) : (law t).expect (A n) =
      ∑ k ∈ Finset.range n, (law (t + k)).expect V := by
    induction n generalizing t with
    | zero => change (law t).expect (fun _ ↦ (0 : ℝ)) = _; simp [expect_const]
    | succ n ih =>
      change (law t).expect (V + fun i ↦ (P i).expect (A n)) = _
      rw [expect_add, ← expect_finMixture, ← next, ih, Finset.sum_range_succ', add_comm]
      simp [add_left_comm, add_comm]
  have step (n : ℕ) (i : α) (hi : S i) (w z : ℝ) :
      (P i).expect (fun j ↦ (z + c i + (v j - w)) ^ 2 + A n j) =
        (z + (v i - w)) ^ 2 + A (n + 1) i := by
    let y := z + (v i - w)
    let u := fun j ↦ v j - (P i).expect v
    have hu : (P i).expect u = 0 := by unfold u; rw [expect_sub, expect_const, sub_self]
    have e : (fun j ↦ (z + c i + (v j - w)) ^ 2 + A n j) =
        ((fun _ ↦ y ^ 2) + (2 * y) • u + (fun j ↦ u j ^ 2) + A n) := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y, u]
      rw [show c i = v i - (P i).expect v by linarith only [hv i hi]]
      ring
    rw [e, expect_add, expect_add, expect_add, expect_const, expect_smul, hu, smul_zero,
      add_zero, add_assoc]
  have aux (n : ℕ) (i : α) (hi : S i) (j : α) (hj : S j) (z : ℝ) :
      k * F n j z ≤ l * ((z + (v j - v i)) ^ 2 + A n j) + m := by
    induction n generalizing j z with
    | zero =>
      rw [h0]
      change _ ≤ l * (_ + 0) + m
      rw [add_zero]
      exact bound i j hi hj z
    | succ n ih =>
      rw [hs, ← step n j hj (v i) z]
      exact linear_bound (P j) fun a ha ↦ ih a (closed j a hj ha) _
  change _ ≤ l * (∑ t ∈ Finset.range N, (law t).expect V) + m
  have h := avg N 0
  simp only [start, zero_add] at h
  rw [← h]
  apply linear_bound μ
  intro i hi
  simpa using aux N i (init i hi) i (init i hi) 0

private theorem root_bound {X Y D : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hd : 0 ≤ D)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a * b * X ≤ (a + b) * a * Y + (a + b) * b * D ^ 2) :
    √X ≤ √Y + D := by
  by_contra! bad
  let a := (√X - √Y + D) / 2
  let b := √X - a
  have ha : D < a := by unfold a; linarith
  have hb : √Y < b := by unfold b a; linarith
  have pa := hd.trans_lt ha
  have pb := (Real.sqrt_nonneg Y).trans_lt hb
  have e : X = (a + b) ^ 2 := by unfold b; rw [add_sub_cancel, Real.sq_sqrt hx]
  have he := h a b pa.le pb.le
  rw [e] at he
  have h1 : Y < b ^ 2 := by
    rw [← Real.sq_sqrt hy]
    exact pow_lt_pow_left₀ hb (Real.sqrt_nonneg _) (by decide)
  have h2 : D ^ 2 < a ^ 2 := pow_lt_pow_left₀ ha hd (by decide)
  have h3 := mul_lt_mul_of_pos_left h1 (mul_pos (add_pos pa pb) pa)
  have h4 := mul_lt_mul_of_pos_left h2 (mul_pos (add_pos pa pb) pb)
  linarith only [he, h3, h4]

private theorem square_shift (a b z d D : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : |d| ≤ D) :
    a * b * z ^ 2 ≤ (a + b) * a * (z + d) ^ 2 + (a + b) * b * D ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg d) hd 2
  rw [sq_abs] at h
  have hs := mul_le_mul_of_nonneg_left h (mul_nonneg (add_nonneg ha hb) hb)
  linarith only [hs, sq_nonneg (a * z + (a + b) * d)]

private theorem moment_nonneg {P : α → FinDist α} {c : α → ℝ}
    (F : ℕ → α → ℝ → ℝ) (h0 : ∀ i z, F 0 i z = z ^ 2)
    (hs : ∀ n i z, F (n + 1) i z = (P i).expect fun j ↦ F n j (z + c i))
    (n : ℕ) (i : α) (z : ℝ) : 0 ≤ F n i z := by
  induction n generalizing i z with
  | zero => rw [h0]; exact sq_nonneg _
  | succ n ih => rw [hs]; exact (P i).expect_nonneg _ fun j ↦ ih j _

public section

/-- Let `F n i z` be the conditional second moment after `n` further rewards,
starting at state `i` with accumulated amount `z`. For any evolving law on a closed
set, the root mean square of the sum of centered rewards differs from the
root mean square of its compensated sum by at most the potential range `D`.
Neither mixing nor a unique stationary law is required. -/
theorem reward_rms_error_of_law {S : α → Prop}
    (init : ∀ i, 0 < μ.pmf i → S i)
    (closed : ∀ i j, S i → 0 < (P i).pmf j → S j)
    (law : ℕ → FinDist α) (start : law 0 = μ)
    (next : ∀ n, law (n + 1) = finMixture (law n) P) {c v : α → ℝ}
    (hv : ∀ i, S i → c i + ((P i).expect v - v i) = 0)
    {D : ℝ} (hD : 0 ≤ D)
    (span : ∀ i j, S i → S j → |v j - v i| ≤ D)
    (F : ℕ → α → ℝ → ℝ) (h0 : ∀ i z, F 0 i z = z ^ 2)
    (hs : ∀ n i z, F (n + 1) i z = (P i).expect fun j ↦ F n j (z + c i))
    (N : ℕ) :
    |√(μ.expect fun i ↦ F N i 0) -
      √(∑ t ∈ Finset.range N, (law t).expect fun i ↦
        (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2)| ≤ D := by
  have hx := μ.expect_nonneg _ fun i ↦ moment_nonneg F h0 hs N i 0
  have hy := Finset.sum_nonneg (s := Finset.range N) fun t _ ↦ ((law t).expect_nonneg _ fun i ↦
    (P i).expect_nonneg _ fun j ↦ sq_nonneg (v j - (P i).expect v))
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    apply root_bound hx hy hD
    intro a b ha hb
    exact terminal_compare init closed law start next hv F h0 hs
      (fun i j hi hj z ↦ square_shift a b z _ _ ha hb (span i j hi hj)) N
  · rw [sub_le_iff_le_add']
    apply root_bound hy hx hD
    intro a b ha hb
    have h := terminal_compare init closed law start next hv F h0 hs
      (k := -((a + b) * a)) (l := -(a * b)) (m := (a + b) * b * D ^ 2)
      (fun i j hi hj z ↦ by
        have he := square_shift a b (z + (v j - v i)) _ _ ha hb (span j i hj hi)
        rw [show z + (v j - v i) + (v i - v j) = z by abel] at he
        linarith only [he]) N
    linarith only [h]

/-- Let `F n i z` be the conditional second moment after `n` further rewards,
starting at state `i` with accumulated amount `z`. Under a stationary initial
law, the root mean square of the sum of centered rewards differs from the
root mean square of its compensated sum by at most the potential range `D`.
Neither mixing nor a unique stationary law is required. -/
theorem reward_rms_error (hμ : finMixture μ P = μ) {c v : α → ℝ}
    (hv : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v - v i) = 0)
    {D : ℝ} (hD : 0 ≤ D)
    (span : ∀ i j, 0 < μ.pmf i → 0 < μ.pmf j → |v j - v i| ≤ D)
    (F : ℕ → α → ℝ → ℝ) (h0 : ∀ i z, F 0 i z = z ^ 2)
    (hs : ∀ n i z, F (n + 1) i z = (P i).expect fun j ↦ F n j (z + c i))
    (N : ℕ) :
    |√(μ.expect fun i ↦ F N i 0) -
      √(N * μ.expect fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2)| ≤ D := by
  simpa using reward_rms_error_of_law (S := fun i ↦ 0 < μ.pmf i)
    (fun _ hi ↦ hi) (fun _ _ ↦ supported_next hμ)
    (fun _ ↦ μ) rfl (fun _ ↦ hμ.symm) hv hD span F h0 hs N

open Filter Topology

/-- The second moment per period of the cumulative centered reward converges
to the stationary mean of the one-step conditional variance of the potential.
The Poisson equation need only hold on the stationary support. -/
theorem reward_variance_rate (hμ : finMixture μ P = μ) {c v : α → ℝ}
    (hv : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v - v i) = 0)
    (F : ℕ → α → ℝ → ℝ) (h0 : ∀ i z, F 0 i z = z ^ 2)
    (hs : ∀ n i z, F (n + 1) i z = (P i).expect fun j ↦ F n j (z + c i)) :
    Tendsto (fun n : ℕ ↦ μ.expect (fun i ↦ F n i 0) / n) atTop
      (𝓝 (μ.expect fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2)) := by
  let X (n : ℕ) := μ.expect fun i ↦ F n i 0
  let V := μ.expect fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2
  let B := ∑ i, |v i|
  have hb : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have b (i : α) : |v i| ≤ B :=
    Finset.single_le_sum (f := fun j ↦ |v j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have err := reward_rms_error hμ hv (add_nonneg hb hb)
    (fun i j _ _ ↦ (abs_sub _ _).trans (add_le_add (b j) (b i))) F h0 hs
  have nat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    obtain ⟨k, hk⟩ := exists_nat_gt r
    exact (eventually_ge_atTop k).mono fun n hn ↦ hk.le.trans (Nat.cast_le.mpr hn)
  have small : Tendsto (fun n : ℕ ↦ (B + B) / √(n : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp nat).const_div_atTop _
  have close : ∀ᶠ n : ℕ in atTop, |√(X n) / √(n : ℝ) - √V| ≤ (B + B) / √(n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h : |√(X n) - √((n : ℝ) * V)| ≤ B + B := err n
    rw [Real.sqrt_mul (Nat.cast_nonneg _)] at h
    have hp : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)
    rw [div_sub' hp.ne', abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right h hp.le
  have conv : Tendsto (fun n : ℕ ↦ √(X n) / √(n : ℝ)) atTop (𝓝 √V) := by
    have lo : Tendsto (fun n : ℕ ↦ √V - (B + B) / √(n : ℝ)) atTop (𝓝 √V) := by
      simpa using (tendsto_const_nhds (x := √V)).sub small
    have up : Tendsto (fun n : ℕ ↦ √V + (B + B) / √(n : ℝ)) atTop (𝓝 √V) := by
      simpa using (tendsto_const_nhds (x := √V)).add small
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
      (close.mono fun n hn ↦ by linarith only [(abs_le.mp hn).1])
      (close.mono fun n hn ↦ by linarith only [(abs_le.mp hn).2])
  have hV : 0 ≤ V := μ.expect_nonneg _ fun i ↦
    (P i).expect_nonneg _ fun _ ↦ sq_nonneg _
  have hX (n : ℕ) : 0 ≤ X n :=
    μ.expect_nonneg _ fun i ↦ moment_nonneg F h0 hs n i 0
  simpa only [div_pow, Real.sq_sqrt hV, Real.sq_sqrt (hX _),
    Real.sq_sqrt (Nat.cast_nonneg _)] using conv.pow 2

end

end MathEconLib.Probability.FinDist
