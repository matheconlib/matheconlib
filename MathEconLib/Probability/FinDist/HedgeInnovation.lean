/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Ring

/-!
# Hedging Markov innovations

Before the next transition an agent chooses how many units of one centered
shock to subtract from another. The conditional regression coefficient
minimizes terminal mean square loss, even among positions based on the
entire past. The gap is the accumulated variance-weighted tracking error.
No assumption about market completeness or positive hedge variance is made.
-/

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] {P : α → FinDist α} {X Y : α → α → ℝ}

private theorem zero_square (d : FinDist α) (f : α → ℝ) :
    d.expect (fun j ↦ f j ^ 2) = 0 ↔ ∀ j, 0 < d.pmf j → f j = 0 := by
  rw [expect_eq_sum, Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ smul_nonneg (d.nonneg j) (sq_nonneg _))]
  constructor
  · intro h j hj
    have e := h j (Finset.mem_univ j)
    rw [smul_eq_mul, mul_eq_zero] at e
    exact sq_eq_zero_iff.mp (e.resolve_left hj.ne')
  · intro h j _
    rcases (d.nonneg j).eq_or_lt with e | e
    · rw [← e, zero_smul]
    · rw [h j e]; simp

@[expose] public noncomputable section

/-- Conditional hedge ratio. Choose zero on rows with zero hedge variance. -/
def hedgeRatio (P : α → FinDist α) (X Y : α → α → ℝ) (i : α) : ℝ :=
  (P i).expect (fun j ↦ X i j * Y i j) / (P i).expect (fun j ↦ Y i j ^ 2)

/-- Row loss for a position b chosen before observing the destination. -/
def hedgeLoss (P : α → FinDist α) (X Y : α → α → ℝ) (i : α) (b : ℝ) : ℝ :=
  (P i).expect fun j ↦ (X i j - b * Y i j) ^ 2

/-- The conditional excess loss is quadratic, including on singular rows. -/
theorem hedgeLoss_gap (P : α → FinDist α) (X Y : α → α → ℝ) (i : α) (b : ℝ) :
    hedgeLoss P X Y i b = hedgeLoss P X Y i (hedgeRatio P X Y i) +
      (b - hedgeRatio P X Y i) ^ 2 * (P i).expect (fun j ↦ Y i j ^ 2) := by
  let C := (P i).expect fun j ↦ X i j * Y i j
  let V := (P i).expect fun j ↦ Y i j ^ 2
  have normal : hedgeRatio P X Y i * V = C := by
    by_cases hv : V = 0
    · have hy := (zero_square (P i) (Y i)).mp hv
      rw [hv, mul_zero]
      unfold C
      rw [expect_eq_sum_support]
      exact (Finset.sum_eq_zero fun j hj ↦ by
        rw [hy j (Finset.mem_filter.mp hj).2, mul_zero, smul_zero]).symm
    · exact div_mul_cancel₀ _ hv
  have expand (t : ℝ) : hedgeLoss P X Y i t =
      (P i).expect (fun j ↦ X i j ^ 2) - 2 * t * C + t ^ 2 * V := by
    have eq : (fun j ↦ (X i j - t * Y i j) ^ 2) =
        ((fun j ↦ X i j ^ 2 - 2 * t * (X i j * Y i j)) +
          t ^ 2 • (fun j ↦ Y i j ^ 2)) := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    unfold hedgeLoss
    rw [eq, expect_add, expect_sub, expect_smul, smul_eq_mul]
    have h : (P i).expect (fun j ↦ 2 * t * (X i j * Y i j)) = 2 * t * C :=
      (P i).expect_smul (2 * t) (fun j ↦ X i j * Y i j)
    rw [h]
  rw [expand, expand, ← normal]
  unfold V
  ring

/-- Exact replication requires equality only on possible transitions. -/
theorem hedgeLoss_zero_iff (P : α → FinDist α) (X Y : α → α → ℝ) (i : α) (b : ℝ) :
    hedgeLoss P X Y i b = 0 ↔ ∀ j, 0 < (P i).pmf j → X i j = b * Y i j := by
  simp only [hedgeLoss, zero_square, sub_eq_zero]

/-- Terminal squared loss from initial exposure z. The position sees prior
states in reverse order and today's state, never tomorrow's shock. -/
def hedgeTerminal (P : α → FinDist α) (X Y : α → α → ℝ)
    (b : List α → α → ℝ) : ℕ → List α → α → ℝ → ℝ
  | 0, _, _, z => z ^ 2
  | n + 1, h, i, z => (P i).expect fun j ↦
      hedgeTerminal P X Y b n (i :: h) j (z + (X i j - b h i * Y i j))

/-- Expected sum of squared deviations from the optimal position, weighted
by each row's hedge variance. -/
def hedgePenalty (P : α → FinDist α) (X Y : α → α → ℝ)
    (b : List α → α → ℝ) : ℕ → List α → α → ℝ
  | 0, _, _ => 0
  | n + 1, h, i => (b h i - hedgeRatio P X Y i) ^ 2 *
      (P i).expect (fun j ↦ Y i j ^ 2) +
      (P i).expect (fun j ↦ hedgePenalty P X Y b n (i :: h) j)

end

private theorem terminal_step (hx : ∀ i, (P i).expect (X i) = 0)
    (hy : ∀ i, (P i).expect (Y i) = 0) (b : List α → α → ℝ)
    (n : ℕ) (h : List α) (i : α) (z : ℝ) :
    hedgeTerminal P X Y b n h i z = z ^ 2 + hedgeTerminal P X Y b n h i 0 := by
  induction n generalizing h i z with
  | zero => simp [hedgeTerminal]
  | succ n ih =>
    let f := fun j ↦ X i j - b h i * Y i j
    have e : (P i).expect f = 0 := by
      unfold f
      rw [expect_sub, hx, show (P i).expect (fun j ↦ b h i * Y i j) =
        b h i * (P i).expect (Y i) from (P i).expect_smul _ (Y i), hy, mul_zero, sub_self]
    have eq : (fun j ↦ hedgeTerminal P X Y b n (i :: h) j (z + f j)) =
        ((fun _ ↦ z ^ 2) + (2 * z) • f +
          (fun j ↦ hedgeTerminal P X Y b n (i :: h) j (f j))) := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ih _ _ (z + f j), ih _ _ (f j)]
      ring
    rw [hedgeTerminal, hedgeTerminal]
    simp only [zero_add]
    change (P i).expect (fun j ↦ hedgeTerminal P X Y b n (i :: h) j (z + f j)) = _
    rw [eq, expect_add, expect_add, expect_const, expect_smul, e, smul_zero, add_zero]

private theorem loss_step (hx : ∀ i, (P i).expect (X i) = 0)
    (hy : ∀ i, (P i).expect (Y i) = 0) (b : List α → α → ℝ)
    (n : ℕ) (h : List α) (i : α) :
    hedgeTerminal P X Y b (n + 1) h i 0 = hedgeLoss P X Y i (b h i) +
      (P i).expect (fun j ↦ hedgeTerminal P X Y b n (i :: h) j 0) := by
  rw [hedgeTerminal]
  simp only [zero_add]
  unfold hedgeLoss
  rw [← expect_add]
  exact congrArg (P i).expect (funext fun j ↦ terminal_step hx hy b n _ j _)

public section

/-- Exact cost of using any history-dependent positions in place of the
current state's conditional hedge ratio. -/
theorem hedgeTerminal_gap (hx : ∀ i, (P i).expect (X i) = 0)
    (hy : ∀ i, (P i).expect (Y i) = 0) (b : List α → α → ℝ)
    (n : ℕ) (h : List α) (i : α) :
    hedgeTerminal P X Y b n h i 0 =
      hedgeTerminal P X Y (fun _ ↦ hedgeRatio P X Y) n h i 0 + hedgePenalty P X Y b n h i := by
  induction n generalizing h i with
  | zero => simp [hedgeTerminal, hedgePenalty]
  | succ n ih =>
    rw [loss_step hx hy, loss_step hx hy, hedgeLoss_gap P X Y i (b h i), hedgePenalty]
    conv_lhs => rhs; arg 2; ext j; rw [ih]
    rw [show (P i).expect (fun j ↦
        hedgeTerminal P X Y (fun _ ↦ hedgeRatio P X Y) n (i :: h) j 0 +
        hedgePenalty P X Y b n (i :: h) j) = _ from
      (P i).expect_add (fun j ↦ hedgeTerminal P X Y (fun _ ↦ hedgeRatio P X Y)
        n (i :: h) j 0) (fun j ↦ hedgePenalty P X Y b n (i :: h) j)]
    ring

/-- No predictable strategy improves on the state-dependent position. -/
theorem hedgeTerminal_optimal (hx : ∀ i, (P i).expect (X i) = 0)
    (hy : ∀ i, (P i).expect (Y i) = 0) (b : List α → α → ℝ)
    (n : ℕ) (h : List α) (i : α) :
    hedgeTerminal P X Y (fun _ ↦ hedgeRatio P X Y) n h i 0 ≤
      hedgeTerminal P X Y b n h i 0 := by
  rw [hedgeTerminal_gap hx hy b]
  apply le_add_of_nonneg_right
  induction n generalizing h i with
  | zero => exact le_rfl
  | succ n ih =>
    rw [hedgePenalty]
    exact add_nonneg (mul_nonneg (sq_nonneg _) ((P i).expect_nonneg _ fun _ ↦ sq_nonneg _))
      ((P i).expect_nonneg _ fun j ↦ ih _ j)

/-- Starting from every state, zero terminal risk at all dates is equivalent
to replication on every supported edge. -/
theorem hedgeTerminal_zero_iff (P : α → FinDist α) (X Y : α → α → ℝ) (b : α → ℝ) :
    (∀ n i, hedgeTerminal P X Y (fun _ ↦ b) n [] i 0 = 0) ↔
      ∀ i j, 0 < (P i).pmf j → X i j = b i * Y i j := by
  constructor
  · intro h i
    apply (hedgeLoss_zero_iff P X Y i (b i)).mp
    simpa only [hedgeTerminal, zero_add, hedgeLoss] using h 1 i
  · intro h n i
    suffices ∀ m (hist : List α) k, hedgeTerminal P X Y (fun _ ↦ b) m hist k 0 = 0 from
      this n [] i
    intro m
    induction m with
    | zero => simp [hedgeTerminal]
    | succ m ih =>
      intro hist k
      rw [hedgeTerminal, expect_eq_sum_support]
      apply Finset.sum_eq_zero
      intro j hj
      rw [h k j (Finset.mem_filter.mp hj).2, sub_self, add_zero, ih, smul_zero]

/-- For a stationary start, the cost of a static position is exactly linear
in the horizon. The comparison is with the optimal dynamic position. -/
theorem static_hedge_gap {μ : FinDist α} (stat : finMixture μ P = μ)
    (hx : ∀ i, (P i).expect (X i) = 0) (hy : ∀ i, (P i).expect (Y i) = 0)
    (b : ℝ) (n : ℕ) :
    μ.expect (fun i ↦ hedgeTerminal P X Y (fun _ _ ↦ b) n [] i 0) =
      μ.expect (fun i ↦ hedgeTerminal P X Y (fun _ ↦ hedgeRatio P X Y) n [] i 0) +
      n * μ.expect (fun i ↦ (b - hedgeRatio P X Y i) ^ 2 *
        (P i).expect (fun j ↦ Y i j ^ 2)) := by
  let L := fun i ↦ (b - hedgeRatio P X Y i) ^ 2 * (P i).expect (fun j ↦ Y i j ^ 2)
  let A : ℕ → α → ℝ := Nat.rec (fun _ ↦ 0) (fun _ f i ↦ L i + (P i).expect f)
  have eq (m : ℕ) (h : List α) (i : α) :
      hedgePenalty P X Y (fun _ _ ↦ b) m h i = A m i := by
    induction m generalizing h i with
    | zero => rfl
    | succ m ih => rw [hedgePenalty]; simp only [ih]; rfl
  have avg (m : ℕ) : μ.expect (A m) = m * μ.expect L := by
    induction m with
    | zero => change μ.expect (fun _ ↦ (0 : ℝ)) = _; simp [expect_const]
    | succ m ih =>
      change μ.expect (L + fun i ↦ (P i).expect (A m)) = _
      rw [expect_add, ← expect_finMixture, stat, ih, Nat.cast_succ]
      ring
  simp only [hedgeTerminal_gap hx hy (fun _ _ ↦ b), eq]
  rw [← avg n, ← expect_add]
  rfl

end

end MathEconLib.Probability.FinDist
