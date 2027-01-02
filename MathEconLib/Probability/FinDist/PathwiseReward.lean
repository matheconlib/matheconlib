/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect

/-!
# A sharp pathwise bound for stationary Markov rewards

Consider cumulative rewards measured relative to their stationary mean. A cap on
upside over every possible finite history also caps downside by the same amount.
In fact the cap is feasible precisely when there is a Poisson solution valued in
the interval from zero to the cap on the support, with zero innovation variance.

The potential is the supremum of all future cumulative rewards, including the
empty history. Prepending a transition gives an inequality. Its slack has zero
stationary mean, so equality holds along each transition of positive flow.

## Main statements

* `FinDist.pathwise_le_iff_potential`: the exact budget for a telescoping reward.
* `FinDist.pathwise_le_iff_zero_variance`: the same test in Poisson form.
* `FinDist.abs_pathwise_le`: the same cap controls losses.
* `FinDist.pathwise_le_iff_short`: a finite test using short paths and closed walks.
-/

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] {μ : FinDist α} {P : α → FinDist α}

private theorem zero_on_support (d : FinDist α) {f : α → ℝ}
    (hf : ∀ i, 0 < d.pmf i → 0 ≤ f i) (h : d.expect f = 0)
    (i : α) (hi : 0 < d.pmf i) : f i = 0 := by
  rw [expect_eq_sum_support] at h
  simp only [smul_eq_mul] at h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
    mul_nonneg (d.nonneg j) (hf j (Finset.mem_filter.mp hj).2)).mp h i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  exact (mul_eq_zero.mp hz).resolve_left hi.ne'

private theorem next_pos (hμ : finMixture μ P = μ)
    {i j : α} (hi : 0 < μ.pmf i) (hij : 0 < (P i).pmf j) : 0 < μ.pmf j := by
  rw [← hμ, finMixture_pmf]
  exact lt_of_lt_of_le (mul_pos hi hij) (Finset.single_le_sum
    (f := fun k ↦ μ.pmf k * (P k).pmf j)
    (fun k _ ↦ mul_nonneg (μ.nonneg k) ((P k).nonneg j)) (Finset.mem_univ i))

private theorem telescope (hμ : finMixture μ P = μ) {c v : α → ℝ}
    (he : ∀ i j, 0 < μ.pmf i → 0 < (P i).pmf j → c i = v i - v j)
    (x : ℕ → α) (hx : 0 < μ.pmf (x 0)) (N : ℕ)
    (hp : ∀ n < N, 0 < (P (x n)).pmf (x (n + 1))) :
    0 < μ.pmf (x N) ∧ ∑ n ∈ Finset.range N, c (x n) = v (x 0) - v (x N) := by
  induction N with
  | zero => exact ⟨hx, by simp⟩
  | succ N ih =>
    obtain ⟨hn, hs⟩ := ih fun n h ↦ hp n (Nat.lt_succ_of_lt h)
    have h := hp N (Nat.lt_succ_self N)
    refine ⟨next_pos hμ hn h, ?_⟩
    rw [Finset.sum_range_succ, hs, he _ _ hn h]
    abel

public section

/-- For a centered reward, an upper cap on all possible path sums is equivalent
to a potential in the same budget interval. The reward is earned on departure,
so the sum excludes the terminal state. Only the first `N` steps are constrained. -/
theorem pathwise_le_iff_potential (hμ : finMixture μ P = μ)
    {c : α → ℝ} (hc : μ.expect c = 0) (B : ℝ) :
    (∀ x : ℕ → α, 0 < μ.pmf (x 0) → ∀ N : ℕ,
      (∀ n < N, 0 < (P (x n)).pmf (x (n + 1))) →
        ∑ n ∈ Finset.range N, c (x n) ≤ B) ↔
    ∃ v : α → ℝ, (∀ i, 0 < μ.pmf i → v i ∈ Set.Icc 0 B) ∧
      ∀ i j, 0 < μ.pmf i → 0 < (P i).pmf j → c i = v i - v j := by
  constructor
  · intro cap
    let S (i : α) : Set ℝ := {s | ∃ (x : ℕ → α) (N : ℕ), x 0 = i ∧
      (∀ n < N, 0 < (P (x n)).pmf (x (n + 1))) ∧ ∑ n ∈ Finset.range N, c (x n) = s}
    let v (i : α) := sSup (S i)
    have empty (i : α) : 0 ∈ S i := ⟨fun _ ↦ i, 0, rfl, by simp, by simp⟩
    have ub (i : α) (hi : 0 < μ.pmf i) : B ∈ upperBounds (S i) := by
      rintro _ ⟨x, N, rfl, hp, rfl⟩
      exact cap x hi N hp
    refine ⟨v, fun i hi ↦ ⟨le_csSup ⟨B, ub i hi⟩ (empty i),
      csSup_le ⟨0, empty i⟩ (fun _ hs ↦ ub i hi hs)⟩, ?_⟩
    have step (i j : α) (hi : 0 < μ.pmf i) (hij : 0 < (P i).pmf j) :
        v j ≤ v i - c i := by
      apply csSup_le ⟨0, empty j⟩
      rintro _ ⟨x, N, rfl, hp, rfl⟩
      apply le_sub_iff_add_le.mpr
      apply le_csSup (s := S i) ⟨B, ub i hi⟩
      let y : ℕ → α := fun n ↦ Nat.casesOn n i x
      refine ⟨y, N + 1, rfl, ?_, ?_⟩
      · intro n hn
        cases n with
        | zero => exact hij
        | succ k => exact hp k (Nat.lt_of_succ_lt_succ hn)
      · rw [Finset.sum_range_succ']
        rfl
    let slack (i j : α) := v i - c i - v j
    have hn (i j : α) (hi : 0 < μ.pmf i) (hj : 0 < (P i).pmf j) :
        0 ≤ slack i j := sub_nonneg.mpr (step i j hi hj)
    have hz : μ.expect (fun i ↦ (P i).expect (slack i)) = 0 := by
      have hs (i : α) : (P i).expect (slack i) = v i - c i - (P i).expect v := by
        unfold slack
        rw [expect_sub, expect_const]
      simp_rw [hs]
      rw [expect_sub, expect_sub, hc, sub_zero, ← expect_finMixture, hμ, sub_self]
    intro i j hi hj
    have h0 := zero_on_support μ (fun k hk ↦ by
      rw [expect_eq_sum_support]
      exact Finset.sum_nonneg fun l hl ↦ smul_nonneg ((P k).nonneg l)
        (hn k l hk (Finset.mem_filter.mp hl).2)) hz i hi
    have e := zero_on_support (P i) (fun l ↦ hn i l hi) h0 j hj
    unfold slack at e
    linarith
  · rintro ⟨v, hv, he⟩ x hx N hp
    obtain ⟨hn, hs⟩ := telescope hμ he x hx N hp
    rw [hs]
    exact (sub_le_self _ (hv _ hn).1).trans (hv _ hx).2

/-- The exact upper cap also controls the absolute deviation. In particular, a
closed path through the stationary support has total centered reward zero. -/
theorem abs_pathwise_le (hμ : finMixture μ P = μ) {c : α → ℝ} (hc : μ.expect c = 0)
    {B : ℝ} (cap : ∀ x : ℕ → α, 0 < μ.pmf (x 0) → ∀ N : ℕ,
      (∀ n < N, 0 < (P (x n)).pmf (x (n + 1))) →
        ∑ n ∈ Finset.range N, c (x n) ≤ B)
    (x : ℕ → α) (hx : 0 < μ.pmf (x 0)) (N : ℕ)
    (hp : ∀ n < N, 0 < (P (x n)).pmf (x (n + 1))) :
    |∑ n ∈ Finset.range N, c (x n)| ≤ B := by
  obtain ⟨v, hv, he⟩ := (pathwise_le_iff_potential hμ hc B).mp cap
  obtain ⟨hn, hs⟩ := telescope hμ he x hx N hp
  refine abs_le.mpr ⟨?_, cap x hx N hp⟩
  rw [hs]
  linarith only [(hv _ hx).1, (hv _ hn).2]

/-- A pathwise budget is feasible exactly when it accommodates a Poisson
solution with zero stationary innovation variance. All equations and interval
constraints are local to the support of the specified stationary law.

For the same centered reward, `poisson_variance_eq` lets a caller check zero
variance using any Poisson solution on that support. The interval constraint
still applies to the witness for the budget. -/
theorem pathwise_le_iff_zero_variance (hμ : finMixture μ P = μ)
    {c : α → ℝ} (hc : μ.expect c = 0) (B : ℝ) :
    (∀ x : ℕ → α, 0 < μ.pmf (x 0) → ∀ N : ℕ,
      (∀ n < N, 0 < (P (x n)).pmf (x (n + 1))) →
        ∑ n ∈ Finset.range N, c (x n) ≤ B) ↔
    ∃ v : α → ℝ, (∀ i, 0 < μ.pmf i → v i ∈ Set.Icc 0 B) ∧
      (∀ i, 0 < μ.pmf i → c i + ((P i).expect v - v i) = 0) ∧
      μ.expect (fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2) = 0 := by
  rw [pathwise_le_iff_potential hμ hc B]
  constructor
  · rintro ⟨v, hv, he⟩
    have row (i : α) (hi : 0 < μ.pmf i) : (P i).expect v = v i - c i := by
      conv_rhs => rw [← (P i).expect_const (v i - c i)]
      rw [expect_eq_sum_support, expect_eq_sum_support]
      refine Finset.sum_congr rfl fun j hj ↦ congrArg ((P i).pmf j • ·) ?_
      linarith only [he i j hi (Finset.mem_filter.mp hj).2]
    refine ⟨v, hv, fun i hi ↦ by rw [row i hi]; abel, ?_⟩
    rw [expect_eq_sum_support]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := (Finset.mem_filter.mp hi).2
    rw [expect_eq_sum_support]
    apply smul_eq_zero_of_right
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have e : v j = (P i).expect v := by
      linarith only [row i hi', he i j hi' (Finset.mem_filter.mp hj).2]
    rw [e, sub_self, zero_pow (by decide : 2 ≠ 0), smul_zero]
  · rintro ⟨v, hv, hp, hz⟩
    refine ⟨v, hv, fun i j hi hj ↦ ?_⟩
    have h0 := zero_on_support μ (fun k _ ↦
      (P k).expect_nonneg _ fun l ↦ sq_nonneg (v l - (P k).expect v)) hz i hi
    have h1 := zero_on_support (P i) (fun l _ ↦ sq_nonneg (v l - (P i).expect v)) h0 j hj
    linarith only [sq_eq_zero_iff.mp h1, hp i hi]

/-- On an `m`-state chain, check the budget only on paths shorter than `m` and
rule out positive closed walks of length at most `m`. Under centering these
one-sided checks force every supported closed walk to have reward zero. -/
theorem pathwise_le_iff_short (hμ : finMixture μ P = μ)
    {c : α → ℝ} (hc : μ.expect c = 0) (B : ℝ) :
    (∀ x : ℕ → α, 0 < μ.pmf (x 0) → ∀ N : ℕ,
      (∀ n < N, 0 < (P (x n)).pmf (x (n + 1))) →
        ∑ n ∈ Finset.range N, c (x n) ≤ B) ↔
    (∀ x : ℕ → α, 0 < μ.pmf (x 0) → ∀ N < Fintype.card α,
      (∀ n < N, 0 < (P (x n)).pmf (x (n + 1))) →
        ∑ n ∈ Finset.range N, c (x n) ≤ B) ∧
    (∀ x : ℕ → α, 0 < μ.pmf (x 0) → ∀ N ≤ Fintype.card α,
      (∀ n < N, 0 < (P (x n)).pmf (x (n + 1))) → x N = x 0 →
        ∑ n ∈ Finset.range N, c (x n) ≤ 0) := by
  constructor
  · intro cap
    refine ⟨fun x hx N _ ↦ cap x hx N, ?_⟩
    obtain ⟨v, _, he⟩ := (pathwise_le_iff_potential hμ hc B).mp cap
    intro x hx N _ hp hclose
    rw [(telescope hμ he x hx N hp).2, hclose, sub_self]
  rintro ⟨short, cycle⟩ x hx N hp
  induction N using Nat.strong_induction_on generalizing x with
  | ind N ih =>
    by_cases hN : N < Fintype.card α
    · exact short x hx N hN hp
    -- The first m + 1 states contain a repetition, including the terminal state.
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card α + 1) ↦ x k.val) (by simp)
    obtain ⟨i, j, hij, hj, eq⟩ : ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card α ∧ x i = x j := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, h, Nat.le_of_lt_succ b.isLt, he⟩
      · exact ⟨b, a, h, Nat.le_of_lt_succ a.isLt, he.symm⟩
    have pos (k : ℕ) (hk : k ≤ N) : 0 < μ.pmf (x k) := by
      induction k with
      | zero => exact hx
      | succ k ihk => exact next_pos hμ (ihk (by omega)) (hp k hk)
    have loop := cycle (fun k ↦ x (i + k)) (pos i (by omega)) (j - i) (by omega)
      (fun k hk ↦ hp (i + k) (by omega)) (by simp [Nat.add_sub_of_le hij.le, eq])
    -- Keep the prefix before i and the suffix from j, with the same joining state.
    let y (k : ℕ) := if k < i then x k else x (j + (k - i))
    have pre (k : ℕ) (hk : k ≤ i) : y k = x k := by
      rcases hk.eq_or_lt with rfl | h
      · simp [y, eq]
      · simp [y, h]
    have post (k : ℕ) : y (i + k) = x (j + k) := by simp [y]
    have path (k : ℕ) (hk : k < i + (N - j)) :
        0 < (P (y k)).pmf (y (k + 1)) := by
      by_cases h : k < i
      · rw [pre k h.le, pre _ h]
        exact hp k (by omega)
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [post, Nat.add_assoc, post]
      exact hp (j + l) (by omega)
    have bound := ih (i + (N - j)) (by omega) y (by rwa [pre 0 (Nat.zero_le _)]) path
    rw [Finset.sum_range_add] at bound
    have same : ∑ k ∈ Finset.range i, c (y k) = ∑ k ∈ Finset.range i, c (x k) :=
      Finset.sum_congr rfl fun k hk ↦ congrArg c (pre k (Finset.mem_range.mp hk).le)
    simp_rw [same, post] at bound
    have split (a b : ℕ) (h : a ≤ b) :
        ∑ k ∈ Finset.range b, c (x k) = ∑ k ∈ Finset.range a, c (x k) +
          ∑ k ∈ Finset.range (b - a), c (x (a + k)) := by
      simpa only [Nat.add_sub_of_le h] using
        Finset.sum_range_add (fun k ↦ c (x k)) a (b - a)
    rw [split j N (by omega), split i j hij.le]
    exact (add_le_add_left (add_le_of_nonpos_right loop) _).trans bound

end

end MathEconLib.Probability.FinDist
