/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import MathEconLibExamples.Competition.UncertainDiscovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The economic value of scientific diversity

With a single discovery payoff the value of a candidate depends on its successes
in states where all funded projects fail. The finite-law comparison permits any
dependence. The second part specializes to a shared viability shock within a
method and independent methods. All funding decisions are ex ante.

See Dasgupta and Maskin, *The Simple Economics of Research Portfolios*, and
Letina and Schmutzler, *Inducing Variety: A Theory of Innovation Contests*.
-/

@[expose] public section

namespace MathEconLibExamples.ScientificDiversity

open MathEconLib.Probability UncertainDiscovery

section Portfolio

variable {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (old x y : Ω → Bool) (H : ℝ)

/-- Success probability of a research portfolio under the common law. -/
noncomputable def hit (a : Ω → Bool) := μ.expect (fun w ↦ if a w then (1 : ℝ) else 0)

/-- Probability the candidate makes a discovery the existing portfolio misses. -/
noncomputable def rescue := hit μ (fun w ↦ !old w && x w)

/-- Increment in the probability of at least one success, without independence. -/
theorem additional :
    hit μ (fun w ↦ old w || x w) - hit μ old = rescue μ old x := by
  unfold rescue hit
  rw [← μ.expect_sub]
  congr 1
  funext w
  cases ho : old w <;> cases hx : x w <;> simp [ho, hx]

/-- Expected value after purchasing one candidate at the stated fee. -/
noncomputable def funded (fee : ℝ) :=
  H * hit μ (fun w ↦ old w || x w) - fee

/-- Highest fee for y when the buyer can instead purchase x or do nothing.
A negative ceiling rules out y at any nonnegative fee. -/
theorem fund_iff (cx cy : ℝ) :
    max (H * hit μ old) (funded μ old x H cx) ≤ funded μ old y H cy ↔
      cy ≤ H * rescue μ old y - max 0 (H * rescue μ old x - cx) := by
  rw [← additional, ← additional]
  unfold funded
  simp only [max_def]
  split_ifs <;> constructor <;> intro h <;> linarith

/-- A candidate-specific award paid on success. It uses the ex ante fraction
of successes that would be pivotal, so counterfactual outcomes need not be observed. -/
noncomputable def prize := H * rescue μ old x / hit μ x

private theorem rescue_bounds : 0 ≤ rescue μ old x ∧ rescue μ old x ≤ hit μ x := by
  refine ⟨μ.expect_nonneg _ (fun w ↦ by split <;> norm_num), ?_⟩
  apply μ.expect_mono
  intro w
  cases ho : old w <;> cases hx : x w <;> simp [ho, hx]

theorem prize_bounds (hH : 0 ≤ H) :
    0 ≤ prize μ old x H ∧ prize μ old x H ≤ H := by
  obtain ⟨hn, he⟩ := rescue_bounds μ old x
  unfold prize
  rcases (hn.trans he).eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact ⟨le_rfl, hH⟩
  exact ⟨div_nonneg (mul_nonneg hH hn) hp.le,
    (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left he hH)⟩

/-- Expected private profit exactly equals incremental welfare, including at
zero success probability. This implements the ranking for one additional grant. -/
theorem incentives (fee : ℝ) :
    prize μ old x H * hit μ x - fee = funded μ old x H fee - H * hit μ old := by
  obtain ⟨hn, he⟩ := rescue_bounds μ old x
  unfold prize funded
  have ha := additional μ old x
  by_cases hz : hit μ x = 0
  · have h0 : rescue μ old x = 0 := by linarith
    rw [h0, sub_eq_zero] at ha
    rw [ha, hz]
    ring
  rw [div_mul_cancel₀ _ hz, ← ha]
  ring

end Portfolio

/-- All n labs fail if their method is invalid (probability 1 - v) or if it is
viable but all n attempts fail independently (conditional failure q). -/
noncomputable def miss (v q : ℝ) (n : ℕ) := 1 - v * success q n

/-- Discovery probability from two methods with independent viability shocks
and independent idiosyncratic failures across methods. -/
noncomputable def discovery (v q w r : ℝ) (i j : ℕ) :=
  1 - miss v q i * miss w r j

/-- Pairwise failure covariance within one method. -/
theorem shared (v q : ℝ) :
    miss v q 2 - miss v q 1 ^ 2 = v * (1 - v) * (1 - q)^2 := by
  unfold miss success
  ring

/-- Probability that one additional incumbent lab rescues a failed portfolio. -/
theorem replicate (v q : ℝ) (n : ℕ) :
    miss v q n - miss v q (n + 1) = v * (1 - q) * q ^ n := by
  unfold miss success
  rw [pow_succ]
  ring

/-- Specialize the three-way test to observed joint failure rates. No
conditioning on a positive-probability failure event is required. -/
theorem shared_funding_iff {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (old x y : Ω → Bool)
    (v q p H cx cy : ℝ) (n : ℕ) (h : hit μ old = 1 - miss v q n)
    (hx : hit μ (fun w ↦ old w || x w) = 1 - miss v q (n + 1))
    (hy : hit μ (fun w ↦ old w || y w) = 1 - miss v q n * (1 - p)) :
    max (H * hit μ old) (funded μ old x H cx) ≤ funded μ old y H cy ↔
      cy ≤ H * miss v q n * p - max 0 (H * (v * (1 - q) * q ^ n) - cx) := by
  have hr : rescue μ old x = v * (1 - q) * q ^ n := by
    rw [← additional, hx, h, ← replicate]
    ring
  have hs : rescue μ old y = miss v q n * p := by
    rw [← additional, hy, h]
    ring
  rw [fund_iff, hr, hs, mul_assoc H (miss v q n) p]

/-- Net advantage of a new independent approach with success probability p
over one additional lab of the incumbent method. Costs include any setup fees. -/
noncomputable def advantage (v q p H cx cy : ℝ) (n : ℕ) :=
  H * (1 - miss v q n * (1 - p)) - cy - (H * (1 - miss v q (n + 1)) - cx)

/-- The exact maximum premium for diversity over replication. The comparison
presumes one purchase. Use fund_iff to include the outside option. -/
theorem switch_iff (v q p H cx cy : ℝ) (n : ℕ) :
    0 ≤ advantage v q p H cx cy n ↔
      cy - cx ≤ H * ((1 - v) * p - v * (1 - q - p) * q ^ n) := by
  unfold advantage miss success
  rw [pow_succ]
  constructor <;> intro h <;> linarith

/-- Even when a viable incumbent is more promising, diversification beats
replication eventually exactly if the premium is below the limiting rescue value. -/
theorem eventual {v q p H : ℝ} (hv : 0 < v) (hq : 0 < q) (hu : q < 1)
    (hp : p < 1 - q) (hH : 0 < H) (cx cy : ℝ) :
    (∃ N, ∀ n ≥ N, 0 < advantage v q p H cx cy n) ↔ cy - cx < H * (1 - v) * p := by
  have ht : 0 < H * v * (1 - q - p) := mul_pos (mul_pos hH hv) (sub_pos.mpr hp)
  have eq (n : ℕ) : advantage v q p H cx cy n =
      H * (1 - v) * p - (cy - cx) - H * v * (1 - q - p) * q ^ n := by
    unfold advantage miss success
    rw [pow_succ]
    ring
  constructor
  · rintro ⟨N, h⟩
    have he := h N le_rfl
    rw [eq] at he
    linarith [mul_pos ht (pow_pos hq N)]
  · intro h
    obtain ⟨N, hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr h) ht) hu
    refine ⟨N, fun n hne ↦ ?_⟩
    rw [eq]
    exact sub_pos.mpr ((lt_div_iff₀' ht).mp
      ((pow_le_pow_of_le_one hq.le hu.le hne).trans_lt hn))

section Allocation

variable {v q : ℝ} {i j : ℕ}

/-- The exact gain from splitting n+m labs across two independent but otherwise
identical approaches, compared with using only one. -/
theorem split_gain (v q : ℝ) (n m : ℕ) :
    discovery v q v q n m - (1 - miss v q (n + m)) =
      v * (1 - v) * success q n * success q m := by
  unfold discovery miss success
  rw [pow_add]
  ring

/-- Moving a block of t labs from a method with i + t labs to one with j. -/
theorem transfer (v q : ℝ) (i j t : ℕ) :
    discovery v q v q i (j + t) - discovery v q v q (i + t) j =
      v * (1 - v) * success q t * (q ^ j - q ^ i) := by
  unfold discovery miss success
  rw [pow_add, pow_add]
  ring

private theorem ordered (hv : 0 < v) (hw : v < 1) (hq : 0 < q) (hu : q < 1) :
    (∀ a b : ℕ, a + b = i + j →
      discovery v q v q a b ≤ discovery v q v q i j) → i ≤ j + 1 := by
  intro h
  by_contra! he
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have ht := h a (j + 1) (by omega)
  have hl : q ^ a < q ^ j := by
    apply lt_of_le_of_lt (pow_le_pow_of_le_one hq.le hu.le (show j + 1 ≤ a by omega))
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hq _) hu
  have hp : 0 < success q 1 := by simpa [success] using sub_pos.mpr hu
  have hd := mul_pos (mul_pos (mul_pos hv (sub_pos.mpr hw)) hp) (sub_pos.mpr hl)
  rw [← transfer] at hd
  exact ht.not_gt (sub_pos.mp hd)

private theorem move_le (hv : 0 < v) (hw : v < 1) (hq : 0 < q) (hu : q < 1)
    (h : i ≤ j + 1) (a b : ℕ) (hs : a + b = i + j) (ha : a ≤ i) :
    discovery v q v q a b ≤ discovery v q v q i j := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ha
  have he : b = j + t := by omega
  rw [ht, he]
  by_cases hz : t = 0
  · simp [hz]
  have hn : 0 ≤ success q t := (sub_pos.mpr (pow_lt_one₀ hq.le hu hz)).le
  have hl : q ^ j ≤ q ^ a := pow_le_pow_of_le_one hq.le hu.le (by omega)
  apply sub_nonpos.mp
  rw [transfer]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_pos hv (sub_pos.mpr hw)).le hn) (sub_nonpos.mpr hl)

/-- At fixed total size and common costs, the optimal portfolios across two
symmetric independent approaches are exactly the balanced splits. -/
theorem balanced_iff (hv : 0 < v) (hw : v < 1) (hq : 0 < q) (hu : q < 1) :
    (∀ a b : ℕ, a + b = i + j →
      discovery v q v q a b ≤ discovery v q v q i j) ↔ i ≤ j + 1 ∧ j ≤ i + 1 := by
  have sym (a b : ℕ) : discovery v q v q a b = discovery v q v q b a := by
    unfold discovery
    rw [mul_comm]
  constructor
  · intro h
    refine ⟨ordered hv hw hq hu h, ordered hv hw hq hu ?_⟩
    intro a b hs
    rw [sym j i]
    exact h a b (by omega)
  · rintro ⟨hi, hj⟩ a b hs
    rcases le_total a i with h | h
    · exact move_le hv hw hq hu hi a b hs h
    rw [sym a b, sym i j]
    exact move_le hv hw hq hu hj b a (by omega) (by omega)

end Allocation

end MathEconLibExamples.ScientificDiversity
