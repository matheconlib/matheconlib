/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.Bellman
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reusable rehabilitation places

A closed cohort of N waits for one-period courses. Each admission yields one
unit of net social benefit now. Completed courses occupy places until released
at no cost. A released place can be filled immediately. No active course is
interrupted. This differs from the permanent reservations in issue 1735.

We evaluate finite horizons with zero terminal payoff. A cumulative count
lets us compare both the timing of admission and permanent capacity. Capacity
is installed once before service begins, with linear cost in benefit units.
-/

@[expose] public section
noncomputable section

open NNReal Finset

namespace MathEconLib.DynamicProgramming.ReusableRehabilitation

variable (N k : ℕ) (β : ℝ≥0)

/-- State (b,d) counts admissions to date and completed places awaiting release.
Action (r,a) releases r and admits a. Physical states have b ≤ N and d ≤ k. -/
def queue : FiniteDecisionProblem (ℕ × ℕ) (ℕ × ℕ) where
  feasible s := ((range (s.2 + 1)) ×ˢ (range (N - s.1 + 1))).filter
    fun x ↦ x.2 ≤ k - (s.2 - x.1)
  feasible_nonempty s := ⟨(0, 0), by simp⟩
  reward _ x := x.2
  transition s x := (s.1 + x.2, s.2 - x.1 + x.2)

/-- Full turnover followed by as many starts as possible. -/
def fill (s : ℕ × ℕ) : ℕ × ℕ := (s.2, min (N - s.1) k)

theorem fill_feasible (s : ℕ × ℕ) : fill N k s ∈ (queue N k).feasible s := by
  simp [queue, fill]

/-- Discounted service over n periods from the given state. -/
def value (n : ℕ) : ℕ × ℕ → ℝ := ((queue N k).bellman β)^[n] 0

/-- Cumulative service through today plus discounted future starts. -/
def credited : ℕ → ℕ → ℝ
  | 0, b => b
  | n + 1, b => (1 - (β : ℝ)) * b + (β : ℝ) * credited n (min N (b + k))

variable {β}

private theorem credited_mono (hb : β ≤ 1) (n : ℕ) : Monotone (credited N k β n) := by
  induction n with
  | zero => exact fun _ _ h ↦ Nat.cast_le.mpr h
  | succ n ih =>
    intro a b h
    rw [credited, credited]
    exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h)
      (sub_nonneg.mpr (by exact_mod_cast hb))) (mul_le_mul_of_nonneg_left
        (ih (min_le_min_left _ (Nat.add_le_add_right h _))) β.coe_nonneg)

private theorem action_bounds {s x : ℕ × ℕ} (hs : s.1 ≤ N)
    (hx : x ∈ (queue N k).feasible s) :
    s.1 + x.2 ≤ min N (s.1 + k) := by
  simp only [queue, mem_filter, mem_product, mem_range] at hx
  omega

private theorem step (n : ℕ)
    (ih : ∀ s : ℕ × ℕ, s.1 ≤ N →
      credited N k β n s.1 = s.1 + (β : ℝ) * value N k β n s)
    {s x : ℕ × ℕ} (hs : s.1 ≤ N) (hx : x ∈ (queue N k).feasible s) :
    (queue N k).objective β (value N k β n) s x =
      credited N k β n (s.1 + x.2) - s.1 := by
  have h := ih ((queue N k).transition s x) ((action_bounds N k hs hx).trans (min_le_left _ _))
  change credited N k β n (s.1 + x.2) = ↑(s.1 + x.2) + _ at h
  rw [h, Nat.cast_add, FiniteDecisionProblem.objective]
  change (x.2 : ℝ) + _ = _
  linarith

private theorem update (hb : β ≤ 1) (n : ℕ)
    (ih : ∀ s : ℕ × ℕ, s.1 ≤ N →
      credited N k β n s.1 = s.1 + (β : ℝ) * value N k β n s)
    (s : ℕ × ℕ) (hs : s.1 ≤ N) :
    value N k β (n + 1) s = credited N k β n (min N (s.1 + k)) - s.1 := by
  have hf := fill_feasible N k s
  have he : s.1 + (fill N k s).2 = min N (s.1 + k) := by unfold fill; simp; omega
  have hv : value N k β (n + 1) = (queue N k).bellman β (value N k β n) :=
    Function.iterate_succ_apply' _ _ _
  rw [hv, (queue N k).bellman_eq_of_isMax β _ s hf, step N k n ih hs hf, he]
  intro x hx
  rw [step N k n ih hs hx, step N k n ih hs hf, he]
  exact sub_le_sub (credited_mono N k hb n (action_bounds N k hs hx)) le_rfl

theorem credited_eq (hb : β ≤ 1) (n : ℕ) (s : ℕ × ℕ) (hs : s.1 ≤ N) :
    credited N k β n s.1 = s.1 + (β : ℝ) * value N k β n s := by
  induction n generalizing s with
  | zero => simp [credited, value]
  | succ n ih =>
    rw [credited, update N k hb n ih s hs]
    linarith

/-- Full turnover realizes optimal welfare for any positive remaining horizon. -/
theorem fill_optimal (hb : β ≤ 1) (n : ℕ) (s : ℕ × ℕ) (hs : s.1 ≤ N) :
    (queue N k).objective β (value N k β n) s (fill N k s) = value N k β (n + 1) s := by
  have ih := credited_eq N k hb n
  rw [step N k n ih hs (fill_feasible N k s), update N k hb n ih s hs]
  congr 2
  simp [fill]
  omega

/-- With strict discount, the exact test is maximum intake. Release is necessary
only to the extent that retained places would prevent these starts. -/
theorem optimal_iff (hb : β < 1) (n : ℕ) {s x : ℕ × ℕ} (hs : s.1 ≤ N)
    (hx : x ∈ (queue N k).feasible s) :
    (queue N k).objective β (value N k β n) s x = value N k β (n + 1) s ↔
      x.2 = min (N - s.1) k := by
  have hm : StrictMono (credited N k β n) := by
    intro a b h
    cases n with
    | zero => exact Nat.cast_lt.mpr h
    | succ n =>
      rw [credited, credited]
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h)
        (sub_pos.mpr (by exact_mod_cast hb))) (mul_le_mul_of_nonneg_left
          (credited_mono N k hb.le n (min_le_min_left _ (Nat.add_le_add_right h.le _)))
          β.coe_nonneg)
  have ih := credited_eq N k hb.le n
  rw [step N k n ih hs hx, update N k hb.le n ih s hs, sub_left_inj, hm.injective.eq_iff]
  omega

/-- Every feasible transition respects the population and physical capacity. -/
theorem transition_bounds {s x : ℕ × ℕ} (hs : s.1 ≤ N) (hd : s.2 ≤ k)
    (hx : x ∈ (queue N k).feasible s) :
    ((queue N k).transition s x).1 ≤ N ∧ ((queue N k).transition s x).2 ≤ k := by
  simp only [queue, mem_filter, mem_product, mem_range] at hx ⊢
  omega

/-- A proposed release count can implement optimal service exactly when it
frees the shortfall between desired starts and currently vacant places. -/
theorem release_iff (hb : β < 1) (n : ℕ) (s : ℕ × ℕ) (r : ℕ)
    (hs : s.1 ≤ N) (hd : s.2 ≤ k) :
    (∃ a, (r, a) ∈ (queue N k).feasible s ∧
      (queue N k).objective β (value N k β n) s (r, a) = value N k β (n + 1) s) ↔
    r ≤ s.2 ∧ min (N - s.1) k - (k - s.2) ≤ r := by
  constructor
  · rintro ⟨a, ha, he⟩
    have hm := (optimal_iff N k hb n hs ha).mp he
    simp only [queue, mem_filter, mem_product, mem_range] at ha hm
    omega
  · intro hr
    have ha : (r, min (N - s.1) k) ∈ (queue N k).feasible s := by
      simp only [queue, mem_filter, mem_product, mem_range]
      omega
    exact ⟨_, ha, (optimal_iff N k hb n hs ha).mpr rfl⟩

private theorem midpoint (hb : β ≤ 1) (n : ℕ) {a b c i j l : ℕ}
    (hab : a + c ≤ b + b) (hij : i + l ≤ j + j) :
    credited N i β n a + credited N l β n c ≤ 2 * credited N j β n b := by
  induction n generalizing a b c with
  | zero =>
    simp only [credited]
    have h : (a : ℝ) + c ≤ (b : ℝ) + b := by exact_mod_cast hab
    linarith
  | succ n ih =>
    have h : (a : ℝ) + c ≤ (b : ℝ) + b := by exact_mod_cast hab
    have h' := ih (a := min N (a+i)) (b := min N (b+j)) (c := min N (c+l)) (by omega)
    have hp : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr (by exact_mod_cast hb)
    simp only [credited]
    linarith only [mul_le_mul_of_nonneg_left h hp, mul_le_mul_of_nonneg_left h' β.coe_nonneg]

variable (β)

/-- Value of one more permanent place before the queue opens. -/
def marginal (n k : ℕ) : ℝ := value N (k+1) β n (0,0) - value N k β n (0,0)

variable {β}

/-- Earlier clearance makes additional places weakly less valuable. -/
theorem diminishing (hb : β ≤ 1) (n : ℕ) : Antitone (marginal N β n) := by
  apply antitone_nat_of_succ_le
  intro i
  cases n with
  | zero => simp [marginal, value]
  | succ n =>
    have hv (j : ℕ) : value N j β (n+1) (0,0) = credited N j β n (min N j) := by
      simpa using update N j hb n (credited_eq N j hb n) (0,0) (Nat.zero_le _)
    simp only [marginal, hv]
    linarith only [midpoint N hb n (a := min N i) (b := min N (i+1)) (c := min N (i+2))
      (i := i) (j := i+1) (l := i+2) (by omega) (by omega)]

/-- Discounted service less the upfront cost of x new places over existing k. -/
def net (β : ℝ≥0) (n : ℕ) (cost : ℝ) (x : ℕ) : ℝ :=
  value N (k+x) β n (0,0) - cost * x

/-- Global investment test. The next place must not pay strictly more than
its cost and the last purchased place must at least cover cost. -/
theorem invest_iff (hb : β ≤ 1) (n : ℕ) (cost : ℝ) (x : ℕ) :
    (∀ y, net N k β n cost y ≤ net N k β n cost x) ↔
      marginal N β n (k+x) ≤ cost ∧
        (∀ z, x = z + 1 → cost ≤ marginal N β n (k+z)) := by
  have stepNet (y : ℕ) :
      net N k β n cost (y+1) - net N k β n cost y = marginal N β n (k+y) - cost := by
    simp only [net, marginal, ← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
    linarith
  constructor
  · intro h
    refine ⟨by linarith only [h (x+1), stepNet x], ?_⟩
    rintro z rfl
    linarith only [h z, stepNet z]
  · rintro ⟨hu, hl⟩ y
    rcases le_total x y with h | h
    · induction y, h using Nat.le_induction with
      | base => exact le_rfl
      | succ y hy ih =>
        have hm := diminishing N hb n (Nat.add_le_add_left hy k)
        linarith only [hm, hu, stepNet y, ih]
    · induction h using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ y hy ih =>
        have hm := diminishing N hb n (Nat.add_le_add_left (show y ≤ x-1 by omega) k)
        linarith only [hm, hl (x-1) (by omega), stepNet y, ih]

/-- No service gain once the entire cohort can start immediately. -/
theorem marginal_zero (hb : β ≤ 1) (n : ℕ) (hk : N ≤ k) : marginal N β n k = 0 := by
  have hc (j : ℕ) (hj : N ≤ j) (t : ℕ) : credited N j β t N = N := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [credited, min_eq_left (by omega), ih]
      linarith
  cases n with
  | zero => simp [marginal, value]
  | succ n =>
    have hv (j : ℕ) (hj : N ≤ j) : value N j β (n+1) (0,0) = N := by
      simpa [min_eq_left hj, hc j hj n] using
        update N j hb n (credited_eq N j hb n) (0,0) (Nat.zero_le _)
    rw [marginal, hv k hk, hv (k+1) (by omega), sub_self]

/-- A finite attaining investment exists even with an unbounded expansion menu. -/
theorem exists_investment (hb : β ≤ 1) (n : ℕ) {cost : ℝ} (hc : 0 ≤ cost) :
    ∃ x ≤ N - k, ∀ y, net N k β n cost y ≤ net N k β n cost x := by
  obtain ⟨x, hx, hm⟩ := exists_max_image (range (N - k + 1)) (net N k β n cost)
    ⟨0, by simp⟩
  simp only [mem_range] at hx hm
  refine ⟨x, by omega, (invest_iff N k hb n cost x).mpr ⟨?_, ?_⟩⟩
  · by_cases he : N ≤ k + x
    · rwa [marginal_zero N _ hb n he]
    · have h := hm (x+1) (by omega)
      simp only [net, Nat.cast_add, Nat.cast_one, ← Nat.add_assoc] at h
      unfold marginal
      linarith
  · rintro z rfl
    have h := hm z (by omega)
    simp only [net, Nat.cast_add, Nat.cast_one, ← Nat.add_assoc] at h
    unfold marginal
    linarith

/-- Two people and two periods. A second place brings just one admission
forward by one period, so its exact value is one minus the discount factor. -/
theorem second_place (hb : β ≤ 1) : marginal 2 β 2 1 = 1 - (β : ℝ) := by
  have hv (j : ℕ) := update 2 j hb 1 (credited_eq 2 j hb 1) (0,0) (Nat.zero_le _)
  rw [marginal, hv, hv]
  norm_num [credited]
  linarith

end MathEconLib.DynamicProgramming.ReusableRehabilitation
