/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.RewardVariance
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Markov risk from first-return cycles

Earn today's reward and stop just before the next visit to a reference state.
Finite first-step equations encode the moments, counting a self-loop as a
one-period cycle. A nonnegative duration solution guarantees unique first
and second reward moments. For centered rewards their cycle second moment
divided by mean duration gives the stationary variance rate.
-/

namespace MathEconLib.Probability.FinDist

open Filter Topology

variable {α : Type*} [Fintype α] [DecidableEq α] {P : α → FinDist α}
  {μ : FinDist α} {a : α} {T c m s : α → ℝ}

@[expose] public noncomputable section

/-- Continuation value is zero when the next draw ends the cycle. -/
def cycleNext (P : α → FinDist α) (a : α) (f : α → ℝ) (i : α) : ℝ :=
  (P i).expect fun j ↦ if j = a then 0 else f j

/-- The mean duration includes the current period, even at the reference state. -/
def CycleTime (P : α → FinDist α) (a : α) (T : α → ℝ) : Prop :=
  (∀ i, 0 ≤ T i) ∧ ∀ i, T i = 1 + cycleNext P a T i

/-- The first-step reward equation has a unique solution for every flow f
whenever there is a finite duration certificate. -/
theorem CycleTime.solve (time : CycleTime P a T) (f : α → ℝ) :
    ∃! g : α → ℝ, ∀ i, g i = f i + cycleNext P a g i := by
  let L : (α → ℝ) →ₗ[ℝ] (α → ℝ) := {
    toFun := fun g i ↦ g i - cycleNext P a g i
    map_add' := by
      intro g h
      funext i
      have eq : (fun j ↦ if j = a then 0 else (g + h) j) =
          ((fun j ↦ if j = a then 0 else g j) + (fun j ↦ if j = a then 0 else h j)) := by
        funext j
        by_cases e : j = a <;> simp [e]
      simp only [Pi.add_apply, cycleNext]
      rw [show (fun j ↦ if j = a then 0 else g j + h j) = _ from eq, expect_add]
      ring
    map_smul' := by
      intro t g
      funext i
      have eq : (fun j ↦ if j = a then 0 else (t • g) j) =
          t • (fun j ↦ if j = a then 0 else g j) := by
        funext j
        by_cases e : j = a <;> simp [e]
      change (t • g) i - (P i).expect (fun j ↦ if j = a then 0 else (t • g) j) =
        t * (g i - cycleNext P a g i)
      rw [eq, expect_smul, mul_sub]
      rfl }
  have nonpos (g : α → ℝ) (hg : ∀ i, g i = cycleNext P a g i) (k : α) : g k ≤ 0 := by
    by_contra! pos
    obtain ⟨t, ht, ht'⟩ := exists_between (div_pos pos (show 0 < T k + 1 by
      linarith [time.1 k]))
    have hk := (lt_div_iff₀ (show 0 < T k + 1 by linarith [time.1 k])).mp ht'
    let d := fun j ↦ g j - t * T j
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ d
      (show (Finset.univ : Finset α).Nonempty from ⟨k, Finset.mem_univ k⟩)
    have hd : 0 ≤ d i := le_trans (by unfold d; linarith : 0 ≤ d k) (hi k (Finset.mem_univ k))
    have h := (P i).expect_mono
      (fun j ↦ (if j = a then 0 else g j) - t * (if j = a then 0 else T j))
      (fun _ ↦ d i) (by
        intro j
        by_cases e : j = a
        · simpa [e] using hd
        · simpa [e, d] using hi j (Finset.mem_univ j))
    rw [expect_const, expect_sub, show (P i).expect
      (fun j ↦ t * (if j = a then 0 else T j)) = t * cycleNext P a T i from
        (P i).expect_smul t (fun j ↦ if j = a then 0 else T j)] at h
    change cycleNext P a g i - t * cycleNext P a T i ≤ g i - t * T i at h
    linarith only [h, hg i, congrArg (t * ·) (time.2 i), ht]
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro g hg
    have sol (u : α → ℝ) (hu : L u = 0) (i : α) : u i ≤ 0 :=
      nonpos u (fun j ↦ sub_eq_zero.mp (congrFun hu j)) i
    have e := LinearMap.mem_ker.mp hg
    change g = 0
    funext i
    exact le_antisymm (sol g e i) (neg_nonpos.mp (sol (-g) (by rw [map_neg, e, neg_zero]) i))
  obtain ⟨g, eg⟩ := (LinearMap.injective_iff_surjective.mp inj) f
  refine ⟨g, fun i ↦ sub_eq_iff_eq_add.mp (congrFun eg i), ?_⟩
  intro u hu
  apply inj
  rw [eg]
  exact funext fun i ↦ sub_eq_iff_eq_add.mpr (hu i)

/-- Kac's occupation identity for any flow with a first-step certificate. -/
theorem cycle_occupation (stat : finMixture μ P = μ) (f : α → ℝ)
    (hm : ∀ i, m i = f i + cycleNext P a m i) :
    μ.pmf a * m a = μ.expect f := by
  have e := congrArg μ.expect (funext hm)
  change μ.expect m = μ.expect (f + cycleNext P a m) at e
  rw [expect_add] at e
  unfold cycleNext at e
  rw [← expect_finMixture, stat] at e
  have eq : (fun j ↦ if j = a then 0 else m j) =
      (fun j ↦ m j - (if j = a then m a else 0)) := by
    funext j
    by_cases h : j = a <;> simp [h]
  rw [eq, expect_sub] at e
  have mass : μ.expect (fun j ↦ if j = a then m a else 0) = μ.pmf a * m a := by
    simp [expect_eq_sum, smul_eq_mul]
  rw [mass] at e
  linarith only [e]

/-- The mean return time is the reciprocal stationary frequency. -/
theorem CycleTime.kac (time : CycleTime P a T) (stat : finMixture μ P = μ) :
    μ.pmf a * T a = 1 :=
  (cycle_occupation stat (fun _ ↦ 1) time.2).trans (expect_const _ _)

/-- For a centered flow, the two cycle equations give the long-run
second moment per period. The inputs m and s are respectively first and
second moments until the next visit, including today's reward. -/
theorem CycleTime.variance_rate (time : CycleTime P a T) (stat : finMixture μ P = μ)
    (center : μ.expect c = 0)
    (hm : ∀ i, m i = c i + cycleNext P a m i)
    (hs : ∀ i, s i = (c i ^ 2 + 2 * c i * cycleNext P a m i) + cycleNext P a s i)
    (F : ℕ → α → ℝ → ℝ) (zero : ∀ i z, F 0 i z = z ^ 2)
    (step : ∀ n i z, F (n + 1) i z = (P i).expect fun j ↦ F n j (z + c i)) :
    Tendsto (fun n : ℕ ↦ μ.expect (fun i ↦ F n i 0) / n) atTop (𝓝 (s a / T a)) := by
  have one := time.kac stat
  have pos : μ.pmf a ≠ 0 := left_ne_zero_of_mul_eq_one one
  have ma := (mul_eq_zero.mp ((cycle_occupation stat c hm).trans center)).resolve_left pos
  have cont (i : α) : cycleNext P a m i = (P i).expect m := by
    apply congrArg (P i).expect
    funext j
    by_cases e : j = a <;> simp [e, ma]
  have hv (i : α) (_ : 0 < μ.pmf i) : c i + ((P i).expect m - m i) = 0 := by
    linarith only [cont i, hm i]
  have h := reward_variance_rate stat hv F zero step
  have row (i : α) : (P i).expect (fun j ↦ (m j - (P i).expect m) ^ 2) =
      (P i).expect (fun j ↦ m j ^ 2) - ((P i).expect m) ^ 2 := by
    have add (f g : α → ℝ) : (P i).expect (fun j ↦ f j + g j) =
        (P i).expect f + (P i).expect g := (P i).expect_add f g
    have mul (t : ℝ) (f : α → ℝ) : (P i).expect (fun j ↦ t * f j) =
        t * (P i).expect f := (P i).expect_smul t f
    simp only [sub_sq, mul_right_comm (2 : ℝ) (m _) ((P i).expect m), add,
      expect_sub, mul, expect_const]
    ring
  have occ := cycle_occupation stat (fun i ↦ c i ^ 2 + 2 * c i * cycleNext P a m i) hs
  have eq (i : α) : c i ^ 2 + 2 * c i * cycleNext P a m i =
      m i ^ 2 - ((P i).expect m) ^ 2 := by
    rw [hm i, cont]
    ring
  simp only [eq, expect_sub] at occ
  simp only [row, expect_sub] at h
  have ratio : μ.pmf a * s a = s a / T a := by
    rw [eq_div_iff (right_ne_zero_of_mul_eq_one one), mul_right_comm, one, one_mul]
  rwa [← expect_finMixture, stat, ← occ, ratio] at h

end

end MathEconLib.Probability.FinDist
