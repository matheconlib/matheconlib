/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Repairing benefit cliffs with capped supplements

On a finite earnings grid, compare disposable income at each point with every point at
weakly lower earnings. A retention rate of zero removes downward jumps. A positive rate
requires disposable income to rise by at least that fraction of each earnings gain.
Equal earnings force equal final disposable income. The schedule is fixed, with no
behavioral response. The distribution weights costs only, so every grid point constrains
the repair, including points with zero weight.
-/

public section

namespace MathEconLib.Probability.FinDist.Examples

variable {α : Type*} [Fintype α] (d : FinDist α)

section Cliffs

variable (earn net : α → ℝ) (rate : ℝ)

/-- Minimum supplement at a given earnings point to preserve a specified fraction
of gross earnings gains. Here net is disposable income before supplements. -/
noncomputable def cliffTopUp (i : α) : ℝ := by
  classical
  exact (Finset.univ.filter fun j ↦ earn j ≤ earn i).sup'
    ⟨i, by simp⟩ (fun j ↦ net j + rate * (earn i - earn j) - net i)

private theorem cliffTopUp_le_iff (i : α) (c : ℝ) :
    cliffTopUp earn net rate i ≤ c ↔
      ∀ j, earn j ≤ earn i → net j + rate * (earn i - earn j) - net i ≤ c := by
  classical
  unfold cliffTopUp
  constructor
  · intro h j hj
    apply le_trans _ h
    have hm : j ∈ Finset.univ.filter (fun a ↦ earn a ≤ earn i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    exact Finset.le_sup' (fun a ↦ net a + rate * (earn i - earn a) - net i) hm
  · intro h
    refine Finset.sup'_le _ _ ?_
    intro j hj
    exact h j (Finset.mem_filter.mp hj).2

private theorem lower_bound (i j : α) (h : earn j ≤ earn i) :
    net j + rate * (earn i - earn j) - net i ≤ cliffTopUp earn net rate i :=
  (cliffTopUp_le_iff earn net rate i _).mp le_rfl j h

/-- The least supplement is feasible simultaneously for every earnings comparison,
including comparisons between tied earnings. At rate zero this removes all downward jumps. -/
theorem cliffTopUp_feasible :
    (∀ i, 0 ≤ cliffTopUp earn net rate i) ∧
    ∀ i j, earn i ≤ earn j →
      net i + cliffTopUp earn net rate i + rate * (earn j - earn i) ≤
        net j + cliffTopUp earn net rate j := by
  constructor
  · intro i
    simpa using lower_bound earn net rate i i le_rfl
  · intro i j hij
    have hi : cliffTopUp earn net rate i ≤
        net j + cliffTopUp earn net rate j - net i - rate * (earn j - earn i) := by
      apply (cliffTopUp_le_iff earn net rate i _).mpr
      intro k hk
      have h := lower_bound earn net rate j k (hk.trans hij)
      simp only [mul_sub] at h ⊢
      linarith only [h]
    linarith only [hi]

/-- Every supplement schedule meeting the retention rule dominates the same repair
pointwise, independently of population weights. -/
theorem cliffTopUp_le {pay : α → ℝ} (h0 : ∀ i, 0 ≤ pay i)
    (hgain : ∀ i j, earn i ≤ earn j →
      net i + pay i + rate * (earn j - earn i) ≤ net j + pay j) :
    ∀ i, cliffTopUp earn net rate i ≤ pay i := by
  intro i
  apply (cliffTopUp_le_iff earn net rate i _).mpr
  intro j hj
  linarith only [hgain j i hj, h0 j]

/-- Exact budget for a supplement-only reform on a finite earnings grid.
No upper bound on the supplement is imposed. -/
theorem cliffRepair_feasible_iff (budget : ℝ) :
    (∃ pay : α → ℝ, (∀ i, 0 ≤ pay i) ∧
      (∀ i j, earn i ≤ earn j →
        net i + pay i + rate * (earn j - earn i) ≤ net j + pay j) ∧
      d.expect pay ≤ budget) ↔ d.expect (cliffTopUp earn net rate) ≤ budget := by
  constructor
  · rintro ⟨pay, h0, hgain, hb⟩
    exact (d.expect_mono _ pay (cliffTopUp_le earn net rate h0 hgain)).trans hb
  · intro hb
    obtain ⟨h0, hgain⟩ := cliffTopUp_feasible earn net rate
    exact ⟨_, h0, hgain, hb⟩

/-- A budget and individual caps are simultaneously feasible precisely when the
least repair passes both tests. Extra aggregate funding cannot offset a binding shortfall
in a single cap. -/
theorem cappedCliffRepair_feasible_iff (cap : α → ℝ) (budget : ℝ) :
    (∃ pay : α → ℝ, (∀ i, 0 ≤ pay i) ∧
      (∀ i j, earn i ≤ earn j →
        net i + pay i + rate * (earn j - earn i) ≤ net j + pay j) ∧
      (∀ i, pay i ≤ cap i) ∧ d.expect pay ≤ budget) ↔
      (∀ i, cliffTopUp earn net rate i ≤ cap i) ∧
        d.expect (cliffTopUp earn net rate) ≤ budget := by
  constructor
  · rintro ⟨pay, h0, hgain, hc, hb⟩
    have h := cliffTopUp_le earn net rate h0 hgain
    exact ⟨fun i ↦ (h i).trans (hc i), (d.expect_mono _ pay h).trans hb⟩
  · rintro ⟨hc, hb⟩
    obtain ⟨h0, hgain⟩ := cliffTopUp_feasible earn net rate
    exact ⟨_, h0, hgain, hc, hb⟩

/-- A cliff can require a supplement even after net income has started rising again.
The last point needs two units despite gaining one unit on the previous point. -/
theorem cliff_persists_after_recovery :
    cliffTopUp (fun i : Fin 3 ↦ (i.val : ℝ))
      (fun i ↦ if i = 0 then 3 else if i = 1 then 0 else 1) 0 2 = 2 := by
  apply le_antisymm
  · apply (cliffTopUp_le_iff _ _ _ _ _).mpr
    intro j _
    fin_cases j <;> norm_num
  · have h := lower_bound (fun i : Fin 3 ↦ (i.val : ℝ))
      (fun i ↦ if i = 0 then 3 else if i = 1 then 0 else 1) 0 2 0 (by norm_num)
    norm_num at h ⊢
    exact h

end Cliffs

end MathEconLib.Probability.FinDist.Examples
