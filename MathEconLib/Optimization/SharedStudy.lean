/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.OutageStudy
import Mathlib.Tactic.Linarith

/-!
# One study for several capital projects

A government pays once and observes one report before choosing a bundle.
Report-specific benefits are conditional expected present values. Costs are
fixed. A finite menu can impose capital limits, exclusions or prerequisites.
The fee comes from a separate research budget so both decisions face the same menu.

The standalone prices from #1676 add when every subset is feasible. A constraint
changes the fee by the difference between its cost before and after learning.
No independence of project benefits is assumed. See MathEconLib #1698.
-/

@[expose] public noncomputable section

namespace MathEconLib.Optimization.SharedStudy

open Probability

variable {I T : Type*} [Fintype T] (π : FinDist T) (g : T → I → ℝ) (c : I → ℝ)
  {F : Finset (Finset I)} (h : F.Nonempty)

/-- Highest net value available from a feasible bundle. -/
def best (z : I → ℝ) : ℝ := F.sup' h fun s ↦ ∑ i ∈ s, (z i - c i)

/-- Project values before the report. -/
def prior (i : I) : ℝ := π.expect fun t ↦ g t i

/-- Maximum study expenditure relative to choosing the best fixed bundle. -/
def fee : ℝ := π.expect (fun t ↦ best c h (g t)) - best c h (prior π g)

private theorem expect_sum (s : Finset I) (v : T → I → ℝ) :
    π.expect (fun t ↦ ∑ i ∈ s, v t i) = ∑ i ∈ s, π.expect (fun t ↦ v t i) := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- The blind benchmark is attained by a single feasible bundle. -/
theorem fixed_optimum :
    IsGreatest {r | ∃ s ∈ F, π.expect (fun t ↦ ∑ i ∈ s, (g t i - c i)) = r}
      (best c h (prior π g)) := by
  have he (s : Finset I) : π.expect (fun t ↦ ∑ i ∈ s, (g t i - c i)) =
      ∑ i ∈ s, (prior π g i - c i) := by
    rw [expect_sum π s (fun t i ↦ g t i - c i)]
    simp only [FinDist.expect_sub, FinDist.expect_const, prior]
  constructor
  · obtain ⟨s, hs, hv⟩ := Finset.exists_mem_eq_sup' h
      (fun s ↦ ∑ i ∈ s, (prior π g i - c i))
    exact ⟨s, hs, (he s).trans hv.symm⟩
  · rintro _ ⟨s, hs, rfl⟩
    rw [he]
    exact Finset.le_sup' (fun s ↦ ∑ i ∈ s, (prior π g i - c i)) hs

/-- Each report can attain its own optimum, including ties and null reports. -/
theorem informed_optimum :
    IsGreatest {r | ∃ b : T → Finset I, (∀ t, b t ∈ F) ∧
      π.expect (fun t ↦ ∑ i ∈ b t, (g t i - c i)) = r}
      (π.expect fun t ↦ best c h (g t)) := by
  constructor
  · choose b hb he using fun t ↦ Finset.exists_mem_eq_sup' h
      (fun s ↦ ∑ i ∈ s, (g t i - c i))
    exact ⟨b, hb, congrArg π.expect (funext fun t ↦ (he t).symm)⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact π.expect_mono _ _ fun t ↦
      Finset.le_sup' (fun s ↦ ∑ i ∈ s, (g t i - c i)) (hb t)

/-- Some report-contingent investment plan covers the fee exactly up to this price. -/
theorem study_pays_iff (price : ℝ) :
    (∃ b : T → Finset I, (∀ t, b t ∈ F) ∧ best c h (prior π g) ≤
      π.expect (fun t ↦ ∑ i ∈ b t, (g t i - c i)) - price) ↔ price ≤ fee π g c h := by
  have opt := informed_optimum π g c h
  unfold fee
  constructor
  · rintro ⟨b, hb, hp⟩
    have hu : π.expect (fun t ↦ ∑ i ∈ b t, (g t i - c i)) ≤
        π.expect (fun t ↦ best c h (g t)) := opt.2 ⟨b, hb, rfl⟩
    linarith
  · intro hp
    obtain ⟨b, hb, he⟩ := opt.1
    exact ⟨b, hb, by rw [he]; linarith⟩

/-- The planner may ignore the report. -/
theorem fee_nonneg : 0 ≤ fee π g c h := by
  obtain ⟨s, hs, he⟩ := (fixed_optimum π g c h).1
  exact sub_nonneg.mpr ((informed_optimum π g c h).2 ⟨fun _ ↦ s, fun _ ↦ hs, he⟩)

/-- Learning has zero value precisely when one feasible bundle is optimal
for every positive-mass report. Ties need no common tie-breaking rule. -/
theorem fee_eq_zero_iff :
    fee π g c h = 0 ↔ ∃ s ∈ F, ∀ t, 0 < π.pmf t →
      (∑ i ∈ s, (g t i - c i)) = best c h (g t) := by
  constructor
  · intro hz
    obtain ⟨s, hs, he⟩ := (fixed_optimum π g c h).1
    refine ⟨s, hs, ?_⟩
    let v := fun t ↦ (∑ i ∈ s, (g t i - c i)) - best c h (g t)
    have hv : π.expect v = 0 := by
      unfold v
      rw [FinDist.expect_sub, he]
      exact sub_eq_zero.mpr (sub_eq_zero.mp hz).symm
    have hu (t : T) : v t ≤ π.expect v := by
      rw [hv]
      exact sub_nonpos.mpr (Finset.le_sup' (fun u ↦ ∑ i ∈ u, (g t i - c i)) hs)
    intro t ht
    exact sub_eq_zero.mp ((FinDist.eq_expect_of_pmf_pos_of_forall_le_expect hu ht).trans hv)
  · rintro ⟨s, hs, he⟩
    refine le_antisymm (sub_nonpos.mpr ?_) (fee_nonneg π g c h)
    have hu : π.expect (fun t ↦ ∑ i ∈ s, (g t i - c i)) ≤ best c h (prior π g) :=
      (fixed_optimum π g c h).2 ⟨s, hs, rfl⟩
    exact (π.expect_mono_of_support _ _ fun t ht ↦
      (he t (Finset.mem_filter.mp ht).2).symm.le).trans hu

variable [Fintype I]

/-- Foregone value from the menu restriction at a given benefit vector. -/
def loss (z : I → ℝ) : ℝ := (∑ i, max (z i - c i) 0) - best c h z

/-- Restrictions can only reduce the best available portfolio value. -/
theorem loss_nonneg (z : I → ℝ) : 0 ≤ loss c h z := by
  refine sub_nonneg.mpr (Finset.sup'_le h _ fun s _ ↦ ?_)
  calc
    _ ≤ ∑ i ∈ s, max (z i - c i) 0 := Finset.sum_le_sum fun _ _ ↦ le_max_left _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun _ _ _ ↦ le_max_right _ _

/-- Start with the standalone study prices. Add the cost of the restriction before
learning and subtract its expected cost after learning. -/
theorem fee_decomposition :
    fee π g c h = (∑ i, OutageStudy.fee π (fun t ↦ g t i) (c i)) +
      loss c h (prior π g) - π.expect (fun t ↦ loss c h (g t)) := by
  unfold fee loss OutageStudy.fee prior
  rw [Finset.sum_sub_distrib, FinDist.expect_sub,
    expect_sum π Finset.univ (fun t i ↦ max (g t i - c i) 0)]
  ring

/-- Free selection makes the loss zero by taking precisely profitable projects. -/
theorem loss_univ (z : I → ℝ) : loss c Finset.univ_nonempty z = 0 := by
  refine le_antisymm (sub_nonpos.mpr ?_) (loss_nonneg c _ z)
  let s := Finset.univ.filter fun i ↦ 0 < z i - c i
  have he : (∑ i, max (z i - c i) 0) = ∑ i ∈ s, (z i - c i) := by
    unfold s
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  rw [he]
  exact Finset.le_sup' (fun u ↦ ∑ i ∈ u, (z i - c i)) (Finset.mem_univ s)

/-- One shared study is worth the sum of the individual fees when every
subset can be chosen, even with perfectly correlated project gains. -/
theorem fee_univ :
    fee π g c Finset.univ_nonempty = ∑ i, OutageStudy.fee π (fun t ↦ g t i) (c i) := by
  rw [fee_decomposition]
  simp only [loss_univ, FinDist.expect_const, add_zero, sub_zero]

end MathEconLib.Optimization.SharedStudy
