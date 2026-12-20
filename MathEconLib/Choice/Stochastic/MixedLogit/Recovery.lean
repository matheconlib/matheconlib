/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.MixedLogit.Basic
import MathEconLib.ForMathlib.Schauder
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Lattice

/-!
# Recovery of normalized attractiveness

A continuous face-preserving share map attains every target in the closed simplex.
Schauder's theorem applies to the normalized adjustment toward underpredicted shares.
At a fixed point, face preservation rules out overprediction, and adding up gives
exact recovery. Strict group gains then make the recovered profile unique.
-/

@[expose] public section

namespace MathEconLib.Choice.Stochastic.MixedLogit

open scoped BigOperators

variable {J : Type*} [Fintype J]

private theorem compact_simplex : IsCompact (simplex J) := by
  have hc : IsClosed (simplex J) := by
    change IsClosed (Set.Ici (0 : J → ℝ) ∩ {x | ∑ j, x j = 1})
    exact isClosed_Ici.inter (isClosed_eq
      (continuous_finsetSum _ (fun j _ => continuous_apply j)) continuous_const)
  apply (isCompact_Icc : IsCompact (Set.Icc (0 : J → ℝ) 1)).of_isClosed_subset hc
  exact fun x hx => ⟨hx.1, (asFinDist x hx).pmf_le_one⟩

private theorem convex_simplex : Convex ℝ (simplex J) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

private theorem eq_of_share_le {x y : J → ℝ} (hx : x ∈ simplex J)
    (hy : y ∈ simplex J) (h : x ≤ y) : x = y := by
  funext j
  apply le_antisymm (h j)
  by_contra! hj
  have ht := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => h i)
    ⟨j, Finset.mem_univ j, hj⟩
  exact (hx.2.trans hy.2.symm).not_lt ht

/-- Continuity and preservation of zero faces suffice for attainment, including
boundary targets. Strict group gains are not needed for existence. -/
theorem ShareSystem.exists_inverse {F : (J → ℝ) → J → ℝ} (hF : ShareSystem F)
    (s : J → ℝ) (hs : s ∈ simplex J) : ∃ x ∈ simplex J, F x = s := by
  let w (x : J → ℝ) (j : J) := max (s j - F x j) 0
  let a (x : J → ℝ) := ∑ j, w x j
  let g (x : J → ℝ) (j : J) := (x j + w x j) / (1 + a x)
  have hw (x : J → ℝ) (j : J) : 0 ≤ w x j := le_max_right _ _
  have ha (x : J → ℝ) : 0 ≤ a x := Finset.sum_nonneg fun j _ => hw x j
  have hd (x : J → ℝ) : 0 < 1 + a x := by linarith [ha x]
  have hcw (j : J) : ContinuousOn (fun x => w x j) (simplex J) :=
    (continuousOn_const.sub ((continuous_apply j).comp_continuousOn hF.continuous)).sup
      continuousOn_const
  have hca : ContinuousOn a (simplex J) := continuousOn_finsetSum _ (fun j _ => hcw j)
  have hcg : ContinuousOn g (simplex J) := by
    apply continuousOn_pi.mpr
    intro j
    exact ((continuous_apply j).continuousOn.add (hcw j)).div
      (continuousOn_const.add hca) (fun x _ => (hd x).ne')
  have hgm : Set.MapsTo g (simplex J) (simplex J) := by
    intro x hx
    refine ⟨fun j => div_nonneg (add_nonneg (hx.1 j) (hw x j)) (hd x).le, ?_⟩
    simp only [g, ← Finset.sum_div, Finset.sum_add_distrib, hx.2]
    exact div_self (hd x).ne'
  obtain ⟨x, hx, hg⟩ := hcg.exists_fixedPt_of_isConvex_isCompact
    compact_simplex convex_simplex ⟨s, hs⟩ hgm
  have he (j : J) : x j + w x j = x j * (1 + a x) :=
    (div_eq_iff (hd x).ne').mp (congrFun hg j)
  refine ⟨x, hx, ?_⟩
  by_cases hz : a x = 0
  · apply Eq.symm
    apply eq_of_share_le hs (hF.maps hx)
    intro j
    have hj : w x j ≤ a x := Finset.single_le_sum (fun k _ => hw x k) (Finset.mem_univ j)
    have hm : s j - F x j ≤ w x j := le_max_left _ _
    linarith
  · apply eq_of_share_le (hF.maps hx) hs
    intro j
    by_contra! hj
    have hwj : w x j = 0 := max_eq_right (by linarith)
    have hxj : x j = 0 := by
      have hp : 0 < a x := lt_of_le_of_ne (ha x) (Ne.symm hz)
      nlinarith [he j]
    have hf := hF.face x hx j hxj
    linarith [hs.1 j]

/-- Strict group gains identify the normalized attractiveness vector from its shares. -/
theorem Gains.injOn {F : (J → ℝ) → J → ℝ} (hg : Gains F) :
    Set.InjOn F (simplex J) := by
  classical
  intro x hx y hy he
  apply eq_of_share_le hx hy
  intro i
  by_contra! hi
  let S := Finset.univ.filter fun j => y j < x j
  have hin (j) (hj : j ∈ S) : y j < x j := (Finset.mem_filter.mp hj).2
  have hout (j) (hj : j ∉ S) : x j ≤ y j :=
    le_of_not_gt fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have ht := hg x hx y hy S ⟨i, by simp [S, hi]⟩ hin hout
  rw [he] at ht
  exact (lt_irrefl _) ht

/-- Every target share vector has exactly one normalized attractiveness profile. -/
theorem ShareSystem.existsUnique_inverse {F : (J → ℝ) → J → ℝ}
    (hF : ShareSystem F) (hg : Gains F) (s : J → ℝ) (hs : s ∈ simplex J) :
    ∃! x, x ∈ simplex J ∧ F x = s := by
  obtain ⟨x, hx, he⟩ := hF.exists_inverse s hs
  exact ⟨x, ⟨hx, he⟩, fun _ hy => hg.injOn hy.1 hx (hy.2.trans he.symm)⟩

end MathEconLib.Choice.Stochastic.MixedLogit
