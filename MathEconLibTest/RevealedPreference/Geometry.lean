/-
Copyright (c) 2026 Victor H. Aguiar, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Yuanhongde Wang
-/
module

import MathEconLib.RevealedPreference.AfriatGeometry

/-!
# Independent Afriat geometry clients

This architectural regression deliberately imports the geometry module alone.
Envelope interpolation and halfspace maximization do not depend on GARP, positive
prices, or nonnegative observed choices. Strict increase adds positive prices.
-/

set_option linter.privateModule false

assert_not_exists MathEconLib.RevealedPreference.GraphGARP
assert_not_exists MathEconLib.RevealedPreference.RenyPriceAdmissible

open MathEconLib.RevealedPreference

-- Only the selected support has sign restrictions; no finite observation type is needed.
example {L : ℕ} {T : Type*} (U lam : T → ℝ) (p q : T → Bundle L) (t : T)
    (hp : Nonnegative (p t)) (hne : p t ≠ 0) (hlam : 0 < lam t)
    {x y : Bundle L} (hxy : ∀ i, x i < y i) :
    globalAfriatSupport U lam p q t x < globalAfriatSupport U lam p q t y :=
  globalAfriatSupport_lt_of_all_coordinates_lt U lam p q t hp hne hlam hxy

example {L : ℕ} {T : Type*} [Fintype T] [Nonempty T]
    (U lam : T → ℝ) (p q : T → Bundle L) :
    Continuous (globalAfriatUtility U lam p q) ∧
      ConcaveOn ℝ Set.univ (globalAfriatUtility U lam p q) :=
  ⟨globalAfriatUtility_continuous U lam p q, globalAfriatUtility_concaveOn U lam p q⟩

example {L : ℕ} {T : Type*} [Fintype T] [Nonempty T]
    (U lam : T → ℝ) (p q : T → Bundle L)
    (hA : AfriatInequalities U lam p q) (t : T) :
    globalAfriatUtility U lam p q (q t) = U t :=
  globalAfriatUtility_eq_observed U lam p q hA t

example {L : ℕ} {T : Type*} [Fintype T] [Nonempty T]
    (U lam : T → ℝ) (p q : T → Bundle L)
    (hA : AfriatInequalities U lam p q) (t : T) (hlam : 0 ≤ lam t)
    {y : Bundle L} (hy : dot (p t) y ≤ dot (p t) (q t)) :
    globalAfriatUtility U lam p q y ≤ globalAfriatUtility U lam p q (q t) :=
  globalAfriatUtility_le_observed_of_dot_le U lam p q hA t hlam hy

example {L : ℕ} {T : Type*} [Fintype T] [Nonempty T]
    (U lam : T → ℝ) (p q : T → Bundle L)
    (hA : AfriatInequalities U lam p q) (t : T) (hlam : 0 < lam t)
    {y : Bundle L} (hy : dot (p t) y < dot (p t) (q t)) :
    globalAfriatUtility U lam p q y < globalAfriatUtility U lam p q (q t) :=
  globalAfriatUtility_lt_observed_of_dot_lt U lam p q hA t hlam hy

example {L : ℕ} {T : Type*} [Fintype T] [Nonempty T]
    (U lam : T → ℝ) (p q : T → Bundle L)
    (hp : ∀ t i, 0 < p t i) (hpos : PositiveMultipliers lam) :
    StrictMono (globalAfriatUtility U lam p q) :=
  strictlyIncreasing_iff_strictMono.mp
    (globalAfriatUtility_strictlyIncreasing U lam p q hp hpos)

-- If only the own plane binds, a distinct bundle on the budget frontier forces
-- a second optimum. The frontier bundle itself need not be optimal.
example {L : ℕ} {T : Type*} [Fintype T] [Nonempty T]
    (D : Dataset L T) (U lam : T → ℝ)
    (hA : AfriatInequalities U lam D.price D.choice) (t : T) (hlam : 0 ≤ lam t)
    (hslack : ∀ s, s ≠ t → U t < globalAfriatSupport U lam D.price D.choice s (D.choice t))
    {y : Bundle L} (hy : Nonnegative y) (hne : y ≠ D.choice t)
    (hcost : dot (D.price t) y = dot (D.price t) (D.choice t)) :
    ∃ z, Affordable D t z ∧ z ≠ D.choice t ∧
      IsMaxOn (globalAfriatUtility U lam D.price D.choice) {w | Affordable D t w} z := by
  let S := {w | Affordable D t w}
  let u := globalAfriatUtility U lam D.price D.choice
  have hlin : IsLinearMap ℝ (expenditure D t) :=
    ⟨fun _ _ ↦ dotProduct_add _ _ _, fun _ _ ↦ dotProduct_smul _ _ _⟩
  have hS : StarConvex ℝ (D.choice t) S :=
    ((convex_Ici (0 : Bundle L)).inter
      (convex_halfSpace_le hlin (expenditure D t (D.choice t)))).starConvex (affordable_choice D t)
  have ht := globalAfriatUtility_eq_observed U lam D.price D.choice hA t
  have hmax : IsMaxOn u S (D.choice t) := by
    apply (isMaxOn_globalAfriatUtility_iff U lam D.price D.choice hS).mpr
    intro w hw
    refine ⟨t, (globalAfriatSupport_choice_self _ _ _ _ t).trans ht.symm, ?_⟩
    rw [dot_sub]
    exact mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hw.2)
  have hnot : ¬ ∀ z ∈ S, z ≠ D.choice t → u z < u (D.choice t) := by
    intro h
    obtain ⟨s, hs, hd⟩ :=
      (globalAfriatUtility_strictMax_iff U lam D.price D.choice hS).mp h y ⟨hy, hcost.le⟩ hne
    have heq : s = t := by
      by_contra hne'
      exact (hslack s hne').ne (hs.trans ht).symm
    subst s
    rw [dot_sub, hcost, sub_self, mul_zero] at hd
    exact lt_irrefl _ hd
  push Not at hnot
  obtain ⟨z, hz, hz', hle⟩ := hnot
  exact ⟨z, hz, hz', isMaxOn_iff.mpr fun w hw ↦ (isMaxOn_iff.mp hmax w hw).trans hle⟩

-- At a kink with binding prices (1,2) and (2,1), equal counterfactual prices
-- select the bundle uniquely. Which plane certifies the loss depends on the trade.
example {T : Type*} [Fintype T] [Nonempty T]
    (U lam : T → ℝ) (p q : T → Bundle 2) (i j : T)
    (hi : p i = ![1, 2]) (hj : p j = ![2, 1]) (hli : 0 < lam i) (hlj : 0 < lam j)
    (x : Bundle 2)
    (hix : globalAfriatSupport U lam p q i x = globalAfriatUtility U lam p q x)
    (hjx : globalAfriatSupport U lam p q j x = globalAfriatUtility U lam p q x) :
    ∀ y ∈ {w : Bundle 2 | w 0 + w 1 ≤ x 0 + x 1}, y ≠ x →
      globalAfriatUtility U lam p q y < globalAfriatUtility U lam p q x := by
  have hlin : IsLinearMap ℝ (fun w : Bundle 2 ↦ w 0 + w 1) :=
    ⟨fun _ _ ↦ add_add_add_comm _ _ _ _, fun a w ↦ (smul_add a (w 0) (w 1)).symm⟩
  have hS := (convex_halfSpace_le hlin (x 0 + x 1)).starConvex (x := x) le_rfl
  apply (globalAfriatUtility_strictMax_iff U lam p q hS).mpr
  intro y hy hne
  change y 0 + y 1 ≤ x 0 + x 1 at hy
  by_cases h : y 1 < x 1
  · refine ⟨i, hix, mul_neg_of_pos_of_neg hli ?_⟩
    simp [hi, dot, dotProduct, Fin.sum_univ_succ]
    linarith
  · have h0 : y 0 < x 0 := by
      by_contra hn
      apply hne
      exact funext (Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩)
    refine ⟨j, hjx, mul_neg_of_pos_of_neg hlj ?_⟩
    simp [hj, dot, dotProduct, Fin.sum_univ_succ]
    linarith
