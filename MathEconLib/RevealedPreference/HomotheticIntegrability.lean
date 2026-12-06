/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.ForMathlib.DirectionalCurvature
public import MathEconLib.RevealedPreference.UnitExpenditure
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Integrability for demand proportional to income

This module adapts the sufficiency direction of Hurwicz and Uzawa's integrability
criterion to finite commodity demand of the form `x(p,m) = m • b(p)`. On a supplied
open convex domain of strictly positive prices, suppose that unit-income demand
is nonnegative, differentiable, exhausts the budget, and satisfies Slutsky symmetry
and negative semidefiniteness. Then one utility has `x(p,m)` as its unique maximizer
over nonnegative affordable bundles at each price in the domain and each positive income.

For this income specification the income term in the Slutsky matrix is symmetric.
Hence symmetry makes the unit-income demand field a gradient on the convex price
domain by the Poincaré lemma. If `f` is its potential and `r` a reference price,
`e(p) = exp(f(p) - f(r))` solves `∇e(p) = e(p) • b(p)` with `e(r) = 1`.
Slutsky negativity bounds unit expenditure by its tangent along every price
segment. Walras' law gives contact at the chosen price. The direct Hicksian
choice theorem applies this support inequality and the price gradient to obtain
the singleton demand.

## References

Leonid Hurwicz and Hirofumi Uzawa (1971), *On the Integrability of Demand Functions*,
in *Preferences, Utility, and Demand: A Minnesota Symposium*, pp. 114–148.
[Cambridge reprint](https://doi.org/10.1017/CBO9780511664496.004).
-/

@[expose] public section

noncomputable section
namespace MathEconLib.RevealedPreference

open Set
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On an open convex price domain, unit-income Slutsky symmetry and negativity,
together with Walras' law, construct a normalized positive unit expenditure
with the observed price gradient and global supporting plans. -/
theorem exists_unitExpenditure_of_homothetic_slutsky {P : Set V} (hP : Convex ℝ P)
    (ho : IsOpen P) {b : V → V →L[ℝ] ℝ} (hd : DifferentiableOn ℝ b P)
    (hs : ∀ p ∈ P, ∀ v w, fderiv ℝ b p v w = fderiv ℝ b p w v)
    (hn : ∀ p ∈ P, ∀ v, fderiv ℝ b p v v + (b p v) ^ 2 ≤ 0)
    (hw : ∀ p ∈ P, b p p = 1) {r : V} (_hr : r ∈ P) :
    ∃ e : V → ℝ, e r = 1 ∧ (∀ p, 0 < e p) ∧
      (∀ p ∈ P, HasFDerivAt e (e p • b p) p) ∧
      ∀ p ∈ P, ∀ q ∈ P, e q ≤ e p * b p q := by
  obtain ⟨f, hf⟩ := hP.exists_forall_hasFDerivAt_of_fderiv_symmetric ho hd hs
  let e (p : V) := Real.exp (f p - f r)
  have he (p) (hp : p ∈ P) : HasFDerivAt e (e p • b p) p := by
    exact ((hf p hp).sub_const (f r)).exp
  refine ⟨e, by simp [e], fun _ ↦ Real.exp_pos _, he, ?_⟩
  intro p hp q hq
  have curv (s v : V) (t : ℝ) (ht : s + t • v ∈ P) : ∃ a : ℝ, a ≤ 0 ∧
      HasDerivAt (fun u : ℝ ↦ (e (s + u • v) • b (s + u • v)) v) a t := by
    let w := s + t • v
    have hline : HasDerivAt (fun u : ℝ ↦ s + u • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add s
    have he' := (he w ht).comp_hasDerivAt t hline
    have hb' := (hd.differentiableAt (ho.mem_nhds ht)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) v w)
    have hb'' := hb'.comp_hasDerivAt t hline
    refine ⟨e w * (fderiv ℝ b w v v + (b w v) ^ 2),
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hn w ht v), ?_⟩
    convert he'.fun_mul hb'' using 1 <;> simp [w, sq]
    ring
  have h := hP.le_tangent_of_directional_curvature he curv hp hq
  simpa [map_sub, hw p hp, mul_sub] using h

/-- Native finite-bundle homothetic Slutsky integrability. The rank-one income
term is symmetric, so symmetry can be stated for the price derivative alone.
A single utility uniquely rationalizes demand on every budget of nonnegative
bundles at positive income in the price domain. -/
theorem exists_utility_unique_bundle_demand_of_slutsky
    {L : ℕ} {P : Set (Bundle L)} {b : Bundle L → Bundle L}
    (hc : Convex ℝ P) (ho : IsOpen P)
    (hprice : ∀ p ∈ P, ∀ i, 0 < p i)
    (hd : DifferentiableOn ℝ b P)
    (hs : ∀ p ∈ P, ∀ v w, dot w (fderiv ℝ b p v) = dot v (fderiv ℝ b p w))
    (hn : ∀ p ∈ P, ∀ v, dot v (fderiv ℝ b p v) + (dot v (b p)) ^ 2 ≤ 0)
    (hw : ∀ p ∈ P, dot p (b p) = 1)
    (hnonneg : ∀ p ∈ P, Nonnegative (b p)) :
    ∃ U : Utility L, ∀ (p : P) (m : ℝ), 0 < m →
      Choice.maximizers (Preferences.Preference.ofUtility U)
        {y | Nonnegative y ∧ dot p y ≤ m} = {m • b p} := by
  classical
  by_cases hP : P.Nonempty
  · obtain ⟨r, hr⟩ := hP
    have hder (p : Bundle L) (hp : p ∈ P) :
        HasFDerivAt (fun q ↦ bundleCost (b q))
          (bundleCost.comp (fderiv ℝ b p)) p :=
      bundleCost.hasFDerivAt.comp p ((hd p hp).differentiableAt (ho.mem_nhds hp)).hasFDerivAt
    have hd' : DifferentiableOn ℝ (fun p ↦ bundleCost (b p)) P :=
      fun p hp ↦ (hder p hp).differentiableAt.differentiableWithinAt
    have hs' : ∀ p ∈ P, ∀ v w,
        fderiv ℝ (fun q ↦ bundleCost (b q)) p v w =
          fderiv ℝ (fun q ↦ bundleCost (b q)) p w v := by
      intro p hp v w
      rw [(hder p hp).fderiv]
      simpa only [ContinuousLinearMap.comp_apply, bundleCost_apply] using hs p hp v w
    have hn' : ∀ p ∈ P, ∀ v,
        fderiv ℝ (fun q ↦ bundleCost (b q)) p v v + (bundleCost (b p) v) ^ 2 ≤ 0 := by
      intro p hp v
      rw [(hder p hp).fderiv]
      simpa only [ContinuousLinearMap.comp_apply, bundleCost_apply] using hn p hp v
    obtain ⟨e, _, hpos, he, hsupport⟩ :=
      exists_unitExpenditure_of_homothetic_slutsky hc ho hd' hs' hn'
        (by simpa only [bundleCost_apply] using hw) hr
    apply exists_utility_unique_bundle_demand_of_unitExpenditure ho hprice
      (fun p _ ↦ hpos p) (e := e)
    · intro p hp
      simpa only [map_smul] using he p hp
    · simpa only [bundleCost_apply] using hsupport
    · exact hw
    · exact hnonneg
  · exact ⟨fun _ ↦ 0, fun p ↦ (hP ⟨p, p.property⟩).elim⟩

end MathEconLib.RevealedPreference
