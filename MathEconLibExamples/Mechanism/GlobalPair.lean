/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Mechanism.Core.Environment
public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A welfare lower bound for Global Pair on the circle

Two facilities open at a pair of reports sampled in proportion to their geodesic
distance. With no payments, each agent values a pair at minus the distance to the nearer
facility. For every factor strictly below `3s / (s + 1)`, there is a truthful profile of
`s + 2` agents where expected total travel exceeds that factor times the optimum.
This gives the lower bounds `2`, `9/4` and `12/5` at four, five and six agents.

We work in quarter-turn units. The lottery uses ordered pairs: both orientations have
the same weight and service cost, and coincident reports have zero weight. The witnesses
have positive normalizers and positive optimal costs. No rule at unanimity is needed.

## References

Yuanhongde Wang (2026), *An 11/8-Approximation and Exact Certificates for Strategyproof
Facility Location on a Circle*, Theorem 6.1, lower-bound argument in Section 6.2.
[DOI](https://doi.org/10.5281/zenodo.24922314).
The [source](https://github.com/zianyan233/circle-facility-location) Lean file
`lean/CircleFacilityLocation.lean` checks the short-arc algebra and limit. Here we also
derive the lottery costs from the profiles and prove optimality against arbitrary sites.
This does not prove strategyproofness, the matching upper bounds or the one-facility result.
-/

noncomputable section

open Filter MathEconLib.Mechanism MathEconLib.Probability
open scoped Topology

namespace MathEconLib.Examples.Mechanism.GlobalPair

local notation "Site" => AddCircle (4 : ℝ)

private def reports (s : ℕ) (a b c : Site) : Fin s ⊕ Bool → Site
  | .inl _ => a
  | .inr true => b
  | .inr false => c

private def cost (s : ℕ) (x : Fin s ⊕ Bool → Site) (y : Site × Site) : ℝ :=
  -(QuasilinearEnvironment.ofPrivate
    (fun (_ : Fin s ⊕ Bool) (t : Site) (z : Site × Site) ↦
      -min (dist t z.1) (dist t z.2))).totalValue x y

private lemma cost_reports (s : ℕ) (a b c u v : Site) :
    cost s (reports s a b c) (u, v) =
      s * min (dist a u) (dist a v) + min (dist b u) (dist b v) +
        min (dist c u) (dist c v) := by
  simp [cost, Fintype.sum_sum_type, reports]
  ring

-- Among three occupied sites two must use the same facility.
private lemma cost_lower (s : ℕ) (hs : 0 < s) (a b c : Site) (e : ℝ)
    (hab : dist a b = e) (hac : dist a c = 1) (hbc : dist b c = 1 - e)
    (he : e < 1 / 2) (y : Site × Site) :
    e ≤ cost s (reports s a b c) y := by
  obtain ⟨u, v⟩ := y
  rw [cost_reports]
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ha := le_mul_of_one_le_left
    (le_min (dist_nonneg (x := a) (y := u)) (dist_nonneg (x := a) (y := v))) hs'
  refine le_trans ?_ (add_le_add (add_le_add ha le_rfl) le_rfl)
  have h₁ := dist_triangle_right a b u
  have h₂ := dist_triangle_right a b v
  have h₃ := dist_triangle_right a c u
  have h₄ := dist_triangle_right a c v
  have h₅ := dist_triangle_right b c u
  have h₆ := dist_triangle_right b c v
  have hnonneg (p q : Site) : 0 ≤ dist p q := dist_nonneg
  simp only [min_def]
  split_ifs <;> linarith [hnonneg a u, hnonneg a v, hnonneg b u, hnonneg b v,
    hnonneg c u, hnonneg c v]

-- Count both orientations, retaining the multiplicity of the first site.
private lemma weighted_pairs (s : ℕ) (a b c : Site) (f : Site → Site → ℝ)
    (hf : ∀ u v, f u v = f v u) :
    let x := reports s a b c
    ∑ ij : (Fin s ⊕ Bool) × (Fin s ⊕ Bool),
      dist (x ij.1) (x ij.2) * f (x ij.1) (x ij.2) =
      2 * (s * dist a b * f a b + s * dist a c * f a c + dist b c * f b c) := by
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, reports,
    dist_comm b a, dist_comm c a, dist_comm c b, hf b a, hf c a, hf c b]
  ring

-- Use continuity after cancelling the optimal cost. At zero the ratio itself is undefined.
private lemma short_arc (s r : ℝ) (hs : 0 ≤ s) (hr : r < 3 * s / (s + 1)) :
    ∃ e : ℝ, 0 < e ∧ e < 1 / 2 ∧ r * (s * e + s + (1 - e)) < s * (3 - 2 * e) := by
  have h : ∀ᶠ e : ℝ in 𝓝[>] 0, r * (s * e + s + (1 - e)) < s * (3 - 2 * e) := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hrMul := (lt_div_iff₀ (by linarith : 0 < s + 1)).mp hr
    apply ContinuousAt.eventually_lt
    · fun_prop
    · fun_prop
    · linarith
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num))
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  exact (hpos.and (hsmall.and h)).exists

private lemma arc_dist (x y : ℝ) (hxy : x ≤ y) (h : y - x ≤ 2) :
    dist (x : Site) (y : Site) = y - x := by
  rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub,
    (AddCircle.norm_coe_eq_abs_iff 4 (by norm_num)).mpr, abs_of_nonneg (sub_nonneg.mpr hxy)]
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  norm_num
  exact sub_le_iff_le_add.mp h

/-- Every factor below `3s / (s + 1)` fails at some truthful profile of `s + 2` agents.
The benchmark minimizes total travel over the entire circle, not just the reports.
The positive normalizer and the mass equations specify Global Pair on this profile. -/
public theorem exists_globalPair_cost_gt (s : ℕ) (hs : 0 < s) (r : ℝ)
    (hr : r < 3 * s / (s + 1 : ℝ)) :
    let E : QuasilinearEnvironment (Fin s ⊕ Bool) (fun _ ↦ Site) (Site × Site) :=
      QuasilinearEnvironment.ofPrivate fun _ t z ↦ -min (dist t z.1) (dist t z.2)
    ∃ (x : Fin s ⊕ Bool → Site) (y : Site × Site)
      (p : FinDist ((Fin s ⊕ Bool) × (Fin s ⊕ Bool))),
      let C := fun z ↦ -E.totalValue x z
      let W := ∑ ij : (Fin s ⊕ Bool) × (Fin s ⊕ Bool), dist (x ij.1) (x ij.2)
      0 < W ∧ (∀ i j, p.pmf (i, j) = dist (x i) (x j) / W) ∧
      0 < C y ∧ IsMinOn C Set.univ y ∧
      r * C y < p.expect (fun ij ↦ C (x ij.1, x ij.2)) := by
  obtain ⟨e, he, he', hgap⟩ := short_arc s r (Nat.cast_nonneg _) hr
  let a : Site := ↑(0 : ℝ)
  let b : Site := ↑e
  let c : Site := ↑(1 : ℝ)
  have hab : dist a b = e := by
    simpa only [sub_zero] using arc_dist 0 e he.le (by linarith)
  have hac : dist a c = 1 := by
    simpa only [sub_zero] using arc_dist 0 1 (by norm_num) (by norm_num)
  have hbc : dist b c = 1 - e := arc_dist e 1 (by linarith) (by linarith)
  -- The three unordered site pairs have total weights s * e, s and 1 - e.
  let x := reports s a b c
  let W := ∑ ij : (Fin s ⊕ Bool) × (Fin s ⊕ Bool), dist (x ij.1) (x ij.2)
  have hW : W = 2 * (s * e + s + (1 - e)) := by
    simpa only [hab, hac, hbc, mul_one] using
      weighted_pairs s a b c (fun _ _ ↦ 1) (fun _ _ ↦ rfl)
  have hWpos : 0 < W := by
    rw [hW]
    have : 0 < 1 - e := by linarith
    positivity
  let p : FinDist ((Fin s ⊕ Bool) × (Fin s ⊕ Bool)) :=
    ⟨fun ij ↦ dist (x ij.1) (x ij.2) / W, fun _ ↦ div_nonneg dist_nonneg hWpos.le,
      by rw [← Finset.sum_div]; exact div_self hWpos.ne'⟩
  -- Only the omitted site incurs travel. Omitting a affects all s agents there.
  have h₁ : e ≤ 1 - e := by linarith
  have h₂ : 0 ≤ 1 - e := he.le.trans h₁
  have h₃ : e ≤ 1 := by linarith
  have cab : cost s x (a, b) = 1 - e := by
    simp [x, cost_reports, dist_comm b a, dist_comm c a, dist_comm c b,
      hab, hac, hbc, he.le]
  have cac : cost s x (a, c) = e := by
    simp [x, cost_reports, dist_comm b a, dist_comm c a, hab, hac, hbc, min_eq_left h₁]
  have cbc : cost s x (b, c) = s * e := by
    simp [x, cost_reports, dist_comm c b, hab, hac, hbc, h₂, min_eq_left h₃]
  refine ⟨x, (a, c), p, hWpos, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · exact he.trans_eq cac.symm
  · intro y _
    change cost s x (a, c) ≤ cost s x y
    rw [cac]
    exact cost_lower s hs a b c e hab hac hbc he' y
  · change r * cost s x (a, c) < p.expect (fun ij ↦ cost s x (x ij.1, x ij.2))
    have hsum := weighted_pairs s a b c (fun u v ↦ cost s x (u, v)) (by
      intro u v
      simp only [x, cost_reports, min_comm])
    change (∑ ij : (Fin s ⊕ Bool) × (Fin s ⊕ Bool),
      dist (x ij.1) (x ij.2) * cost s x (x ij.1, x ij.2)) = _ at hsum
    simp only [FinDist.expect_eq_sum, p, FinDist.pmf, smul_eq_mul, div_mul_eq_mul_div]
    rw [← Finset.sum_div, hsum, cab, cac, cbc, hab, hac, hbc, lt_div_iff₀ hWpos, hW]
    linarith only [mul_lt_mul_of_pos_right hgap he]

end MathEconLib.Examples.Mechanism.GlobalPair
