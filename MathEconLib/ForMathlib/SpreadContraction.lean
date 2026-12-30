/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import MathEconLib.ForMathlib.Spread
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Systems of equations that can be solved up to additive constants

A system has finitely many unknowns. Unknown `k` is a real-valued function with bounded range on its
own nonempty set `S k`, and an update `F` maps a guess for all unknowns to a new guess. Suppose that
the spread of the change in unknown `k` satisfies

`spread (F x k - F y k) ≤ ∑ l, B k l * spread (x l - y l)`

for a nonnegative matrix `B`, and that positive weights `w` and a number `θ < 1` satisfy
`∑ l, B k l * w l ≤ θ * w k` for every `k`. Then `F z k = z k + c k` has a solution `z` with
constants `c k`, and each `z k` is unique up to an additive constant. The iterates of `F` approach
the solution at the geometric rate `θ`, in the sense that the spread of the difference shrinks.

The spread ignores additive constants, so the estimate says nothing about the level of the iterates,
which can drift. Subtracting the value at an anchor `o k` in each block removes the level. The
anchored iterates converge at every point, also at the rate `θ`.

## Main definitions

* `MathEconLib.SpreadContraction.ShiftComplete`: A set of bounded functions that contains all shifts
  by a constant and all uniform limits. Existence takes place in such a set.

## Main statements

* `MathEconLib.SpreadContraction.existsUnique_eq_add_const_system`: Exactly one solution that is
  zero at the anchor of each block.
* `MathEconLib.SpreadContraction.spread_iterate_sub_le_system`: The geometric rate.
* `MathEconLib.SpreadContraction.spread_sub_le_residual_system`: The size of one update bounds the
  distance to a solution, which gives a stopping rule.
* `MathEconLib.SpreadContraction.iterate_anchored_eq_system`: Anchoring the iterates gives the same
  sequence as iterating the anchored map.
* `MathEconLib.SpreadContraction.abs_anchored_iterate_sub_le_system`: The geometric rate at every
  point.

The same names without `_system` cover one unknown.
`MathEconLib.SpreadContraction.existsUnique_eq_add_const_of_finite` is the case of one unknown on
finitely many points, where the estimate is the only assumption on `F`.

## Implementation notes

The theorems do not assume that `F` commutes with adding constants. The estimate already implies
that a constant added to one unknown changes every `F x k` only by a constant.

The spread of a function with unbounded range is zero by convention. The geometric rate holds
without boundedness, but the spread measures a distance, up to constants, only when the difference
has bounded range. The other theorems assume it, and a finite set `S k` guarantees it.

The assumption `θ < 1` cannot be weakened to `θ ≤ 1`. The identity satisfies the estimate with
`θ = 1`, and every function solves it. Adding a fixed nonconstant function also satisfies it, and
has no solution. Both are checked in `MathEconLibTest/ForMathlib/SpreadContraction.lean`.

Weights with `θ < 1` exist exactly when the spectral radius of `B` is below one. That link, which
belongs to Perov's fixed-point theorem, is not formalized here.

## References

* Garrett Birkhoff (1957), *Extensions of Jentzsch's Theorem*, *Transactions of the American
  Mathematical Society* **85**(1), 219–227, Section 4, Theorem 1.
  [DOI: 10.1090/S0002-9947-1957-0087058-6](https://doi.org/10.1090/S0002-9947-1957-0087058-6).
  The fixed-point argument in the projective metric.
* Antoine Gautier and Francesco Tudisco (2019), *The contractivity of cone-preserving multilinear
  mappings*, Theorem 4.4. [arXiv:1808.04180](https://arxiv.org/abs/1808.04180).
  The theorem for several unknowns in general cones, with a spectral radius in place of weights.

## Tags

fixed point, contraction, spread, span seminorm, Hilbert metric, Perov
-/

public section

open Filter MathEconLib.BirkhoffHopf Set Topology

namespace MathEconLib.SpreadContraction

/-! ## The domain -/

/-- A set of bounded functions that contains all shifts by a constant and all uniform limits. -/
structure ShiftComplete {S : Type*} (D : Set (S → ℝ)) : Prop where
  /-- Every member has bounded range. -/
  bounded : ∀ v ∈ D, Bornology.IsBounded (range v)
  /-- Subtracting a constant from a member gives a member. -/
  sub_const : ∀ v ∈ D, ∀ a : ℝ, (fun s ↦ v s - a) ∈ D
  /-- The uniform limit of a sequence of members is a member. -/
  uniform_limit : ∀ (u : ℕ → S → ℝ) (v : S → ℝ), (∀ n, u n ∈ D) →
    TendstoUniformly u v atTop → v ∈ D

/-- On finitely many points, the set of all functions qualifies. -/
theorem shiftComplete_univ {S : Type*} [Finite S] : ShiftComplete (univ : Set (S → ℝ)) :=
  ⟨fun v _ ↦ (Set.finite_range v).isBounded, fun _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-! ## Several unknowns -/

section System

variable {H : Type*} {S : H → Type*} {D : ∀ k, Set (S k → ℝ)}
  {F : (∀ k, S k → ℝ) → ∀ k, S k → ℝ} {B : H → H → ℝ} {w : H → ℝ} {θ : ℝ}

private theorem iterate_mem (hF : ∀ x, (∀ k, x k ∈ D k) → ∀ k, F x k ∈ D k)
    {v : ∀ k, S k → ℝ} (hv : ∀ k, v k ∈ D k) (n : ℕ) : ∀ k, F^[n] v k ∈ D k := by
  induction n with
  | zero => exact hv
  | succ n ih => rw [Function.iterate_succ_apply']; exact hF _ ih

/-- At a solution, the update can replace the solution inside a spread. -/
private theorem spread_sub_eq_of_eq_add_const {T : Type*} {y z z' : T → ℝ} {c : ℝ}
    (hc : ∀ s, z' s = z s + c) : spread (y - z') = spread (y - z) := by
  rw [← spread_add_const (y - z) (-c)]
  congr 1
  funext s
  simp only [Pi.sub_apply, hc]
  ring

variable [Fintype H]

/-- One update shrinks the largest gap, measured in units of the weights, by the factor `θ`. -/
private theorem spread_update_sub_le (hB : ∀ k l, 0 ≤ B k l)
    (hBw : ∀ k, ∑ l, B k l * w l ≤ θ * w k)
    (h : ∀ x y, (∀ k, x k ∈ D k) → (∀ k, y k ∈ D k) →
      ∀ k, spread (F x k - F y k) ≤ ∑ l, B k l * spread (x l - y l))
    {x y : ∀ k, S k → ℝ} (hx : ∀ k, x k ∈ D k) (hy : ∀ k, y k ∈ D k) {d : ℝ} (hd : 0 ≤ d)
    (hxy : ∀ k, spread (x k - y k) ≤ w k * d) (k : H) :
    spread (F x k - F y k) ≤ w k * (θ * d) :=
  calc _ ≤ ∑ l, B k l * spread (x l - y l) := h x y hx hy k
    _ ≤ ∑ l, B k l * (w l * d) :=
      Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hxy l) (hB k l)
    _ = (∑ l, B k l * w l) * d := by rw [Finset.sum_mul]; simp only [mul_assoc]
    _ ≤ θ * w k * d := mul_le_mul_of_nonneg_right (hBw k) hd
    _ = _ := by ring

/-- The geometric rate. If the initial gap to a solution is at most `w k * d` in every unknown, then
after `n` updates it is at most `θ ^ n * (w k * d)`. The gap is a spread, so this says nothing about
the level of the iterates. It measures a distance only when the differences have bounded range. -/
theorem spread_iterate_sub_le_system (hF : ∀ x, (∀ k, x k ∈ D k) → ∀ k, F x k ∈ D k)
    (hB : ∀ k l, 0 ≤ B k l) (hBw : ∀ k, ∑ l, B k l * w l ≤ θ * w k) (hθ : 0 ≤ θ)
    (h : ∀ x y, (∀ k, x k ∈ D k) → (∀ k, y k ∈ D k) →
      ∀ k, spread (F x k - F y k) ≤ ∑ l, B k l * spread (x l - y l))
    {z : ∀ k, S k → ℝ} (hz : ∀ k, z k ∈ D k) {c : H → ℝ} (hc : ∀ k s, F z k s = z k s + c k)
    {v : ∀ k, S k → ℝ} (hv : ∀ k, v k ∈ D k) {d : ℝ} (hd : 0 ≤ d)
    (hvz : ∀ k, spread (v k - z k) ≤ w k * d) (n : ℕ) (k : H) :
    spread (F^[n] v k - z k) ≤ θ ^ n * (w k * d) := by
  induction n generalizing k with
  | zero => simpa using hvz k
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← spread_sub_eq_of_eq_add_const (hc k)]
    exact (spread_update_sub_le hB hBw h (iterate_mem hF hv n) hz (mul_nonneg (pow_nonneg hθ n) hd)
      (fun l ↦ (ih l).trans (le_of_eq (by ring))) k).trans (le_of_eq (by ring))

/-- The stopping rule. If one update changes every unknown `k` by at most `w k * d`, then the guess
is within `w k * (d / (1 - θ))` of a solution. Both distances are spreads. -/
theorem spread_sub_le_residual_system (hD : ∀ k, ∀ v ∈ D k, Bornology.IsBounded (range v))
    (hF : ∀ x, (∀ k, x k ∈ D k) → ∀ k, F x k ∈ D k)
    (hB : ∀ k l, 0 ≤ B k l) (hw : ∀ k, 0 < w k) (hBw : ∀ k, ∑ l, B k l * w l ≤ θ * w k)
    (hθ1 : θ < 1)
    (h : ∀ x y, (∀ k, x k ∈ D k) → (∀ k, y k ∈ D k) →
      ∀ k, spread (F x k - F y k) ≤ ∑ l, B k l * spread (x l - y l))
    {z : ∀ k, S k → ℝ} (hz : ∀ k, z k ∈ D k) {c : H → ℝ} (hc : ∀ k s, F z k s = z k s + c k)
    {v : ∀ k, S k → ℝ} (hv : ∀ k, v k ∈ D k) {d : ℝ}
    (hvd : ∀ k, spread (F v k - v k) ≤ w k * d) (k : H) :
    spread (v k - z k) ≤ w k * (d / (1 - θ)) := by
  have : Nonempty H := ⟨k⟩
  -- the unknown with the largest gap, in units of its weight
  obtain ⟨m, hm⟩ := Finite.exists_max fun l ↦ spread (v l - z l) / w l
  set M := spread (v m - z m) / w m with hM
  have hM0 : 0 ≤ M := div_nonneg (spread_nonneg _) (hw m).le
  have all (l : H) : spread (v l - z l) ≤ w l * M := by
    rw [mul_comm, ← div_le_iff₀ (hw l)]; exact hm l
  have e := spread_update_sub_le hB hBw h hv hz hM0 all m
  rw [spread_sub_eq_of_eq_add_const (hc m)] at e
  have hle : M ≤ d / (1 - θ) := by
    rw [le_div_iff₀ (sub_pos.mpr hθ1)]
    have t := spread_sub_le_add (isBounded_range_sub (hD m _ (hv m)) (hD m _ (hF _ hv m)))
      (isBounded_range_sub (hD m _ (hF _ hv m)) (hD m _ (hz m)))
    rw [spread_sub_comm (v m) (F v m)] at t
    have : w m * M ≤ w m * (d + θ * M) := by
      rw [hM, mul_div_cancel₀ _ (hw m).ne', ← hM]
      linarith [hvd m]
    linarith [le_of_mul_le_mul_left this (hw m)]
  exact (all k).trans (mul_le_mul_of_nonneg_left hle (hw k).le)

/-- **Exactly one solution for several unknowns.** Unknown `k` lives on its own set `S k` and is
normalized to zero at its own anchor `o k`. The constant of unknown `k` is `F z k (o k)`.

Existence uses that every domain `D k` is nonempty, that `F` maps the domains into themselves, and
that each domain contains shifts and uniform limits. -/
theorem existsUnique_eq_add_const_system (hD : ∀ k, ShiftComplete (D k))
    (hne : ∀ k, (D k).Nonempty) (o : ∀ k, S k) (hF : ∀ x, (∀ k, x k ∈ D k) → ∀ k, F x k ∈ D k)
    (hB : ∀ k l, 0 ≤ B k l) (hw : ∀ k, 0 < w k) (hBw : ∀ k, ∑ l, B k l * w l ≤ θ * w k)
    (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (h : ∀ x y, (∀ k, x k ∈ D k) → (∀ k, y k ∈ D k) →
      ∀ k, spread (F x k - F y k) ≤ ∑ l, B k l * spread (x l - y l)) :
    ∃! z : ∀ k, S k → ℝ, (∀ k, z k ∈ D k) ∧
      ∀ k, z k (o k) = 0 ∧ ∀ s, F z k s = z k s + F z k (o k) := by
  have : ∀ k, Nonempty (S k) := fun k ↦ ⟨o k⟩
  have bdd {k : H} {x y : S k → ℝ} (hx : x ∈ D k) (hy : y ∈ D k) :
      Bornology.IsBounded (range (x - y)) :=
    isBounded_range_sub ((hD k).bounded _ hx) ((hD k).bounded _ hy)
  choose v hv using hne
  have hm := iterate_mem hF hv
  let u (n : ℕ) (k : H) (s : S k) : ℝ := F^[n] v k s - F^[n] v k (o k)
  -- a common bound on the first step
  obtain ⟨d, hd, hd'⟩ : ∃ d, 0 ≤ d ∧ ∀ k, spread (F v k - v k) ≤ w k * d := by
    have pos (l : H) : 0 ≤ spread (F v l - v l) / w l := div_nonneg (spread_nonneg _) (hw l).le
    refine ⟨∑ l, spread (F v l - v l) / w l, Finset.sum_nonneg fun l _ ↦ pos l, fun k ↦ ?_⟩
    rw [mul_comm, ← div_le_iff₀ (hw k)]
    exact Finset.single_le_sum (f := fun l ↦ spread (F v l - v l) / w l) (fun l _ ↦ pos l)
      (Finset.mem_univ k)
  have step (n : ℕ) (k : H) : spread (F^[n + 1] v k - F^[n] v k) ≤ w k * (θ ^ n * d) := by
    induction n generalizing k with
    | zero => simpa using hd' k
    | succ n ih =>
      have := spread_update_sub_le hB hBw h (hm (n + 1)) (hm n) (mul_nonneg (pow_nonneg hθ n) hd)
        ih k
      rw [← Function.iterate_succ_apply' F, ← Function.iterate_succ_apply' F] at this
      exact this.trans (le_of_eq (by ring))
  -- the anchored iterates form a Cauchy sequence at every point
  have hdist (k : H) (s : S k) (n : ℕ) : dist (u n k s) (u (n + 1) k s) ≤ w k * d * θ ^ n := by
    have := abs_sub_le_spread (bdd (hm (n + 1) k) (hm n k)) s (o k)
    rw [dist_comm, Real.dist_eq]
    refine le_trans (le_of_eq ?_) ((this.trans (step n k)).trans (le_of_eq (by ring)))
    simp only [u, Pi.sub_apply]
    congr 1
    ring
  choose z hz using fun (k : H) (s : S k) ↦ cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric θ (w k * d) hθ1 (hdist k s))
  have err (n : ℕ) (k : H) (s : S k) : dist (u n k s) (z k s) ≤ w k * d * θ ^ n / (1 - θ) :=
    dist_le_of_le_geometric_of_tendsto θ (w k * d) hθ1 (hdist k s) (hz k s) n
  have hpow : Tendsto (fun n : ℕ ↦ θ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ1
  have hzD (k : H) : z k ∈ D k := by
    have lim : Tendsto (fun n : ℕ ↦ w k * d * θ ^ n / (1 - θ)) atTop (𝓝 0) := by
      simpa using (hpow.const_mul (w k * d)).div_const (1 - θ)
    refine (hD k).uniform_limit (fun n ↦ u n k) (z k) (fun n ↦ (hD k).sub_const _ (hm n k) _)
      (Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_)
    filter_upwards [lim.eventually (gt_mem_nhds hε)] with n hn s
    rw [dist_comm]
    exact (err n k s).trans_lt hn
  have hzo (k : H) : z k (o k) = 0 := tendsto_nhds_unique (hz k (o k)) (by simp [u])
  -- the spread of the error of the iterates vanishes
  let e (n : ℕ) : ℝ := 2 * (d * θ ^ n / (1 - θ))
  have he (n : ℕ) : 0 ≤ e n :=
    mul_nonneg zero_le_two (div_nonneg (mul_nonneg hd (pow_nonneg hθ n)) (sub_nonneg.mpr hθ1.le))
  have close (n : ℕ) (k : H) : spread (F^[n] v k - z k) ≤ w k * e n := by
    refine le_trans (b := 2 * (w k * d * θ ^ n / (1 - θ))) ?_ (le_of_eq (by simp only [e]; ring))
    apply spread_le
    intro s t
    have a := (abs_le.mp ((Real.dist_eq _ _).symm.le.trans (err n k s))).2
    have b := (abs_le.mp ((Real.dist_eq _ _).symm.le.trans (err n k t))).1
    simp only [u, Pi.sub_apply] at a b ⊢
    linarith
  have elim : Tendsto e atTop (𝓝 0) := by
    simpa [e] using ((hpow.const_mul d).div_const (1 - θ)).const_mul 2
  -- so the update moves the limit only by a constant
  have sol (k : H) (s : S k) : F z k s = z k s + F z k (o k) := by
    have hzero : spread (F z k - z k) = 0 := by
      have lim : Tendsto (fun n : ℕ ↦ w k * (θ * e n) + w k * e (n + 1)) atTop (𝓝 0) := by
        simpa using ((elim.const_mul θ).const_mul (w k)).add
          (((tendsto_add_atTop_iff_nat 1).mpr elim).const_mul (w k))
      refine le_antisymm (ge_of_tendsto lim (Eventually.of_forall fun n ↦ ?_)) (spread_nonneg _)
      refine (spread_sub_le_add (v := F^[n + 1] v k) (bdd (hF _ hzD k) (hm _ k))
        (bdd (hm _ k) (hzD k))).trans (add_le_add ?_ (close (n + 1) k))
      rw [Function.iterate_succ_apply', spread_sub_comm]
      exact spread_update_sub_le hB hBw h (hm n) hzD (he n) (close n) k
    have := (spread_eq_zero_iff (bdd (hF _ hzD k) (hzD k))).mp hzero s (o k)
    simp only [Pi.sub_apply, hzo] at this
    linarith
  refine ⟨z, ⟨hzD, fun k ↦ ⟨hzo k, sol k⟩⟩, ?_⟩
  -- another solution has residual zero, so the stopping rule puts it at distance zero
  rintro y ⟨hyD, hy⟩
  funext k s
  have hres (l : H) : spread (F y l - y l) ≤ w l * 0 := by
    rw [mul_zero]
    exact spread_le fun s t ↦ by
      simp only [Pi.sub_apply, (hy l).2 s, (hy l).2 t]; linarith
  have h0 := spread_sub_le_residual_system (fun k ↦ (hD k).bounded) hF hB hw hBw hθ1 h hzD sol hyD
    hres k
  rw [zero_div, mul_zero] at h0
  have := (spread_eq_zero_iff (bdd (hyD k) (hzD k))).mp (le_antisymm h0 (spread_nonneg _)) s (o k)
  simp only [Pi.sub_apply, (hy k).1, hzo] at this
  linarith

/-- Anchoring the iterates gives the same sequence as iterating the anchored map, which subtracts
from every `F x k` its value at the anchor `o k`. -/
theorem iterate_anchored_eq_system (hD : ∀ k, ShiftComplete (D k)) (o : ∀ k, S k)
    (hF : ∀ x, (∀ k, x k ∈ D k) → ∀ k, F x k ∈ D k)
    (h : ∀ x y, (∀ k, x k ∈ D k) → (∀ k, y k ∈ D k) →
      ∀ k, spread (F x k - F y k) ≤ ∑ l, B k l * spread (x l - y l))
    {v : ∀ k, S k → ℝ} (hv : ∀ k, v k ∈ D k) (n : ℕ) :
    (fun x k s ↦ F x k s - F x k (o k))^[n] (fun k s ↦ v k s - v k (o k)) =
      fun k s ↦ F^[n] v k s - F^[n] v k (o k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hx := iterate_mem hF hv n
    generalize F^[n] v = x at hx
    have hx' : ∀ k, (fun s ↦ x k s - x k (o k)) ∈ D k := fun k ↦ (hD k).sub_const _ (hx k) _
    funext k s
    have zero (l : H) : spread ((fun s ↦ x l s - x l (o l)) - x l) = 0 := by
      refine (spread_eq_zero_iff (isBounded_range_sub ((hD l).bounded _ (hx' l))
        ((hD l).bounded _ (hx l)))).mpr fun s t ↦ ?_
      simp
    have e := h (fun k s ↦ x k s - x k (o k)) x hx' hx k
    simp only [zero, mul_zero, Finset.sum_const_zero] at e
    have := (spread_eq_zero_iff (isBounded_range_sub ((hD k).bounded _ (hF _ hx' k))
      ((hD k).bounded _ (hF _ hx k)))).mp (le_antisymm e (spread_nonneg _)) s (o k)
    simp only [Pi.sub_apply] at this
    linarith

/-- The geometric rate at every point, for the solution that is zero at every anchor. -/
theorem abs_anchored_iterate_sub_le_system (hD : ∀ k, ∀ v ∈ D k, Bornology.IsBounded (range v))
    (o : ∀ k, S k) (hF : ∀ x, (∀ k, x k ∈ D k) → ∀ k, F x k ∈ D k)
    (hB : ∀ k l, 0 ≤ B k l) (hBw : ∀ k, ∑ l, B k l * w l ≤ θ * w k) (hθ : 0 ≤ θ)
    (h : ∀ x y, (∀ k, x k ∈ D k) → (∀ k, y k ∈ D k) →
      ∀ k, spread (F x k - F y k) ≤ ∑ l, B k l * spread (x l - y l))
    {z : ∀ k, S k → ℝ} (hz : ∀ k, z k ∈ D k) (hzo : ∀ k, z k (o k) = 0)
    {c : H → ℝ} (hc : ∀ k s, F z k s = z k s + c k)
    {v : ∀ k, S k → ℝ} (hv : ∀ k, v k ∈ D k) {d : ℝ} (hd : 0 ≤ d)
    (hvz : ∀ k, spread (v k - z k) ≤ w k * d) (n : ℕ) (k : H) (s : S k) :
    |F^[n] v k s - F^[n] v k (o k) - z k s| ≤ θ ^ n * (w k * d) := by
  refine le_trans ?_ (spread_iterate_sub_le_system hF hB hBw hθ h hz hc hv hd hvz n k)
  have := abs_sub_le_spread (isBounded_range_sub (hD k _ (iterate_mem hF hv n k)) (hD k _ (hz k)))
    s (o k)
  simp only [Pi.sub_apply, hzo, sub_zero] at this
  rwa [show F^[n] v k s - F^[n] v k (o k) - z k s = F^[n] v k s - z k s - F^[n] v k (o k) by ring]

end System

/-! ## One unknown -/

section OneUnknown

variable {S : Type*} {D : Set (S → ℝ)} {F : (S → ℝ) → S → ℝ} {k : ℝ}

private theorem iterate_unit (G : (S → ℝ) → S → ℝ) (v : S → ℝ) (n : ℕ) :
    (fun (x : Unit → S → ℝ) _ ↦ G (x ()))^[n] (fun _ ↦ v) = fun _ ↦ G^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']

/-- Exactly one solution of `F z = z + c` that is zero at the anchor `o`. The constant `c` is
`F z o`. -/
theorem existsUnique_eq_add_const (hD : ShiftComplete D) (hne : D.Nonempty) (o : S)
    (hF : MapsTo F D D) (hk : 0 ≤ k) (hk1 : k < 1)
    (h : ∀ v ∈ D, ∀ w ∈ D, spread (F v - F w) ≤ k * spread (v - w)) :
    ∃! z : S → ℝ, z ∈ D ∧ z o = 0 ∧ ∀ s, F z s = z s + F z o := by
  obtain ⟨z, hz, hu⟩ := existsUnique_eq_add_const_system (H := Unit) (S := fun _ ↦ S)
    (D := fun _ ↦ D) (F := fun x _ ↦ F (x ())) (B := fun _ _ ↦ k) (w := fun _ ↦ 1) (θ := k)
    (fun _ ↦ hD) (fun _ ↦ hne) (fun _ ↦ o) (fun x hx _ ↦ hF (hx ())) (fun _ _ ↦ hk)
    (fun _ ↦ one_pos) (by simp) hk hk1 (fun x y hx hy _ ↦ by simpa using h _ (hx ()) _ (hy ()))
  exact ⟨z (), ⟨hz.1 (), hz.2 ()⟩, fun y hy ↦
    congrFun (hu (fun _ ↦ y) ⟨fun _ ↦ hy.1, fun _ ↦ hy.2⟩) ()⟩

/-- With one unknown on finitely many points, the estimate is the only assumption on `F`. -/
theorem existsUnique_eq_add_const_of_finite [Finite S] (o : S) (hk : 0 ≤ k) (hk1 : k < 1)
    (h : ∀ v w, spread (F v - F w) ≤ k * spread (v - w)) :
    ∃! z : S → ℝ, z o = 0 ∧ ∀ s, F z s = z s + F z o := by
  simpa using existsUnique_eq_add_const shiftComplete_univ univ_nonempty o (mapsTo_univ F univ) hk
    hk1 (fun v _ w _ ↦ h v w)

/-- The geometric rate for one unknown. -/
theorem spread_iterate_sub_le (hF : MapsTo F D D) (hk : 0 ≤ k)
    (h : ∀ v ∈ D, ∀ w ∈ D, spread (F v - F w) ≤ k * spread (v - w))
    {z : S → ℝ} (hz : z ∈ D) {c : ℝ} (hc : ∀ s, F z s = z s + c) {v : S → ℝ} (hv : v ∈ D) (n : ℕ) :
    spread (F^[n] v - z) ≤ k ^ n * spread (v - z) := by
  have := spread_iterate_sub_le_system (H := Unit) (S := fun _ ↦ S) (D := fun _ ↦ D)
    (F := fun x _ ↦ F (x ())) (B := fun _ _ ↦ k) (w := fun _ ↦ 1) (θ := k)
    (fun x hx _ ↦ hF (hx ())) (fun _ _ ↦ hk) (by simp) hk
    (fun x y hx hy _ ↦ by simpa using h _ (hx ()) _ (hy ())) (z := fun _ ↦ z) (fun _ ↦ hz)
    (c := fun _ ↦ c) (fun _ ↦ hc) (v := fun _ ↦ v) (fun _ ↦ hv) (spread_nonneg (v - z))
    (by simp) n ()
  simpa [iterate_unit] using this

/-- The stopping rule for one unknown. -/
theorem spread_sub_le_residual (hD : ∀ v ∈ D, Bornology.IsBounded (range v))
    (hF : MapsTo F D D) (hk : 0 ≤ k) (hk1 : k < 1)
    (h : ∀ v ∈ D, ∀ w ∈ D, spread (F v - F w) ≤ k * spread (v - w))
    {z : S → ℝ} (hz : z ∈ D) {c : ℝ} (hc : ∀ s, F z s = z s + c) {v : S → ℝ} (hv : v ∈ D) :
    spread (v - z) ≤ spread (F v - v) / (1 - k) := by
  have := spread_sub_le_residual_system (H := Unit) (S := fun _ ↦ S) (D := fun _ ↦ D)
    (F := fun x _ ↦ F (x ())) (B := fun _ _ ↦ k) (w := fun _ ↦ 1) (θ := k) (fun _ ↦ hD)
    (fun x hx _ ↦ hF (hx ())) (fun _ _ ↦ hk) (fun _ ↦ one_pos) (by simp) hk1
    (fun x y hx hy _ ↦ by simpa using h _ (hx ()) _ (hy ())) (z := fun _ ↦ z) (fun _ ↦ hz)
    (c := fun _ ↦ c) (fun _ ↦ hc) (v := fun _ ↦ v) (fun _ ↦ hv) (d := spread (F v - v))
    (by simp) ()
  simpa using this

/-- For one unknown, anchoring the iterates gives the same sequence as iterating the anchored
map. -/
theorem iterate_anchored_eq (hD : ShiftComplete D) (o : S) (hF : MapsTo F D D)
    (h : ∀ v ∈ D, ∀ w ∈ D, spread (F v - F w) ≤ k * spread (v - w))
    {v : S → ℝ} (hv : v ∈ D) (n : ℕ) :
    (fun x s ↦ F x s - F x o)^[n] (fun s ↦ v s - v o) = fun s ↦ F^[n] v s - F^[n] v o := by
  have := congrFun (iterate_anchored_eq_system (H := Unit) (S := fun _ ↦ S) (D := fun _ ↦ D)
    (F := fun x _ ↦ F (x ())) (B := fun _ _ ↦ k) (fun _ ↦ hD) (fun _ ↦ o)
    (fun x hx _ ↦ hF (hx ())) (fun x y hx hy _ ↦ by simpa using h _ (hx ()) _ (hy ()))
    (v := fun _ ↦ v) (fun _ ↦ hv) n) ()
  rw [iterate_unit F] at this
  rw [← this]
  exact (congrFun (iterate_unit (fun x s ↦ F x s - F x o) (fun s ↦ v s - v o) n) ()).symm

/-- The geometric rate at every point for one unknown, for the solution that is zero at the
anchor. -/
theorem abs_anchored_iterate_sub_le (hD : ∀ v ∈ D, Bornology.IsBounded (range v)) (o : S)
    (hF : MapsTo F D D) (hk : 0 ≤ k)
    (h : ∀ v ∈ D, ∀ w ∈ D, spread (F v - F w) ≤ k * spread (v - w))
    {z : S → ℝ} (hz : z ∈ D) (hzo : z o = 0) {c : ℝ} (hc : ∀ s, F z s = z s + c)
    {v : S → ℝ} (hv : v ∈ D) (n : ℕ) (s : S) :
    |F^[n] v s - F^[n] v o - z s| ≤ k ^ n * spread (v - z) := by
  have := abs_anchored_iterate_sub_le_system (H := Unit) (S := fun _ ↦ S) (D := fun _ ↦ D)
    (F := fun x _ ↦ F (x ())) (B := fun _ _ ↦ k) (w := fun _ ↦ 1) (θ := k) (fun _ ↦ hD)
    (fun _ ↦ o) (fun x hx _ ↦ hF (hx ())) (fun _ _ ↦ hk) (by simp) hk
    (fun x y hx hy _ ↦ by simpa using h _ (hx ()) _ (hy ())) (z := fun _ ↦ z) (fun _ ↦ hz)
    (fun _ ↦ hzo) (c := fun _ ↦ c) (fun _ ↦ hc) (v := fun _ ↦ v) (fun _ ↦ hv)
    (spread_nonneg (v - z)) (by simp) n () s
  simpa [iterate_unit] using this

end OneUnknown

end MathEconLib.SpreadContraction
