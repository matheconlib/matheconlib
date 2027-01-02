/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.GeneralEquilibrium.PureExchange.Basic
public import MathEconLib.Welfare.Pareto

/-!
# First welfare theorem for finite pure exchange

Free disposal is permitted in the welfare comparison; the incumbent allocation clears
exactly. Nonnegative prices suffice. Weak efficiency needs a nonempty household type.
Full efficiency instead needs local nonsatiation in the relative topology of the orthant.

The proof uses expenditure inequalities and the shared ordinal Pareto API.
Daniel Lyng's `Econlib.Equilibrium.Welfare` (see the source reference in #441)
formalizes the same classical argument for regular economies. This independent
proof states local nonsatiation directly on the consumption set.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Topology
open MathEconLib.Preferences MathEconLib.RevealedPreference MathEconLib.Welfare

namespace MathEconLib.GeneralEquilibrium.PureExchange

variable {L : ℕ} {I : Type*} [Fintype I]

/-- Resource feasibility allowing free disposal. -/
def feasibleAllocations (e : I → Bundle L) : Set (I → Orthant L) :=
  {x | (∑ i, (x i).val) ≤ ∑ i, e i}

/-- The preference of each household on an allocation depends on its own bundle. -/
def allocationPreferences (P : I → CompletePreference (Orthant L)) :
    I → Preference (I → Orthant L) :=
  fun i => (P i).toPreference.comap (fun x => x i)

/-- Every relatively open neighborhood contains a strictly preferred bundle. -/
def IsLocallyNonsatiated (P : CompletePreference (Orthant L)) : Prop :=
  ∀ x (U : Set (Orthant L)), IsOpen U → x ∈ U →
    ∃ y ∈ U, P.toPreference.lt x y

/-- A strictly beneficial uniform positive increment gives local nonsatiation.
The continuous perturbation remains inside the orthant even at its boundary. -/
theorem isLocallyNonsatiated_of_uniformIncrease
    (P : CompletePreference (Orthant L))
    (h : ∀ (x y : Orthant L) (δ : ℝ), 0 < δ →
      (∀ k, y.val k = x.val k + δ) → P.toPreference.lt x y) :
    IsLocallyNonsatiated P := by
  intro x U hU hx
  let g (t : ℝ) : Orthant L :=
    ⟨fun k => x.val k + max t 0, fun k => add_nonneg (x.property k) (le_max_right _ _)⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    exact continuous_pi fun _ => continuous_const.add (continuous_id.max continuous_const)
  have hg0 : g 0 = x := by
    apply Subtype.ext
    funext k
    simp [g]
  have hpre : IsOpen (g ⁻¹' U) := hU.preimage hg
  have hzero : (0 : ℝ) ∈ g ⁻¹' U := by
    change g 0 ∈ U
    rw [hg0]
    exact hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre 0 hzero
  have ht : 0 < ε / 2 := by positivity
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    linarith
  refine ⟨g (ε / 2), hball hmem, h x (g (ε / 2)) (ε / 2) ht ?_⟩
  intro k
  change x.val k + max (ε / 2) 0 = x.val k + ε / 2
  rw [max_eq_left ht.le]

/-- Strong monotonicity implies relative local nonsatiation when a good exists. -/
theorem isLocallyNonsatiated_of_strongMono (hL : 0 < L)
    (P : CompletePreference (Orthant L))
    (h : ∀ {x y : Orthant L}, x.val < y.val → P.toPreference.lt x y) :
    IsLocallyNonsatiated P := by
  apply isLocallyNonsatiated_of_uniformIncrease P
  intro x y δ hδ heq
  apply h
  apply lt_iff_le_and_ne.mpr
  refine ⟨fun k => by rw [heq k]; linarith, ?_⟩
  intro he
  have hk := congrFun he ⟨0, hL⟩
  rw [heq] at hk
  linarith

private theorem expenditure_sum (p : Bundle L) (z : I → Bundle L) :
    dot p (∑ i, z i) = ∑ i, dot p (z i) := by
  simp only [dot, dotProduct, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem sum_expenditure_le {e : I → Bundle L} {p : Bundle L}
    (hp : Nonnegative p) {y : I → Orthant L} (hy : y ∈ feasibleAllocations e) :
    (∑ i, dot p (y i).val) ≤ ∑ i, dot p (e i) := by
  rw [← expenditure_sum, ← expenditure_sum]
  change (∑ i, (y i).val) ≤ ∑ i, e i at hy
  unfold dot dotProduct
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hy k) (hp k)

variable {e : I → Bundle L} {P : I → CompletePreference (Orthant L)}
  {p : Bundle L} {x : I → Orthant L}

private theorem strict_expenditure (h : IsWalrasianEquilibrium e P p x)
    (i : I) (y : Orthant L) (hy : (P i).toPreference.lt (x i) y) :
    dot p (e i) < dot p y.val := by
  apply lt_of_not_ge
  intro hcost
  exact hy.2 (h.optimal i y hcost)

private theorem weak_expenditure (h : IsWalrasianEquilibrium e P p x)
    (hP : ∀ i, IsLocallyNonsatiated (P i)) (i : I) (y : Orthant L)
    (hy : (P i).le (x i) y) :
    dot p (e i) ≤ dot p y.val := by
  by_contra! hcost
  let U : Set (Orthant L) := {z | dot p z.val < dot p (e i)}
  have hopen : IsOpen U :=
    isOpen_lt ((continuous_dot p).comp continuous_subtype_val) continuous_const
  obtain ⟨z, hz, hyz⟩ := hP i y U hopen hcost
  have hxz := (P i).toPreference.lt_of_le_of_lt hy hyz
  exact (not_lt_of_ge (le_of_lt hz)) (strict_expenditure h i z hxz)

/-- Full-budget optimality and clearing imply weak efficiency for nonempty households. -/
theorem IsWalrasianEquilibrium.isWeaklyParetoEfficient [Nonempty I]
    (h : IsWalrasianEquilibrium e P p x) :
    IsWeaklyParetoEfficient (allocationPreferences P) (feasibleAllocations e) x := by
  classical
  apply (isWeaklyParetoEfficient_iff _ _ _).mpr
  refine ⟨le_of_eq h.clearing, ?_⟩
  intro y hy himprove
  have hstrict : ∀ i, dot p (e i) < dot p (y i).val :=
    fun i => strict_expenditure h i (y i) (himprove i)
  obtain ⟨i⟩ := ‹Nonempty I›
  have hsum : (∑ j, dot p (e j)) < ∑ j, dot p (y j).val := by
    apply Finset.sum_lt_sum
    · exact fun j _ => (hstrict j).le
    · exact ⟨i, Finset.mem_univ i, hstrict i⟩
  exact (not_lt_of_ge (sum_expenditure_le h.price_nonneg hy)) hsum

/-- The first welfare theorem with relative local nonsatiation, including zero prices
and empty household types. -/
theorem IsWalrasianEquilibrium.isParetoEfficient
    (h : IsWalrasianEquilibrium e P p x)
    (hP : ∀ i, IsLocallyNonsatiated (P i)) :
    IsParetoEfficient (allocationPreferences P) (feasibleAllocations e) x := by
  classical
  apply (isParetoEfficient_iff _ _ _).mpr
  refine ⟨le_of_eq h.clearing, ?_⟩
  intro y hy himprove
  obtain ⟨hweak, i, hstrict⟩ := himprove
  have hsum : (∑ j, dot p (e j)) < ∑ j, dot p (y j).val := by
    apply Finset.sum_lt_sum
    · intro j _
      exact weak_expenditure h hP j (y j) (hweak j)
    · exact ⟨i, Finset.mem_univ i, strict_expenditure h i (y i) hstrict⟩
  exact (not_lt_of_ge (sum_expenditure_le h.price_nonneg hy)) hsum

end MathEconLib.GeneralEquilibrium.PureExchange
