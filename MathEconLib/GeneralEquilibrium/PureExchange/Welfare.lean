/-
Copyright (c) 2026 Sven Hardy Benson, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Yuanhongde Wang
-/
module

public import MathEconLib.GeneralEquilibrium.PureExchange.Basic
public import MathEconLib.Welfare.Pareto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

/-- Starting from individual demands, pooling incomes permits a weak gain for everyone
exactly at profiles of individual demands. Local nonsatiation is needed only at positive
incomes. Neither the original nor the proposed allocation needs to clear markets. -/
theorem forall_mem_demand_iff_pooled_budget_and_unanimousPreference
    (hp : Nonnegative p) (hx : ∀ i, x i ∈ demand (P i) (e i) p)
    (hP : ∀ i, 0 < dot p (e i) → IsLocallyNonsatiated (P i)) (y : I → Orthant L) :
    (∀ i, y i ∈ demand (P i) (e i) p) ↔
      (∑ i, dot p (y i).val) ≤ (∑ i, dot p (e i)) ∧
      (unanimousPreference (allocationPreferences P)).le x y := by
  constructor
  · intro hy
    exact ⟨Finset.sum_le_sum fun i _ => (hy i).1, fun i => (hy i).2 (hx i).1⟩
  rintro ⟨hpool, hweak⟩
  have hcost : ∀ i, dot p (e i) ≤ dot p (y i).val := by
    intro i
    by_contra! hslack
    have hpos : 0 < dot p (e i) :=
      lt_of_le_of_lt (dotProduct_nonneg_of_nonneg hp (y i).property) hslack
    have hopen : IsOpen {z : Orthant L | dot p z.val < dot p (e i)} :=
      isOpen_lt ((continuous_dot p).comp continuous_subtype_val) continuous_const
    obtain ⟨z, hz, hyz⟩ := hP i hpos (y i) _ hopen hslack
    change dot p z.val < dot p (e i) at hz
    exact hyz.2 ((P i).toPreference.le_trans ((hx i).2 hz.le) (hweak i))
  -- No household can spend less, so the pooled cap makes every budget bind.
  have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => hcost i)).mp
    (le_antisymm (Finset.sum_le_sum fun i _ => hcost i) hpool)
  intro i
  refine ⟨(heq i (Finset.mem_univ i)).ge, ?_⟩
  intro z hz
  exact (P i).toPreference.le_trans ((hx i).2 hz) (hweak i)

/-- Group `S` cannot achieve a Pareto improvement by dividing the equilibrium consumption
of a group `T` with no greater total income, even with free disposal. At equal incomes
this rules out envy between equally large groups. Only positive-income members of `S`
need locally nonsatiated preferences; the groups may overlap. -/
theorem IsWalrasianEquilibrium.not_paretoImprovement_of_group_redistribution
    (h : IsWalrasianEquilibrium e P p x) (S T : Finset I)
    (hP : ∀ i : S, 0 < dot p (e i) → IsLocallyNonsatiated (P i))
    (hincome : (∑ j : T, dot p (e j)) ≤ ∑ i : S, dot p (e i))
    {y : S → Orthant L} (hy : (∑ i : S, (y i).val) ≤ ∑ j : T, (x j).val) :
    ¬ ParetoImprovement (allocationPreferences fun i : S => P i) (fun i => x i) y := by
  have hpool : (∑ i : S, dot p (y i).val) ≤ ∑ i : S, dot p (e i) := by
    calc
      _ ≤ ∑ j : T, dot p (x j).val := by
        rw [← expenditure_sum, ← expenditure_sum]
        exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hy k) (h.price_nonneg k)
      _ ≤ ∑ j : T, dot p (e j) := Finset.sum_le_sum fun j _ => h.budget_feasible j
      _ ≤ _ := hincome
  rintro ⟨hweak, i, hstrict⟩
  have hx : ∀ j : S, x j ∈ demand (P j) (e j) p :=
    fun j => ⟨h.budget_feasible j, h.optimal j⟩
  have hd := (forall_mem_demand_iff_pooled_budget_and_unanimousPreference
    h.price_nonneg hx hP y).mpr ⟨hpool, hweak⟩
  exact hstrict.2 (h.optimal i (y i) (hd i).1)

section Linear

variable {u : Bundle L} {β : ℝ}

/-- The best utility per dollar bounds the value of every nonnegative bundle. -/
theorem linear_value_le_expenditure (hp : ∀ j, 0 < p j)
    (hβ : IsGreatest (Set.range fun j => u j / p j) β) (y : Orthant L) :
    dot u y.val ≤ β * dot p y.val := by
  unfold dot dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hp j)).mp (hβ.2 ⟨j, rfl⟩)) (y.property j)

/-- Spending the whole amount on one maximizing good attains the value bound,
including at zero income. -/
theorem exists_linear_bundle_of_income (hp : ∀ j, 0 < p j)
    (hβ : IsGreatest (Set.range fun j => u j / p j) β) {m : ℝ} (hm : 0 ≤ m) :
    ∃ y : Orthant L, dot p y.val = m ∧ dot u y.val = β * m := by
  obtain ⟨j, hj⟩ := hβ.1
  let y : Orthant L := ⟨fun k => if k = j then m / p j else 0, by
    intro k
    exact ite_nonneg (div_nonneg hm (hp j).le) le_rfl⟩
  have eval (a : Bundle L) : dot a y.val = a j * (m / p j) := by
    simp [dot, dotProduct, y, mul_ite]
  refine ⟨y, ?_, ?_⟩
  · rw [eval, mul_div_cancel₀ _ (hp j).ne']
  · rw [eval, ← hj]
    ring

/-- Every demanded bundle has value equal to income times the best utility per dollar. -/
theorem linear_value_of_mem_demand (hp : ∀ j, 0 < p j)
    (hβ : IsGreatest (Set.range fun j => u j / p j) β) (hpos : 0 < β)
    {a : Bundle L} {z : Orthant L}
    (hz : z ∈ demand (CompletePreference.ofUtility fun y => dot u y.val) a p) :
    dot u z.val = β * dot p a := by
  have hz' : dot p z.val ≤ dot p a := hz.1
  have hm := (dotProduct_nonneg_of_nonneg (fun j => (hp j).le) z.property).trans hz'
  obtain ⟨y, hy, hu⟩ := exists_linear_bundle_of_income hp hβ hm
  exact le_antisymm ((linear_value_le_expenditure hp hβ z).trans
    (mul_le_mul_of_nonneg_left hz' hpos.le)) (hu ▸ (show dot u y.val ≤ dot u z.val from
      hz.2 hy.le))

/-- Exact cost of simultaneous weak linear utility gains over individual demands.
This is a minimum over the expenditure menu, not a claim of physical market clearing. -/
theorem isLeast_pooled_expenditure (hp : ∀ j, 0 < p j)
    (u : I → Bundle L) {β Δ : I → ℝ}
    (hβ : ∀ i, IsGreatest (Set.range fun j => u i j / p j) (β i))
    (hpos : ∀ i, 0 < β i) (hΔ : ∀ i, 0 ≤ Δ i)
    (hx : ∀ i, x i ∈ demand (CompletePreference.ofUtility fun y => dot (u i) y.val) (e i) p) :
    IsLeast {c : ℝ | ∃ y : I → Orthant L,
        (∀ i, dot (u i) (x i).val + Δ i ≤ dot (u i) (y i).val) ∧
        ∑ i, dot p (y i).val = c}
      (∑ i, (dot p (e i) + Δ i / β i)) := by
  have val (i : I) := linear_value_of_mem_demand hp (hβ i) (hpos i) (hx i)
  constructor
  · have hm (i : I) : 0 ≤ dot p (e i) + Δ i / β i := by
      have hi : dot p (x i).val ≤ dot p (e i) := (hx i).1
      exact add_nonneg ((dotProduct_nonneg_of_nonneg (fun j => (hp j).le)
        (x i).property).trans hi) (div_nonneg (hΔ i) (hpos i).le)
    choose y hy hu using fun i => exists_linear_bundle_of_income hp (hβ i) (hm i)
    refine ⟨y, fun i => ?_, Finset.sum_congr rfl fun i _ => hy i⟩
    rw [val, hu, mul_add, mul_div_cancel₀ _ (hpos i).ne']
  · rintro _ ⟨y, hg, rfl⟩
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := (hg i).trans (linear_value_le_expenditure hp (hβ i) (y i))
    rw [val] at hi
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (hpos i)]
    linarith only [hi]

end Linear

end MathEconLib.GeneralEquilibrium.PureExchange
