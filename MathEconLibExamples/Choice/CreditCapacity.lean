/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.CreditClearing
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Welfare and lending capacity

Interest paid to lenders is a transfer. Welfare counts borrower project returns net of
the funding benchmark. The clearing spread prices a change in aggregate lending capacity.
We compare arbitrary equilibria, allowing multiple clearing spreads at a given capacity.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.Choice.CreditCapacity

open MathEconLib.Preferences MathEconLib.Choice CreditClearing

variable {I : Type*} [Fintype I] (limit value : I → ℝ)

/-- Physical feasibility independently of any rate. -/
def feasible (B : ℝ) (x : I → ℝ) :=
  (∀ i, x i ∈ Set.Icc 0 (limit i)) ∧ ∑ i, x i ≤ B

/-- Aggregate surplus, including the lenders' interest receipts. -/
def welfare (x : I → ℝ) := ∑ i, value i * x i

/-- Borrower surplus forgone relative to the allocation x at spread p. -/
def loss (p : ℝ) (x y : I → ℝ) (i : I) :=
  (value i - p) * x i - (value i - p) * y i

variable {B D p q : ℝ} {x y : I → ℝ}

theorem physical (h : equilibrium limit value B p x) : feasible limit B x :=
  ⟨fun i => (h.2.1 i).1, h.2.2.1⟩

theorem loss_nonneg (h : equilibrium limit value B p x) (f : feasible limit D y) (i : I) :
    0 ≤ loss value p x y i := by
  apply sub_nonneg.mpr
  exact ((mem_maximizers_ofUtility ..).mp (h.2.1 i)).2 (f.1 i)

/-- Exact gap in the linear welfare bound. The only losses are priced idle capacity
and the sum of individual departures from optimal demand at the original rate. -/
theorem gap (h : equilibrium limit value B p x) (D : ℝ) (y : I → ℝ) :
    welfare value x + p * (D - B) - welfare value y =
      p * (D - ∑ i, y i) + ∑ i, loss value p x y i := by
  have clear : p * (∑ i, x i) = p * B := by
    rcases h.2.2.2 with rfl | eq <;> simp [*]
  have expand (z : I → ℝ) :
      ∑ i, (value i - p) * z i = welfare value z - p * ∑ i, z i := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, welfare]
  unfold loss
  rw [Finset.sum_sub_distrib, expand, expand, clear]
  ring

theorem upper (h : equilibrium limit value B p x) (f : feasible limit D y) :
    welfare value y ≤ welfare value x + p * (D - B) := by
  apply sub_nonneg.mp
  rw [gap limit value h]
  exact add_nonneg (mul_nonneg h.1 (sub_nonneg.mpr f.2))
    (Finset.sum_nonneg fun i _ => loss_nonneg limit value h f i)

/-- The upper bound is attained precisely by allocations clearing at the old spread. -/
theorem tight_iff (h : equilibrium limit value B p x) (f : feasible limit D y) :
    welfare value y = welfare value x + p * (D - B) ↔ equilibrium limit value D p y := by
  constructor
  · intro eq
    have z := gap limit value h D y
    have nonneg := loss_nonneg limit value h f
    have h₁ := mul_nonneg h.1 (sub_nonneg.mpr f.2)
    have h₂ := Finset.sum_nonneg (s := Finset.univ) fun i _ => nonneg i
    have idle : p * (D - ∑ i, y i) = 0 := by linarith
    have zero : ∑ i, loss value p x y i = 0 := by linarith
    refine ⟨h.1, fun i => ?_, f.2, ?_⟩
    · have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp zero i
        (Finset.mem_univ i)
      rw [demand, mem_maximizers_ofUtility]
      refine ⟨f.1 i, fun a ha => ?_⟩
      exact le_trans (((mem_maximizers_ofUtility ..).mp (h.2.1 i)).2 ha)
        (sub_eq_zero.mp hi).le
    · exact (mul_eq_zero.mp idle).imp_right fun e => (sub_eq_zero.mp e).symm
  · intro k
    have rev := upper limit value k (physical limit value h)
    have fw := upper limit value h f
    linarith

/-- At unchanged capacity every efficient allocation clears at every equilibrium spread. -/
theorem efficient_iff (h : equilibrium limit value B p x) :
    y ∈ maximizers (Preference.ofUtility (welfare value)) {z | feasible limit B z} ↔
      equilibrium limit value B p y := by
  rw [mem_maximizers_ofUtility]
  constructor
  · rintro ⟨f, best⟩
    apply (tight_iff limit value h f).mp
    have le : welfare value x ≤ welfare value y := best (physical limit value h)
    simpa using le_antisymm (upper limit value h f) (by simpa using le)
  · intro k
    exact ⟨physical limit value k, fun a ha => by
      simpa using upper limit value k (y := a) (D := B) ha⟩

/-- New and old clearing rates bound the gain for the full finite expansion. -/
theorem gain (h : equilibrium limit value B p x) (k : equilibrium limit value D q y) :
    q * (D - B) ≤ welfare value y - welfare value x ∧
      welfare value y - welfare value x ≤ p * (D - B) := by
  have h₁ := upper limit value h (physical limit value k)
  have h₂ := upper limit value k (physical limit value h)
  constructor <;> linarith

/-- Any strict increase in supply weakly lowers the clearing spread, even at ties. -/
theorem rate_falls (h : equilibrium limit value B p x) (k : equilibrium limit value D q y)
    (inc : B < D) : q ≤ p :=
  (mul_le_mul_iff_left₀ (sub_pos.mpr inc)).mp
    ((gain limit value h k).1.trans (gain limit value h k).2)

/-- A strict expansion raises welfare iff the original capacity could not fund
all strictly positive-return requests. This includes expansions ending at zero spread. -/
theorem strict_gain_iff (hl : ∀ i, 0 ≤ limit i) (h : equilibrium limit value B p x)
    (k : equilibrium limit value D q y) (inc : B < D) :
    welfare value x < welfare value y ↔ B < ∑ i, low limit value 0 i := by
  constructor
  · intro better
    by_contra! enough
    obtain ⟨z, hz⟩ := (rate_iff limit value hl B 0).mpr ⟨le_rfl, enough, Or.inl rfl⟩
    have hy := upper limit value hz (physical limit value k)
    have hx := upper limit value h (physical limit value hz)
    linarith
  · intro scarce
    by_contra! weak
    have fx := physical limit value h
    have f : feasible limit D x := ⟨fx.1, fx.2.trans inc.le⟩
    have eq : welfare value x = welfare value y + q * (D - D) := by
      exact le_antisymm (upper limit value k f) (by simpa using weak)
    have ex := (tight_iff limit value k f).mp eq
    have z : q = 0 := ex.2.2.2.resolve_right (fx.2.trans_lt inc).ne
    subst q
    have lowB : (∑ i, low limit value 0 i) ≤ B :=
      (Finset.sum_le_sum fun i _ =>
        ((demand_iff limit value (hl i) 0 _).mp (ex.2.1 i)).1).trans fx.2
    exact scarce.not_ge lowB

/-- A binding ceiling forces denied volume but need not reduce total surplus.
A lender who can prioritize by returns can implement the efficient allocation.
This is a rationed outcome at c, with no assertion of market clearing at c. -/
theorem efficient_ration (hl : ∀ i, 0 ≤ limit i) (h : equilibrium limit value B p x)
    {c : ℝ} (hc : 0 ≤ c) (scarce : B < ∑ i, low limit value c i) :
    ration limit value B c x ∧ (∑ i, x i) = B ∧
      ∀ z, ration limit value B c z → welfare value z ≤ welfare value x := by
  have lt : c < p := by
    by_contra! le
    exact scarce.not_ge ((ceiling_iff limit value hl B c hc).mp ⟨p, le, x, h⟩)
  have fx := physical limit value h
  refine ⟨⟨fun i => ⟨(fx.1 i).1, ?_⟩, fx.2⟩,
    h.2.2.2.resolve_left (hc.trans_lt lt).ne', ?_⟩
  · have hi := ((demand_iff limit value (hl i) p _).mp (h.2.1 i)).2
    by_cases hv : c < value i
    · rw [low, ite_eq_left hv]
      exact (fx.1 i).2
    · rw [low, ite_eq_right hv]
      rw [high, ite_eq_right (not_le.mpr ((not_lt.mp hv).trans_lt lt))] at hi
      exact hi
  · intro z hz
    have f : feasible limit B z := by
      refine ⟨fun i => ⟨(hz.1 i).1, (hz.1 i).2.trans ?_⟩, hz.2⟩
      unfold low
      split
      · exact le_rfl
      · exact hl i
    simpa using upper limit value h f

/-- Two unit lines earn five and two. A ceiling of one forces one unit of denial.
Reversing priority costs three. Adding one unit of capacity raises efficient welfare
by two even though the new spread can be zero. -/
theorem two_firms :
    let k := fun _ : Bool => (1 : ℝ)
    let v := fun i : Bool => if i then (5 : ℝ) else 2
    let x := fun i : Bool => if i then (1 : ℝ) else 0
    let z := fun i : Bool => if i then (0 : ℝ) else 1
    equilibrium k v 1 2 x ∧ equilibrium k v 2 0 k ∧
      (∑ i, low k v 1 i) - 1 = 1 ∧ ration k v 1 1 z ∧
      welfare v x - welfare v z = 3 ∧ welfare v k - welfare v x = 2 := by
  intro k v x z
  have h (i : Bool) : 0 ≤ k i := by norm_num [k]
  refine ⟨⟨by norm_num, fun i => ?_, ?_, Or.inr ?_⟩, ⟨le_rfl, fun i => ?_, ?_, Or.inl rfl⟩,
    ?_, ⟨fun i => ?_, ?_⟩, ?_, ?_⟩
  · rw [demand_iff k v (h i)]
    cases i <;> norm_num [low, high, k, v, x]
  · norm_num [Fintype.sum_bool, x]
  · norm_num [Fintype.sum_bool, x]
  · rw [demand_iff k v (h i)]
    cases i <;> norm_num [low, high, k, v]
  · norm_num [Fintype.sum_bool, k]
  · rw [Fintype.sum_bool]
    norm_num [low, k, v]
  · cases i <;> norm_num [low, k, v, z]
  · norm_num [Fintype.sum_bool, z]
  · norm_num [welfare, Fintype.sum_bool, v, x, z]
  · norm_num [welfare, Fintype.sum_bool, k, v, x]

end MathEconLib.Examples.Choice.CreditCapacity
