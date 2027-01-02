/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Process.RecoveryBellman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dispatch controls the next operating state

An activity can replenish inventory or restore a failed machine. Its
nonnegative flow coefficients give contributions to successor masses.
Normalization is required on feasible plans only. This includes a simplex
of dispatch shares and activities with no influence on the next state.

A constant shift of continuation values makes every adjusted activity
cost nonnegative. Thus the original recovery LP still attains the Bellman
optimum, even with signed continuation values and an unbounded feasible set.
-/

@[expose] public section

namespace MathEconLibExamples.Recovery

open MathEconLib.Probability MathEconLib.Optimization.FiniteLP NNReal

noncomputable section

variable {I S J R K U V X Y : Type*} [Fintype I] [Fintype S] [Fintype U] [Fintype V]
  [Fintype X] [Fintype Y]

/-- The same plant can operate under either signal. -/
def Plant.allows (E : Plant I S J R K U V) (p : S → FinDist Y) (x : Y → I → ℝ) : Prop :=
  Implementable E.G E.H E.d E.b E.shared p x

/-- Data for one operating state. Each feasible policy induces a unit
mass of successors. Costs and successor masses use the same prior. -/
structure Routing (I S J R K U V X : Type*) [Fintype I] [Fintype S] [Fintype U]
    [Fintype V] [Fintype X] where
  plant : Plant I S J R K U V
  flow : X → S → I → ℝ
  cost_nonneg : ∀ s i, 0 ≤ plant.cost s i
  flow_nonneg : ∀ j s i, 0 ≤ flow j s i
  mass : ∀ x, plant.allows plant.signal x →
    ∑ j, expectedBill plant.prior (flow j) plant.signal x = 1
  feasible : ∃ x, plant.allows (fun s ↦ FinDist.finMixture (plant.signal s) plant.channel) x

variable (D : Routing I S J R K U V X)

/-- The old observation law. -/
def Routing.coarse (s : S) := FinDist.finMixture (D.plant.signal s) D.plant.channel

/-- A feasible dispatch as a function of reports. -/
abbrev Routing.Plan (p : S → FinDist Y) := {x // D.plant.allows p x}

/-- Conditional averaging produces one implementable fine policy. -/
def Routing.simulate (x : D.Plan D.coarse) : D.Plan D.plant.signal :=
  ⟨fun u ↦ blend (D.plant.channel u) x.val,
    (implement_garbling D.plant.signal D.plant.channel x.property D.plant.prior D.plant.cost).1⟩

/-- Both operating costs and individual successor masses are preserved. -/
theorem Routing.simulate_total (x : D.Plan D.coarse) (c : S → I → ℝ) :
    expectedBill D.plant.prior c D.plant.signal (D.simulate x).val =
      expectedBill D.plant.prior c D.coarse x.val :=
  (implement_garbling D.plant.signal D.plant.channel x.property D.plant.prior c).2

/-- A normalized feasible set for any observation law. -/
structure Menu (I S J R K U V X Y : Type*) [Fintype I] [Fintype S] [Fintype U]
    [Fintype V] [Fintype X] [Fintype Y] where
  data : Routing I S J R K U V X
  signal : S → FinDist Y
  feasible : Nonempty (data.Plan signal)
  mass : ∀ x : data.Plan signal,
    ∑ j, expectedBill data.plant.prior (data.flow j) signal x.val = 1

/-- Normalization for the old report follows from the new one. -/
def Routing.before : Menu I S J R K U V X V where
  data := D
  signal := D.coarse
  feasible := by obtain ⟨x,hx⟩ := D.feasible; exact ⟨⟨x,hx⟩⟩
  mass x := by
    simp_rw [← D.simulate_total x]
    exact D.mass _ (D.simulate x).property

/-- Improved observation is feasible whenever the old report was feasible. -/
def Routing.after : Menu I S J R K U V X U where
  data := D
  signal := D.plant.signal
  feasible := D.before.feasible.map D.simulate
  mass x := D.mass x.val x.property

variable (L : Menu I S J R K U V X Y)

/-- Markov transition law chosen by dispatch. -/
def Menu.row (x : L.data.Plan L.signal) : FinDist X :=
  ⟨fun j ↦ expectedBill L.data.plant.prior (L.data.flow j) L.signal x.val,
    fun j ↦ Finset.sum_nonneg fun s _ ↦ mul_nonneg (L.data.plant.prior.nonneg s)
      (Finset.sum_nonneg fun y _ ↦ mul_nonneg ((L.signal s).nonneg y)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (L.data.flow_nonneg j s i)
          (x.property.1 y i))), L.mass x⟩

/-- Transfer preserves the entire next-state law, including states with
zero mass. It works for all continuation values simultaneously. -/
theorem Routing.simulate_row (x : D.Plan D.coarse) :
    D.after.row (D.simulate x) = D.before.row x := by
  apply Subtype.ext
  exact funext fun j ↦ D.simulate_total x (D.flow j)

variable (β : ℝ≥0)

/-- Return from one feasible plan, measured as negative cost plus salvage. -/
def Menu.returnOf (v : X → ℝ) (x : L.data.Plan L.signal) : ℝ :=
  -expectedBill L.data.plant.prior L.data.plant.cost L.signal x.val +
    (β : ℝ) * (L.row x).expect v

/-- The coarse action can be copied without losing any continuation value. -/
theorem Routing.simulate_return (v : X → ℝ) (x : D.Plan D.coarse) :
    D.after.returnOf β v (D.simulate x) = D.before.returnOf β v x := by
  unfold Menu.returnOf
  rw [D.simulate_row]
  exact congrArg (fun z ↦ -z + (β : ℝ) * (D.before.row x).expect v)
    (D.simulate_total x D.plant.cost)

private theorem expand (π : FinDist S) (p : S → FinDist Y) (x : Y → I → ℝ)
    (c : S → I → ℝ) (f : X → S → I → ℝ) (w : X → ℝ) :
    expectedBill π (fun s i ↦ c s i + ∑ j, w j * f j s i) p x =
      expectedBill π c p x + ∑ j, w j * expectedBill π (f j) p x := by
  simp only [expectedBill, total, dotProduct, add_mul, Finset.sum_mul, Finset.sum_add_distrib,
    mul_add, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset X))]
  apply Finset.sum_congr rfl
  intro s _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Shift continuation prices by a common upper bound. The resulting
constant is independent of the plan because successor mass is one. -/
theorem Menu.adjusted (v : X → ℝ) (B : ℝ) (x : L.data.Plan L.signal) :
    expectedBill L.data.plant.prior
      (fun s i ↦ L.data.plant.cost s i +
        ∑ j, ((β : ℝ) * (B - v j)) * L.data.flow j s i) L.signal x.val =
      (β : ℝ) * B - L.returnOf β v x := by
  rw [expand, Menu.returnOf, FinDist.expect_eq_sum]
  have h : ∑ j, (L.row x).pmf j = 1 := (L.row x).sum_one
  have sum : (∑ j, ((β : ℝ) * (B - v j)) * (L.row x).pmf j) =
      (β : ℝ) * B - (β : ℝ) * ∑ j, (L.row x).pmf j * v j := by
    conv_rhs => lhs; rw [← mul_one ((β : ℝ) * B), ← h]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [smul_eq_mul]
  change _ + (∑ j, ((β : ℝ) * (B - v j)) * (L.row x).pmf j) = _
  rw [sum]
  ring

/-- A continuous feasible menu attains the best dispatch at every value vector. -/
theorem Menu.attains [Finite J] [Finite R] [Finite K] (v : X → ℝ) :
    ∃ x, ∀ y, L.returnOf β v y ≤ L.returnOf β v x := by
  obtain ⟨z⟩ := L.feasible
  obtain ⟨j, _⟩ := (L.row z).exists_pmf_pos
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ v ⟨j, Finset.mem_univ j⟩
  let c := fun s i ↦ L.data.plant.cost s i +
    ∑ t, ((β : ℝ) * (v m - v t)) * L.data.flow t s i
  have hc (s i) : 0 ≤ c s i := add_nonneg (L.data.cost_nonneg s i)
    (Finset.sum_nonneg fun t _ ↦ mul_nonneg (mul_nonneg β.coe_nonneg
      (sub_nonneg.mpr (hm t (Finset.mem_univ t)))) (L.data.flow_nonneg t s i))
  obtain ⟨x, hx⟩ := optimal_exists z.property L.data.plant.prior hc
  refine ⟨⟨x, hx.1⟩, fun y ↦ ?_⟩
  have h := hx.2 y.val y.property
  have he := ((L.adjusted β v (v m) ⟨x, hx.1⟩).symm.trans_le h).trans_eq
    (L.adjusted β v (v m) y)
  linarith only [he]

end

end MathEconLibExamples.Recovery
