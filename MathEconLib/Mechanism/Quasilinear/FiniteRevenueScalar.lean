/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism.Quasilinear.FiniteRevenue
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Discrete adjacent-flow virtual surplus

For finite ordered scalar types, flow travels from each type to its immediate predecessor,
with the strict upper-tail mass on that edge. Total mass exits at the lowest type. The resulting
virtual coefficient includes the gap to the next type and retains zero-mass reports.

The revenue formula keeps downward-adjacent IC slacks and lowest-type utility. It is a finite
atomic identity, not a specialization of the absolutely-continuous integral payment identity.
The supplied values are ordered when interpreting the coefficients as discrete virtual values;
the conservation and algebraic identities do not require an ordering assumption on those values.
-/

@[expose] public section

open scoped BigOperators
open MathEconLib.Probability

namespace MathEconLib.Mechanism.Quasilinear.FiniteRevenue

variable {n : ℕ}

/-- Strict upper-tail probability on the supplied finite report grid. -/
def strictTail (d : FinDist (Fin (n + 1))) (t : Fin (n + 1)) : ℝ :=
  ∑ k, if t < k then d.pmf k else 0

/-- Flow moves only one grid step downward, carrying all mass strictly above its target. -/
def adjacentFlow (d : FinDist (Fin (n + 1))) (s t : Fin (n + 1)) : ℝ :=
  if s.val = t.val + 1 then strictTail d t else 0

/-- The lowest type sends total probability mass to the outside option. -/
def adjacentExitFlow (t : Fin (n + 1)) : ℝ := if t = 0 then 1 else 0

theorem strictTail_nonneg (d : FinDist (Fin (n + 1))) (t : Fin (n + 1)) :
    0 ≤ strictTail d t :=
  Finset.sum_nonneg fun k _ ↦ ite_nonneg (d.nonneg k) le_rfl

/-- Only the immediate successor can send flow into a type below the top. -/
theorem sum_adjacentFlow_castSucc_mul (d : FinDist (Fin (n + 1))) (i : Fin n)
    (f : Fin (n + 1) → ℝ) :
    (∑ s, adjacentFlow d s i.castSucc * f s) = strictTail d i.castSucc * f i.succ := by
  have hs (s : Fin (n + 1)) : s.val = i.val + 1 ↔ s = i.succ :=
    ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
  simp [adjacentFlow, hs, ite_mul]

/-- No report can send adjacent flow above the top type. -/
theorem sum_adjacentFlow_last_mul (d : FinDist (Fin (n + 1)))
    (f : Fin (n + 1) → ℝ) : (∑ s, adjacentFlow d s (Fin.last n) * f s) = 0 := by
  have hs (s : Fin (n + 1)) : s.val ≠ (Fin.last n).val + 1 := Nat.ne_of_lt s.isLt
  simp only [adjacentFlow, hs, ite_false, zero_mul, Finset.sum_const_zero]

theorem strictTail_last (d : FinDist (Fin (n + 1))) : strictTail d (Fin.last n) = 0 :=
  Finset.sum_eq_zero fun k _ ↦ ite_eq_right (not_lt_of_ge (Fin.le_last k))

theorem zero_mass_add_strictTail (d : FinDist (Fin (n + 1))) :
    d.pmf 0 + strictTail d 0 = 1 := by
  simpa [strictTail, Fin.sum_univ_succ] using
    (Fin.sum_univ_succ d.pmf).symm.trans d.sum_one

theorem sum_adjacentFlow_zero (d : FinDist (Fin (n + 1))) :
    (∑ t, adjacentFlow d 0 t) = 0 := by
  simp [adjacentFlow]

/-- Every nonlowest report sends its lower-target tail to its immediate predecessor. -/
theorem sum_adjacentFlow_succ (d : FinDist (Fin (n + 1))) (i : Fin n) :
    (∑ t, adjacentFlow d i.succ t) = strictTail d i.castSucc := by
  have hs (t : Fin (n + 1)) : i.succ.val = t.val + 1 ↔ t = i.castSucc :=
    ⟨fun h ↦ Fin.ext (Nat.add_right_cancel h).symm,
      fun h ↦ (congrArg (fun t : Fin (n + 1) ↦ t.val + 1) h).symm⟩
  simp only [adjacentFlow, hs, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem tail_step_term (d : FinDist (Fin (n + 1))) (i : Fin n)
    (k : Fin (n + 1)) :
    (if i.castSucc < k then d.pmf k else 0) =
      (if k = i.succ then d.pmf k else 0) + (if i.succ < k then d.pmf k else 0) := by
  by_cases hk : k = i.succ
  · simp [hk, Fin.lt_def]
  · have hkval : k.val ≠ i.val + 1 := fun h ↦ hk (Fin.ext h)
    have hl : i.castSucc < k ↔ i.succ < k := by
      change i.val < k.val ↔ i.val + 1 < k.val
      omega
    simp only [hk, ite_false, zero_add, hl]

theorem strictTail_castSucc (d : FinDist (Fin (n + 1))) (i : Fin n) :
    strictTail d i.castSucc = d.pmf i.succ + strictTail d i.succ :=
  calc
    strictTail d i.castSucc = ∑ k,
        ((if k = i.succ then d.pmf k else 0) + (if i.succ < k then d.pmf k else 0)) :=
      Finset.sum_congr rfl fun k _ ↦ tail_step_term d i k
    _ = d.pmf i.succ + strictTail d i.succ := by
      simp [Finset.sum_add_distrib, strictTail]

theorem sum_adjacentFlow_in (d : FinDist (Fin (n + 1))) (t : Fin (n + 1)) :
    (∑ s, adjacentFlow d s t) = strictTail d t :=
  Fin.lastCases
    (by simpa only [mul_one, strictTail_last] using sum_adjacentFlow_last_mul d (fun _ ↦ 1))
    (fun i ↦ by simpa only [mul_one] using sum_adjacentFlow_castSucc_mul d i (fun _ ↦ 1)) t

/-- The adjacent-tail flow conserves the supplied masses, including zero masses and a one-type
grid. There is no division by a mass in the construction. -/
theorem adjacentFlow_isRevenueFlow (d : FinDist (Fin (n + 1))) :
    IsRevenueFlow d (adjacentFlow d) adjacentExitFlow where
  nonneg s t := ite_nonneg (strictTail_nonneg d t) le_rfl
  exit_nonneg t := ite_nonneg zero_le_one le_rfl
  balance t := Fin.cases
    (by simpa [sum_adjacentFlow_zero, sum_adjacentFlow_in, adjacentExitFlow] using
      (zero_mass_add_strictTail d).symm)
    (fun i ↦ by simpa [sum_adjacentFlow_succ, sum_adjacentFlow_in, adjacentExitFlow] using
      strictTail_castSucc d i) t

/-- The unnormalized scalar coefficient. Its formula remains meaningful at a zero-mass report. -/
def adjacentVirtualWeight (d : FinDist (Fin (n + 1))) (value : Fin (n + 1) → ℝ)
    (t : Fin (n + 1)) : ℝ :=
  d.pmf t * value t + ∑ s, adjacentFlow d s t * (value t - value s)

/-- Below the top type, the scalar coefficient subtracts the gap times the strict tail. -/
theorem adjacentVirtualWeight_castSucc (d : FinDist (Fin (n + 1)))
    (value : Fin (n + 1) → ℝ) (i : Fin n) :
    adjacentVirtualWeight d value i.castSucc = d.pmf i.castSucc * value i.castSucc -
      (value i.succ - value i.castSucc) * strictTail d i.castSucc := by
  rw [adjacentVirtualWeight, sum_adjacentFlow_castSucc_mul]
  ring

theorem adjacentVirtualWeight_last (d : FinDist (Fin (n + 1)))
    (value : Fin (n + 1) → ℝ) :
    adjacentVirtualWeight d value (Fin.last n) = d.pmf (Fin.last n) * value (Fin.last n) := by
  simp only [adjacentVirtualWeight, sum_adjacentFlow_last_mul, add_zero]

private theorem scalar_weight_at_report (d : FinDist (Fin (n + 1)))
    (value quantity : Fin (n + 1) → ℝ) (t : Fin (n + 1)) :
    weightedVirtualValue d (adjacentFlow d) (fun s o ↦ value s * quantity o) t t =
      adjacentVirtualWeight d value t * quantity t := by
  simp only [weightedVirtualValue, adjacentVirtualWeight, add_mul, Finset.sum_mul, sub_mul,
    mul_assoc]

/-- Summing weighted constraints keeps exactly the downward-adjacent constraints. -/
theorem sum_adjacentFlow_mul (d : FinDist (Fin (n + 1)))
    (f : Fin (n + 1) → Fin (n + 1) → ℝ) :
    (∑ t, ∑ s, adjacentFlow d t s * f t s) =
      ∑ i : Fin n, strictTail d i.castSucc * f i.succ i.castSucc := by
  rw [Finset.sum_comm, Fin.sum_univ_castSucc]
  simp only [sum_adjacentFlow_castSucc_mul, sum_adjacentFlow_last_mul, add_zero]

/-- The participation part of this flow keeps lowest-type utility, with coefficient one. -/
theorem sum_adjacentExitFlow_mul (f : Fin (n + 1) → ℝ) :
    (∑ t, adjacentExitFlow t * f t) = f 0 := by
  simp [adjacentExitFlow, ite_mul]

/-- Discrete one-good recovery on an explicitly increasing scalar grid. The algebra retains
downward-adjacent IC slacks and lowest-type utility. It does not impose or prove payment uniqueness.
For a single unit, apply this with quantities in `[0, 1]`; that bound is not needed for the
identity. -/
theorem revenue_eq_adjacentVirtualSurplus_sub_slacks (d : FinDist (Fin (n + 1)))
    (value : Fin (n + 1) ↪o ℝ) (quantity payment : Fin (n + 1) → ℝ) :
    d.expect payment = (∑ t, adjacentVirtualWeight d value t * quantity t) -
      (∑ i : Fin n, strictTail d i.castSucc *
        (value i.succ * quantity i.succ - payment i.succ -
          (value i.succ * quantity i.castSucc - payment i.castSucc))) -
      (value 0 * quantity 0 - payment 0) := by
  simpa only [weightedVirtualSurplus, icSlack, truthfulUtility, FinDist.expect_pure,
    scalar_weight_at_report, sum_adjacentFlow_mul, sum_adjacentExitFlow_mul] using
    revenue_eq_weightedVirtualSurplus_sub_slacks d (adjacentFlow d) adjacentExitFlow
      (adjacentFlow_isRevenueFlow d).balance (fun t o ↦ value t * quantity o)
      (fun t ↦ FinDist.pure t) payment

end MathEconLib.Mechanism.Quasilinear.FiniteRevenue
