/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Firm
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Production technologies and returns to scale

A technology packages a production set with a proof of any chosen restriction.
Standard predicates such as `Set.Nonempty`, `IsClosed`, `IsLowerSet` (free disposal),
and `Convex ℝ` combine with the restrictions below by conjunction.

Andreu Mas-Colell, Michael D. Whinston, and Jerry R. Green (1995),
*Microeconomic Theory*, Section 5.B, Proposition 5.B.1.
[Oxford University Press](https://global.oup.com/academic/product/microeconomic-theory-9780195073409).
-/

@[expose] public section

namespace MathEconLib.Production

/-- Production sets satisfying a chosen property. -/
abbrev Technology (E : Type*) (P : Set E → Prop) := {Y : Set E // P Y}

namespace Technology

variable {E : Type*}

/-- Retain the same feasible set under a weaker restriction. -/
def weaken {P Q : Set E → Prop} (T : Technology E P) (h : ∀ Y, P Y → Q Y) :
    Technology E Q := Subtype.map id h T

@[simp] theorem weaken_val {P Q : Set E → Prop} (T : Technology E P)
    (h : ∀ Y, P Y → Q Y) : (T.weaken h).val = T.val := rfl

@[simp] theorem weaken_id {P : Set E → Prop} (T : Technology E P) :
    T.weaken (fun _ h ↦ h) = T := rfl

@[simp] theorem weaken_comp {P Q R : Set E → Prop} (T : Technology E P)
    (h : ∀ Y, P Y → Q Y) (k : ∀ Y, Q Y → R Y) :
    (T.weaken h).weaken k = T.weaken (fun Y hY ↦ k Y (h Y hY)) := rfl

/-- Inaction is feasible. -/
def Inaction [Zero E] (Y : Set E) : Prop := 0 ∈ Y

/-- Only zero can be produced without any net inputs. -/
def NoFreeLunch [Zero E] [LE E] (Y : Set E) : Prop := ∀ ⦃y⦄, y ∈ Y → 0 ≤ y → y = 0

/-- A feasible activity and its reverse can both be feasible only at zero. -/
def Irreversible [Zero E] [Neg E] (Y : Set E) : Prop := ∀ ⦃y⦄, y ∈ Y → -y ∈ Y → y = 0

/-- Independent feasible production plans can be combined. -/
def Additive [Add E] (Y : Set E) : Prop := ∀ ⦃x y⦄, x ∈ Y → y ∈ Y → x + y ∈ Y

variable [AddCommGroup E] [Module ℝ E] {Y : Set E}

/-- Feasibility is preserved by scaling down, including to zero. -/
abbrev NonincreasingReturns (Y : Set E) : Prop := StarConvex ℝ 0 Y

/-- The economic scale-down condition is star convexity at zero. -/
theorem nonincreasingReturns_iff : NonincreasingReturns Y ↔
    ∀ ⦃y⦄, y ∈ Y → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 → t • y ∈ Y :=
  starConvex_zero_iff

/-- Feasibility is preserved by scaling up. -/
def NondecreasingReturns (Y : Set E) : Prop :=
  ∀ ⦃y⦄, y ∈ Y → ∀ ⦃t : ℝ⦄, 1 ≤ t → t • y ∈ Y

/-- Every nonnegative multiple of a feasible plan is feasible. -/
def ConstantReturns (Y : Set E) : Prop :=
  ∀ ⦃y⦄, y ∈ Y → ∀ ⦃t : ℝ⦄, 0 ≤ t → t • y ∈ Y

/-- Scaling any feasible plan to zero gives inaction. -/
theorem NonincreasingReturns.inaction (h : NonincreasingReturns Y) (hne : Y.Nonempty) :
    Inaction Y := by
  obtain ⟨y, hy⟩ := hne
  simpa [Inaction] using nonincreasingReturns_iff.mp h hy (le_refl (0 : ℝ)) zero_le_one

/-- A convex technology with inaction permits scaling down. -/
theorem nonincreasingReturns_of_convex_of_inaction (h : Convex ℝ Y) (hz : Inaction Y) :
    NonincreasingReturns Y :=
  nonincreasingReturns_iff.mpr fun _ hy _ h₀ h₁ ↦ h.smul_mem_of_zero_mem hz hy ⟨h₀, h₁⟩

/-- Scaling up and scaling down together characterize constant returns. -/
theorem constantReturns_iff :
    ConstantReturns Y ↔ NonincreasingReturns Y ∧ NondecreasingReturns Y := by
  constructor
  · intro h
    exact ⟨nonincreasingReturns_iff.mpr (fun _ hy _ h₀ _ ↦ h hy h₀),
      fun _ hy _ h₁ ↦ h hy (zero_le_one.trans h₁)⟩
  · rintro ⟨hd, hu⟩ y hy t ht
    exact (le_total t 1).elim (nonincreasingReturns_iff.mp hd hy ht) (fun h ↦ hu hy h)

omit [Module ℝ E] in
/-- Additive production allows any positive integer number of copies of a plan. -/
theorem Additive.succ_nsmul_mem (h : Additive Y) {y : E} (hy : y ∈ Y) (n : ℕ) :
    (n + 1) • y ∈ Y := by
  induction n with
  | zero => simpa using hy
  | succ n ih => simpa only [succ_nsmul] using h ih hy

/-- Replication followed by scaling down gives every nonnegative scale. -/
theorem constantReturns_of_additive_of_nonincreasingReturns
    (ha : Additive Y) (hd : NonincreasingReturns Y) : ConstantReturns Y := by
  intro y hy t ht
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have hp : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hs := ha.succ_nsmul_mem hy n
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hs
  have h := nonincreasingReturns_iff.mp hd hs (div_nonneg ht hp.le)
    ((div_le_one hp).2 (by push_cast; linarith))
  simpa only [smul_smul, div_mul_cancel₀ _ hp.ne'] using h

/-- MWG Proposition 5.B.1. Additivity and nonincreasing returns characterize
convex technologies with constant returns. -/
theorem additive_nonincreasingReturns_iff_convex_constantReturns :
    Additive Y ∧ NonincreasingReturns Y ↔ Convex ℝ Y ∧ ConstantReturns Y := by
  constructor
  · rintro ⟨ha, hd⟩
    have hc := constantReturns_of_additive_of_nonincreasingReturns ha hd
    exact ⟨fun _ hx _ hy _ _ hp hq _ ↦ ha (hc hx hp) (hc hy hq), hc⟩
  · rintro ⟨hv, hc⟩
    refine ⟨?_, (constantReturns_iff.mp hc).1⟩
    intro x y hx hy
    have hm := hv hx hy (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have hs := hc hm (t := 2) (by norm_num)
    simpa [smul_add, smul_smul] using hs

/-- With inaction and nondecreasing returns, every attained competitive profit is zero. -/
theorem attained_profit_eq_zero (hz : Inaction Y) (hu : NondecreasingReturns Y)
    {q : E →ₗ[ℝ] ℝ} {v : ℝ} (hv : Firm.AttainsProfit q Y v) : v = 0 := by
  obtain ⟨y, hy, he⟩ := (show ∃ y ∈ Firm.profitMaximizers q Y, q y = v from hv)
  have hlo := hv.le hz
  have hhi := hv.le (hu (Firm.mem_profitMaximizers_iff.mp hy).1 (t := 2) (by norm_num))
  rw [map_zero] at hlo
  rw [map_smul, smul_eq_mul, he] at hhi
  linarith

end Technology

end MathEconLib.Production
