/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.AdoptionBargaining
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supplier ownership with two sunk investments

A buyer and an AI supplier fund separate, additive adoption projects.
The buyer can salvage q of its project gain on disagreement, the supplier
can salvage 1-q of its own, and workers have no outside gain. All three
bargain after investment. Ownership changes salvage rights, not productivity.
A fixed transfer goes from buyer to supplier. The buyer pays governance costs.

Motivated by Grossman and Hart (1986), *The Costs and Benefits of Ownership*,
and Hart and Moore (1990), *Property Rights and the Nature of the Firm*.
The complementary salvage schedule and separable tasks are modeling choices.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SupplierOwnership

open SparseIndustry.Substitution.Adoption
open SparseIndustry.Substitution.Adoption.Bargaining

structure Project where
  a : ℝ
  B : ℝ
  c : ℝ
  k : ℝ
  ha : 0 < a
  hB : 0 < B
  hc : 0 ≤ c
  hk : 0 < k

variable (A D : Project) {q x y : ℝ}

def gross (q x y : ℝ) := (1 - q) * x + q * y

/-- All three gross receipts follow from one Nash product on the pooled
residual. Each investor also benefits from the other investor's effort. -/
theorem receipts_iff (hq : q ∈ Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (u v w : ℝ) :
    Nash (gross q x y) (u - q * x) (v - (1 - q) * y) w ↔
      u = share q * x + q * y / 3 ∧
      v = share (1 - q) * y + (1 - q) * x / 3 ∧ w = gross q x y / 3 := by
  have hn : 0 ≤ gross q x y :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) hx) (mul_nonneg hq.1 hy)
  rw [nash_iff hn]
  unfold share gross
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, h₃⟩

def invest (q : ℝ) := response A.a A.B A.c A.k q

def efficient := choice A.a A.B A.c A.k 0

def needed := floorShare A.a A.B A.c A.k

def buyer (q f p x y : ℝ) :=
  payoff A.a A.B A.c A.k q x + q * gain D.a D.B y / 3 - f - p

def supplier (q p x y : ℝ) :=
  payoff D.a D.B D.c D.k (1 - q) y + (1 - q) * gain A.a A.B x / 3 + p

/-- No profitable unilateral change in either nonnegative investment. -/
def Equilibrium (q f p x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧
    (∀ z, 0 ≤ z → buyer A D q f p z y ≤ buyer A D q f p x y) ∧
    (∀ z, 0 ≤ z → supplier A D q p x z ≤ supplier A D q p x y)

/-- The sale price p and fixed governance cost f do not affect marginal
incentives. Control rights affect both parties' efforts in opposite directions. -/
theorem equilibrium_iff (hq : q ∈ Set.Icc (0 : ℝ) 1) (f p : ℝ) :
    Equilibrium A D q f p x y ↔ x = invest A q ∧ y = invest D (1 - q) := by
  unfold Equilibrium invest buyer supplier
  rw [← response_iff A.hB A.hc A.hk hq.1,
    ← response_iff D.hB D.hc D.hk (sub_nonneg.mpr hq.2)]
  simp only [sub_le_sub_iff_right, add_le_add_iff_right]
  exact ⟨fun ⟨hx, hy, ha, hd⟩ ↦ ⟨⟨hx, ha⟩, hy, hd⟩,
    fun ⟨⟨hx, ha⟩, hy, hd⟩ ↦ ⟨hx, hy, ha, hd⟩⟩

/-- The full interval of control allocations implementing both efficient efforts. -/
theorem efficient_iff_rights (hq : q ∈ Set.Icc (0 : ℝ) 1) (f p : ℝ) :
    Equilibrium A D q f p (efficient A) (efficient D) ↔
      q ∈ Set.Icc (needed A) (1 - needed D) := by
  rw [equilibrium_iff A D hq]
  change efficient A = invest A q ∧ efficient D = invest D (1 - q) ↔
    needed A ≤ q ∧ q ≤ 1 - needed D
  have ha : invest A q = efficient A ↔ needed A ≤ q :=
    efficient_iff A.hB A.hk hq.1 hq.2
  have hd : invest D (1 - q) = efficient D ↔ needed D ≤ 1 - q :=
    efficient_iff D.hB D.hk (sub_nonneg.mpr hq.2) (sub_le_self _ hq.1)
  rw [eq_comm, ha, eq_comm (efficient D), hd]
  exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith

/-- Dividing control can remove both distortions exactly when the two
minimum claims on the right fit within one unit. -/
theorem implementable_iff (f p : ℝ) :
    (∃ q ∈ Set.Icc (0 : ℝ) 1, Equilibrium A D q f p (efficient A) (efficient D)) ↔
      needed A + needed D ≤ 1 := by
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨ha, hd⟩ := (efficient_iff_rights A D hq f p).mp he
    linarith
  · intro h
    have hq : needed A ∈ Set.Icc (0 : ℝ) 1 := (least_protection A.hB A.hk A.a A.c).1.1
    exact ⟨_, hq, (efficient_iff_rights A D hq f p).mpr ⟨le_rfl, by linarith⟩⟩

def value (x : ℝ) := gain A.a A.B x - spend A.c A.k x

/-- Lost operating savings net of avoided investment expense. -/
def loss (q : ℝ) := value A (efficient A) - value A (invest A q)

theorem loss_nonneg (hq : q ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ loss A q := by
  have hz : 0 ≤ invest A q := le_max_left _ _
  have h := ((optimal_iff (a := A.a) A.hB A.hc A.hk (le_refl 0)).mpr rfl).2 _ hz
  unfold loss value gain efficient
  unfold total at h
  linarith

theorem loss_zero_iff (hq : q ∈ Set.Icc (0 : ℝ) 1) : loss A q = 0 ↔ needed A ≤ q := by
  have he : invest A q = efficient A ↔ needed A ≤ q := efficient_iff A.hB A.hk hq.1 hq.2
  rw [← he]
  constructor
  · intro hz
    refine (optimal_iff A.hB A.hc A.hk (le_refl 0)).mp ⟨le_max_left _ _, fun y hy ↦ ?_⟩
    have h := ((optimal_iff (a := A.a) A.hB A.hc A.hk (le_refl 0)).mpr rfl).2 y hy
    unfold loss value gain efficient at hz
    unfold total at h ⊢
    linarith
  · intro h
    unfold loss
    rw [h, sub_self]

end MathEconLibExamples.SupplierOwnership
