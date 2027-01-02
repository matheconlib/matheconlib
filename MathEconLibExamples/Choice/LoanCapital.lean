/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.BudgetProject
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-!
# Financing indivisible projects at a borrowing spread

An alternative is a project portfolio. Value is surplus after principal, before financing.
The firm can borrow any nonnegative amount at a constant spread. Idle cash earns zero.
A negative initial balance represents a bill already due. A shadow price is a global
upper bound on incremental optimized surplus per unit of additional internal cash.

The characterization uses the comparison balance at which each alternative exactly
exhausts cash. It does not assume concavity or the existence of a supporting price.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.Choice.LoanCapital

open MathEconLib.Preferences MathEconLib.Choice

variable {A : Type*} (cost value : A → ℝ) (rate cash : ℝ)

/-- Smallest draw that covers the capital requirement. -/
def draw (a : A) := max 0 (cost a - cash)

/-- Surplus after financing the shortfall. -/
def net (a : A) := value a - rate * draw cost cash a

theorem draw_le_iff (a : A) (loan : ℝ) :
    draw cost cash a ≤ loan ↔ 0 ≤ loan ∧ cost a ≤ cash + loan := by
  rw [draw, max_le_iff]
  constructor <;> rintro ⟨h, k⟩ <;> exact ⟨h, by linarith⟩

/-- Optimizing the reduced payoff is equivalent to competing with every funded pair. -/
theorem optimal_iff (hr : 0 ≤ rate) (menu : Set A) (a : A) :
    a ∈ maximizers (Preference.ofUtility (net cost value rate cash)) menu ↔
      a ∈ menu ∧ ∀ x ∈ menu, ∀ loan : ℝ, 0 ≤ loan → cost x ≤ cash + loan →
        value x - rate * loan ≤ net cost value rate cash a := by
  rw [mem_maximizers_ofUtility]
  constructor
  · rintro ⟨ha, best⟩
    refine ⟨ha, fun x hx loan hl h => le_trans ?_ (best hx)⟩
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      ((draw_le_iff cost cash x loan).mpr ⟨hl, h⟩) hr) _
  · rintro ⟨ha, best⟩
    refine ⟨ha, fun x hx => ?_⟩
    obtain ⟨h, k⟩ := (draw_le_iff cost cash x _).mp le_rfl
    exact best x hx _ h k

/-- The reduced payoff attains its maximum on every nonempty finite menu. -/
theorem attained {menu : Finset A} (hm : menu.Nonempty) :
    (maximizers (Preference.ofUtility (net cost value rate cash)) (menu : Set A)).Nonempty := by
  obtain ⟨a, ha, best⟩ := menu.exists_max_image (net cost value rate cash) hm
  exact ⟨a, (mem_maximizers_ofUtility ..).mpr ⟨ha, fun x hx => best x hx⟩⟩

/-- A global support line to the optimized value, touching at the supplied portfolio. -/
def supports (menu : Set A) (a : A) (p : ℝ) : Prop :=
  a ∈ menu ∧ ∀ x ∈ menu, ∀ b : ℝ,
    net cost value rate b x ≤ net cost value rate cash a + p * (b - cash)

/-- The price cannot exceed the borrowing spread or fall below zero. -/
theorem price_bounds (hr : 0 ≤ rate) {menu : Set A} {a : A} {p : ℝ}
    (h : supports cost value rate cash menu a p) : 0 ≤ p ∧ p ≤ rate := by
  have up := h.2 a h.1 (cash + 1)
  have down := h.2 a h.1 (cash - 1)
  have hu : draw cost (cash + 1) a ≤ draw cost cash a :=
    max_le_max le_rfl (by linarith)
  have hd : draw cost (cash - 1) a ≤ draw cost cash a + 1 := by
    unfold draw
    have h₁ := le_max_left 0 (cost a - cash)
    have h₂ := le_max_right 0 (cost a - cash)
    exact max_le (by linarith) (by linarith)
  unfold net at up down
  constructor
  · linarith [mul_le_mul_of_nonneg_left hu hr]
  · linarith [mul_le_mul_of_nonneg_left hd hr]

/-- At an admissible price the priced shortfall never exceeds actual interest. -/
theorem charge_le {p : ℝ} (hp : 0 ≤ p) (pr : p ≤ rate) (x : A) :
    p * (cost x - cash) ≤ rate * draw cost cash x :=
  (mul_le_mul_of_nonneg_left (le_max_right _ _) hp).trans
    (mul_le_mul_of_nonneg_right pr (le_max_left _ _))

/-- Exact decentralization test. The incumbent maximizes surplus net of the capital
charge and its priced cash deficit equals its actual financing bill. -/
theorem supports_iff (hr : 0 ≤ rate) (menu : Set A) (a : A) (p : ℝ) :
    supports cost value rate cash menu a p ↔
      0 ≤ p ∧ p ≤ rate ∧
      a ∈ maximizers (Preference.ofUtility fun x => value x - p * cost x) menu ∧
      p * (cost a - cash) = rate * draw cost cash a := by
  rw [mem_maximizers_ofUtility]
  constructor
  · intro h
    obtain ⟨hp, pr⟩ := price_bounds cost value rate cash hr h
    have compare (x : A) (hx : x ∈ menu) :
        value x ≤ net cost value rate cash a + p * (cost x - cash) := by
      simpa [net, draw] using h.2 x hx (cost x)
    have eq := le_antisymm (charge_le cost rate cash hp pr a)
      (show rate * draw cost cash a ≤ p * (cost a - cash) by
        have := compare a h.1
        unfold net at this
        linarith)
    refine ⟨hp, pr, ⟨h.1, fun x hx => ?_⟩, eq⟩
    change value x - p * cost x ≤ value a - p * cost a
    have := compare x hx
    unfold net at this
    linarith
  · rintro ⟨hp, pr, ⟨ha, best⟩, eq⟩
    refine ⟨ha, fun x hx b => ?_⟩
    have h : value x - p * cost x ≤ value a - p * cost a := best hx
    unfold net
    linarith [charge_le cost rate b hp pr x]

/-- At positive debt the marginal price is forced to equal the borrowing spread. -/
theorem borrowing_price (hr : 0 ≤ rate) {menu : Set A} {a : A} {p : ℝ}
    (h : supports cost value rate cash menu a p) (shortfall : cash < cost a) : p = rate := by
  have eq := ((supports_iff cost value rate cash hr menu a p).mp h).2.2.2
  rw [draw, max_eq_right (sub_nonneg.mpr shortfall.le)] at eq
  exact mul_right_cancel₀ (sub_ne_zero.mpr shortfall.ne') eq
/-- With unspent cash the marginal price must vanish. -/
theorem slack_price (hr : 0 ≤ rate) {menu : Set A} {a : A} {p : ℝ}
    (h : supports cost value rate cash menu a p) (slack : cost a < cash) : p = 0 := by
  have eq := ((supports_iff cost value rate cash hr menu a p).mp h).2.2.2
  rw [draw, max_eq_left (sub_nonpos.mpr slack.le), mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr slack.ne)


/-- A competitive price check for a portfolio of independently selectable projects.
Each project is undertaken exactly when its charged surplus is positive, up to ties. -/
theorem portfolio {I : Type*} [Fintype I] (k v : I → ℝ) (p : ℝ)
    (x : I → Bool) (accept : ∀ i, x i = true → p * k i ≤ v i)
    (reject : ∀ i, x i = false → v i ≤ p * k i) :
    x ∈ maximizers (Preference.ofUtility fun y : I → Bool =>
      (∑ i, if y i then v i else 0) - p * ∑ i, if y i then k i else 0) Set.univ := by
  rw [mem_maximizers_ofUtility]
  refine ⟨Set.mem_univ _, fun y _ => ?_⟩
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  cases hx : x i <;> cases y i <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sub_self,
    sub_nonneg, sub_le_iff_le_add, zero_add, le_refl]
  · exact reject i hx
  · exact accept i hx

open BudgetProject in
/-- The library's small project remains optimal with a spread of three. No shadow
price supports it, since cancel and large impose incompatible price bounds. -/
theorem unsupported :
    let k := fun a => (BudgetProject.cost a : ℝ)
    let v := fun a => (BudgetProject.value a : ℝ)
    Project.small ∈ maximizers (Preference.ofUtility (net k v 3 1)) Set.univ ∧
      ¬ ∃ p, supports k v 3 1 Set.univ Project.small p := by
  intro k v
  constructor
  · rw [mem_maximizers_ofUtility]
    refine ⟨Set.mem_univ _, fun x _ => ?_⟩
    cases x <;> norm_num [net, draw, k, v, BudgetProject.cost, BudgetProject.value, max_def]
  · rintro ⟨p, h⟩
    have h₀ := h.2 Project.cancel (Set.mem_univ _) 0
    have h₂ := h.2 Project.large (Set.mem_univ _) 2
    norm_num [net, draw, k, v, BudgetProject.cost, BudgetProject.value, max_def] at h₀ h₂
    linarith

end MathEconLib.Examples.Choice.LoanCapital
