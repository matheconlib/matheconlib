/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Energy.GridCuts
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Regional resilience over consecutive outage hours

Expand each region into a grid bus (false) and a battery (true) at every hour.
Transmission stays within an hour. Only inventory can move forward one hour,
at the same battery. Opening energy enters once. Charging and discharge have
separate power limits. All quantities refer to one-hour steps, with lossless
transfers, free curtailment and no terminal reserve requirement.

A scenario is a complete path of net loads and available capacities. Investment
precedes the path. Dispatch is path-specific with full foresight. This is a
planning benchmark, with no nonanticipativity claim across paths.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.GridCuts.TimeGrid

open MathEconLib.Examples.AidEntry

/-- The last coordinate distinguishes the bus from its storage device. -/
abbrev Node (n : ℕ) (I : Type*) := Fin n × I × Bool

/-- A capacity profile, either existing or per unit of one divisible project.
Energy is in MWh, hourly power and line ratings in MW. -/
structure Profile (n : ℕ) (I : Type*) where
  line : Fin n → I → I → ℝ
  charge : Fin n → I → ℝ
  discharge : Fin n → I → ℝ
  energy : I → ℝ
  initial : I → ℝ
  line_nonneg : ∀ t i j, 0 ≤ line t i j
  charge_nonneg : ∀ t i, 0 ≤ charge t i
  discharge_nonneg : ∀ t i, 0 ≤ discharge t i
  initial_mem : ∀ i, initial i ∈ Set.Icc 0 (energy i)

variable {n : ℕ} {I W J : Type*} [DecidableEq I]

namespace Profile

variable (P : Profile n I)

/-- Only the first storage layer has exogenous inventory. -/
def opening (v : Node n I) : ℝ :=
  if v.2.2 = true ∧ v.1.val = 0 then P.initial v.2.1 else 0

/-- Directed transfer capacities in the expanded graph. -/
def arc (u v : Node n I) : ℝ :=
  match u.2.2, v.2.2 with
  | false, false => if u.1 = v.1 then P.line v.1 u.2.1 v.2.1 else 0
  | false, true => if u.1 = v.1 ∧ u.2.1 = v.2.1 then P.charge v.1 v.2.1 else 0
  | true, false => if u.1 = v.1 ∧ u.2.1 = v.2.1 then P.discharge v.1 v.2.1 else 0
  | true, true => if u.1.val + 1 = v.1.val ∧ u.2.1 = v.2.1 then P.energy v.2.1 else 0

omit [DecidableEq I] in
theorem opening_nonneg (v : Node n I) : 0 ≤ P.opening v := by
  unfold opening
  split
  · exact (P.initial_mem _).1
  · exact le_rfl

theorem arc_nonneg (u v : Node n I) : 0 ≤ P.arc u v := by
  unfold arc
  split <;> split <;> first
    | exact le_rfl
    | exact P.line_nonneg _ _ _
    | exact P.charge_nonneg _ _
    | exact P.discharge_nonneg _ _
    | exact (P.initial_mem _).1.trans (P.initial_mem _).2

end Profile

/-- Net demand at each bus already subtracts available renewable and conventional
output. Negative values allow charging or export. Failure paths can be correlated. -/
structure System (n : ℕ) (I W J : Type*) where
  net : W → Fin n → I → ℝ
  base : W → Profile n I
  project : W → J → Profile n I

namespace System

variable (D : System n I W J)

/-- Time expansion for common capital and path-specific dispatch. -/
def grid : Grid W (Node n I) J where
  need w v := (if v.2.2 then 0 else D.net w v.1 v.2.1) - (D.base w).opening v
  line w := (D.base w).arc
  store w v a := (D.project w a).opening v
  upgrade w u v a := (D.project w a).arc u v
  line_nonneg w := (D.base w).arc_nonneg
  store_nonneg w v a := (D.project w a).opening_nonneg v
  upgrade_nonneg w u v a := (D.project w a).arc_nonneg u v

variable [Fintype I] [Fintype J]

/-- All region-hour cuts, including cuts separating the battery from its bus,
are jointly necessary and sufficient for the portfolio. -/
theorem secure_iff (x : J → ℝ) :
    D.grid.Secure x ↔ (∀ a, 0 ≤ x a) ∧ ∀ w (S : Finset (Node n I)),
      ∑ v ∈ S, (if v.2.2 then 0 else D.net w v.1 v.2.1) ≤
        (∑ v ∈ S, (D.base w).opening v) + incoming (D.base w).arc S +
        ∑ a, ((∑ v ∈ S, (D.project w a).opening v) +
          incoming (D.project w a).arc S) * x a := by
  rw [Grid.secure_iff]
  apply and_congr_right
  intro _
  rw [Prod.forall]
  apply forall_congr'
  intro w
  apply forall_congr'
  intro S
  simp only [Grid.deficit, Grid.relief, Matrix.mulVec, dotProduct, Matrix.of_apply,
    grid, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

end System

variable [Fintype I]

/-- A regional block includes the buses and their storage on every selected hour. -/
def block (T : Finset (Fin n)) (R : Finset I) : Finset (Node n I) :=
  T ×ˢ (R ×ˢ Finset.univ)

namespace Profile

variable (P : Profile n I) {T : Finset (Fin n)} {R : Finset I} {t : Fin n} {i : I}

private theorem bus_entry (ht : t ∈ T) (hi : i ∈ R) :
    ∑ v ∈ (block T R)ᶜ, P.arc v (t, i, false) =
      ∑ j ∈ Rᶜ, P.line t j i := by
  let f : I → Node n I := fun j ↦ (t, j, false)
  have hsub : Rᶜ.image f ⊆ (block T R)ᶜ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    simp [block, f, Finset.mem_compl.mp hj]
  rw [← Finset.sum_subset hsub (f := fun v ↦ P.arc v (t, i, false)) ?_]
  · rw [Finset.sum_image (by intro a _ b _ h; simpa [f] using h)]
    simp [arc, f]
  · rintro ⟨s, j, b⟩ hv hne
    have hn := Finset.mem_compl.mp hv
    cases b
    · by_cases h : s = t
      · subst s
        have hj : j ∉ R := fun hj ↦ hn (by simp [block, ht, hj])
        exact (hne (Finset.mem_image.mpr ⟨j, Finset.mem_compl.mpr hj, rfl⟩)).elim
      simp [arc, h]
    · have h : ¬ (s = t ∧ j = i) := by
        rintro ⟨rfl, rfl⟩
        exact hn (by simp [block, ht, hi])
      simp only [arc, ite_eq_right h]

/-- Opening charge at the horizon boundary, and at most nameplate energy later. -/
def entryStock (a : Fin n) (i : I) : ℝ :=
  if a.val = 0 then P.initial i else P.energy i

private theorem battery_entry {a : Fin n} (ha : ∀ u ∈ T, a ≤ u)
    (hp : ∀ u ∈ T, u ≠ a → ∀ s : Fin n, s.val + 1 = u.val → s ∈ T)
    (ht : t ∈ T) (hi : i ∈ R) :
    P.opening (t, i, true) + (∑ v ∈ (block T R)ᶜ, P.arc v (t, i, true)) ≤
      if t = a then P.entryStock a i else 0 := by
  let pred : Fin n := ⟨t.val - 1, by omega⟩
  let y : Node n I := (pred, i, true)
  have unique (v : Node n I) (hv : v ∈ (block T R)ᶜ)
      (hne : P.arc v (t, i, true) ≠ 0) : v = y ∧ t = a ∧ t.val ≠ 0 := by
    obtain ⟨s, j, b⟩ := v
    have hn := Finset.mem_compl.mp hv
    cases b
    · simp only [arc] at hne
      split at hne
      · next h =>
          obtain ⟨rfl, rfl⟩ := h
          exact (hn (by simp [block, ht, hi])).elim
      · contradiction
    · simp only [arc] at hne
      split at hne
      · next h =>
          obtain ⟨he, rfl⟩ := h
          have hs : s = pred := Fin.ext (by dsimp [pred]; omega)
          refine ⟨by simp [y, hs], ?_, by omega⟩
          by_contra hta
          exact hn (by simp [block, hp t ht hta s he, hi])
      · contradiction
  by_cases h : ∀ v ∈ (block T R)ᶜ, P.arc v (t, i, true) = 0
  · rw [Finset.sum_eq_zero h, add_zero]
    by_cases hz : t.val = 0
    · have he : t = a := by have := ha t ht; omega
      rw [ite_eq_left he]
      subst a
      simp [opening, entryStock, hz]
    · simp only [opening, hz, and_false, ite_false]
      split
      · unfold entryStock
        split
        · exact (P.initial_mem i).1
        · exact (P.initial_mem i).1.trans (P.initial_mem i).2
      · exact le_rfl
  push Not at h
  obtain ⟨v, hv, hn⟩ := h
  obtain ⟨rfl, he, hz⟩ := unique v hv hn
  rw [Finset.sum_eq_single_of_mem y hv (fun z hz hne ↦ by
    by_contra hn
    exact hne (unique z hz hn).1), ite_eq_left he]
  simp only [opening, hz, and_false, ite_false, zero_add]
  subst a
  rw [entryStock, ite_eq_right hz]
  dsimp [y] at hn ⊢
  simp only [arc] at hn ⊢
  split <;> first | exact le_rfl | exact (P.initial_mem i).1.trans (P.initial_mem i).2

/-- Over a consecutive window the block can receive at most one tank of energy
per site plus the sum of hourly import capacities. Internal transfers cancel. -/
theorem block_bound (a b : Fin n) (hab : a ≤ b) (R : Finset I) :
    let S := block (Finset.Icc a b) R
    (∑ v ∈ S, P.opening v) + incoming P.arc S ≤
      (∑ i ∈ R, P.entryStock a i) + ∑ t ∈ Finset.Icc a b, incoming (P.line t) R := by
  intro S
  let T := Finset.Icc a b
  have ha (u) (hu : u ∈ T) := (Finset.mem_Icc.mp hu).1
  have hp (u) (hu : u ∈ T) (hne : u ≠ a) (s : Fin n) (he : s.val + 1 = u.val) :
      s ∈ T := by
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hu
    exact Finset.mem_Icc.mpr (by omega)
  unfold incoming
  rw [← Finset.sum_add_distrib]
  change (∑ v ∈ T ×ˢ (R ×ˢ Finset.univ), _) ≤ _
  rw [Finset.sum_product]
  have he : (∑ i ∈ R, P.entryStock a i) =
      ∑ t ∈ T, ∑ i ∈ R, if t = a then P.entryStock a i else 0 := by
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq', T, hab]
  rw [he, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  rw [Finset.sum_product, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Fintype.sum_bool]
  apply add_le_add
  · exact P.battery_entry ha hp ht hi
  · change P.opening (t, i, false) + (∑ v ∈ (block T R)ᶜ, P.arc v (t, i, false)) ≤ _
    rw [P.bus_entry ht hi]
    simp [opening]

end Profile

namespace System

variable [Fintype J] {D : System n I W J} {x : J → ℝ}

/-- Prolonged blackout certificate. Excess net demand across any region set
and interval must fit opening energy capacity and surviving imports, including
the contributions of the same installed projects across the whole path. -/
theorem window_bound (hx : D.grid.Secure x) (w : W) (a b : Fin n) (hab : a ≤ b)
    (R : Finset I) :
    let supply := fun P : Profile n I ↦
      (∑ i ∈ R, P.entryStock a i) + ∑ t ∈ Finset.Icc a b, incoming (P.line t) R
    (∑ t ∈ Finset.Icc a b, ∑ i ∈ R, D.net w t i) ≤
      supply (D.base w) + ∑ j, supply (D.project w j) * x j := by
  intro supply
  have h := ((D.secure_iff x).mp hx).2 w (block (Finset.Icc a b) R)
  refine le_trans (le_trans ?_ h) (add_le_add ((D.base w).block_bound a b hab R)
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      ((D.project w j).block_bound a b hab R) (hx.1 j)))
  simp [block, Finset.sum_product]

/-- Common optimal investment and matching state-time cut prices, conditional
on feasibility. Positive prices bind by Grid.tight_cut. -/
theorem minimum [Fintype W] (hx : D.grid.Secure x) {c : J → ℝ} (hc : ∀ j, 0 ≤ c j) :
    ∃ y p, D.grid.Secure y ∧ D.grid.Prices c p ∧
      dotProduct c y = dotProduct D.grid.deficit p ∧
      (∀ z, D.grid.Secure z → dotProduct c y ≤ dotProduct c z) ∧
      ∀ r, 0 < p r → D.grid.deficit r = D.grid.relief.mulVec y r := by
  obtain ⟨y, p, hy, hp, he, hm⟩ := Grid.minimum hx hc
  exact ⟨y, p, hy, hp, he, hm, Grid.tight_cut hy hp he⟩

end System

section Example

/-- One empty store can shift one MWh of renewable surplus. Each unit purchased
adds one fully charged MWh and one MW of discharge power. No imports. -/
def island (first last : ℝ) : System 2 Unit Unit Unit where
  net _ t _ := if t = 0 then first else last
  base _ := ⟨fun _ _ _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0,
    by intros; exact le_rfl, by intros; exact zero_le_one, by intros; exact zero_le_one,
    fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  project _ _ := ⟨fun _ _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
    by intros; exact le_rfl, by intros; exact le_rfl, by intros; exact zero_le_one,
    fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩

private theorem island_bounds (a b x : ℝ)
    (hx : (island a b).grid.Secure (fun _ ↦ x)) : a ≤ x ∧ a + b ≤ x := by
  have h := System.window_bound hx () 0 1 (by decide) Finset.univ
  have h0 := System.window_bound hx () 0 0 le_rfl Finset.univ
  have ht : Finset.Icc (0 : Fin 2) 1 = {0, 1} := by decide
  norm_num [island, Profile.entryStock, incoming, ht] at h h0
  exact ⟨h0, h⟩

private theorem island_dispatch (a b x u v z : ℝ)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hu1 : u ≤ x) (hfirst : a + v ≤ u) (hz : z = x - u + v) (hlast : b ≤ z) :
    (island a b).grid.Secure (fun _ ↦ x) := by
  have hz0 : 0 ≤ z := by linarith
  have hz1 : z ≤ 1 + x := by linarith
  let f : Node 2 Unit → Node 2 Unit → ℝ := fun i j ↦
    if i.1 = 0 then
      if i.2.2 then
        if j.1 = 0 then (if j.2.2 then 0 else u) else (if j.2.2 then z else 0)
      else if j.1 = 0 ∧ j.2.2 then v else 0
    else if i.2.2 ∧ j.1 = 1 ∧ j.2.2 = false then z else 0
  have cases2 (t : Fin 2) : t = 0 ∨ t = 1 := by omega
  refine ⟨fun _ ↦ hx, fun _ ↦ ⟨f, ⟨?_, ?_⟩, ?_⟩⟩
  · intro i j
    change 0 ≤ f i j
    unfold f
    split_ifs <;> first | exact le_rfl | assumption
  · rintro ⟨t, _, c⟩ ⟨s, _, e⟩
    rcases cases2 t with rfl | rfl <;> rcases cases2 s with rfl | rfl <;>
      cases c <;> cases e <;>
      norm_num [f, Grid.capacity, System.grid, island, Profile.arc] <;> linarith
  · rintro ⟨t, _, c⟩
    rcases cases2 t with rfl | rfl <;> cases c <;>
      norm_num [MathEconLib.Examples.AidEntry.residual, Grid.load, System.grid, island,
        Profile.opening, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, f] <;>
      linarith

/-- For two isolated hours the exact investment is the largest of zero, the
first-hour deficit, total deficit, and second-hour deficit less one MWh.
The last term reflects the existing store's limited charging capability. -/
theorem island_iff (a b x : ℝ) :
    (island a b).grid.Secure (fun _ ↦ x) ↔ max (max 0 a) (max (a + b) (b - 1)) ≤ x := by
  simp only [max_le_iff]
  constructor
  · intro hx
    obtain ⟨ha, hab⟩ := island_bounds a b x hx
    have h := System.window_bound hx () 1 1 le_rfl Finset.univ
    norm_num [island, Profile.entryStock, incoming] at h
    exact ⟨⟨hx.1 (), ha⟩, hab, by linarith⟩
  · rintro ⟨⟨hx, ha⟩, hab, hb⟩
    rcases le_total 0 a with h | h
    · exact island_dispatch a b x a 0 (x - a) hx h le_rfl zero_le_one ha
        (by linarith) (by linarith) (by linarith)
    rcases le_total (-a) 1 with h1 | h1
    · exact island_dispatch a b x 0 (-a) (x - a) hx le_rfl (by linarith) h1 hx
        (by linarith) (by linarith) (by linarith)
    exact island_dispatch a b x 0 1 (x + 1) hx le_rfl zero_le_one le_rfl hx
      (by linarith) (by linarith) (by linarith)

/-- The same total net load can require different investments. Surplus arriving
after the outage cannot be borrowed. Two deficits exhaust a single charged MWh. -/
example :
    (island (-1) 1).grid.Secure (fun _ ↦ 0) ∧
    ¬ (island 1 (-1)).grid.Secure (fun _ ↦ 0) ∧
    ¬ (island 1 1).grid.Secure (fun _ ↦ 1) ∧
    (island 1 1).grid.Secure (fun _ ↦ 2) := by
  norm_num [island_iff, max_le_iff]

end Example

end MathEconLibExamples.GridCuts.TimeGrid
