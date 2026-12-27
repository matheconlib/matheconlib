/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.BatchCycle
public import MathEconLibExamples.Optimization.ChangeoverOrder
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Joint production scheduling and retrofit value

A plant runs each product once per round. Both setup expenditure and downtime can
depend on the entire order. The producer chooses a single tour and a continuous
cycle length. Production load and the inventory coefficient are fixed within a
technology. Idle time is allowed. All costs are steady-state rates except for the
up-front investment. The supplied present-value factor converts a constant cost
rate into current money. There are no transition losses or salvage payments.

For each order the economic cycle from `BatchCycle` eliminates the continuous
choice. Finite attainment then gives a joint optimum. When setup expenditure is
constant the fastest order sets the optimal period, but slower orders can tie.
The four-product example uses the directed cut bound from `ChangeoverOrder`.

See [design #1526](https://github.com/matheconlib/matheconlib/issues/1526).
-/

@[expose] public noncomputable section

namespace MathEconLib.ReactorInvestment

open Preferences ChangeoverOrder Optimization.BatchCycle

/-- Technology for one round. Only connected orders need positive setup and downtime. -/
structure Line (I : Type*) [Fintype I] where
  setup : Equiv.Perm I → ℝ
  down : Equiv.Perm I → ℝ
  load : ℝ
  holding : ℝ
  load_nonneg : 0 ≤ load
  load_lt : load < 1
  holding_pos : 0 < holding
  setup_pos : ∀ σ, IsTour σ → 0 < setup σ
  down_pos : ∀ σ, IsTour σ → 0 < down σ

variable {I : Type*} [Fintype I]

namespace Line

variable (L : Line I) {σ τ : Equiv.Perm I} {t : ℝ}

/-- One connected round with sufficient time for production and changeovers. -/
def feasible : Set (Equiv.Perm I × ℝ) :=
  {x | IsTour x.1 ∧ L.load * x.2 + L.down x.1 ≤ x.2}

/-- Relevant cost per time unit. -/
def rate (x : Equiv.Perm I × ℝ) : ℝ := cost (L.setup x.1) L.holding x.2

/-- All jointly optimal plans. -/
def best := Choice.maximizers (Preference.ofUtility fun x ↦ -L.rate x) L.feasible

/-- Least feasible period at this order. -/
def minimumTime (σ : Equiv.Perm I) := L.down σ / (1 - L.load)

/-- Cost-minimizing period conditional on the production order. -/
def cycle (σ : Equiv.Perm I) := period (L.setup σ) L.holding (L.minimumTime σ)

/-- The rate to use when comparing orders. -/
def optimized (σ : Equiv.Perm I) := L.rate (σ, L.cycle σ)

theorem feasible_iff : (σ, t) ∈ L.feasible ↔ IsTour σ ∧ L.minimumTime σ ≤ t :=
  and_congr_right fun _ ↦ time_iff L.load_lt

theorem cycle_feasible (hσ : IsTour σ) : (σ, L.cycle σ) ∈ L.feasible :=
  L.feasible_iff.mpr ⟨hσ, le_max_left _ _⟩

theorem best_iff {x : Equiv.Perm I × ℝ} :
    x ∈ L.best ↔ x ∈ L.feasible ∧ ∀ y ∈ L.feasible, L.rate x ≤ L.rate y := by
  simp only [best, Choice.mem_maximizers_ofUtility, isMaxOn_iff, neg_le_neg_iff]

private theorem strict (hx : (σ, t) ∈ L.feasible) (hne : t ≠ L.cycle σ) :
    L.optimized σ < L.rate (σ, t) := by
  obtain ⟨hs, ht⟩ := L.feasible_iff.mp hx
  exact cost_lt (L.setup_pos σ hs) L.holding_pos
    (div_pos (L.down_pos σ hs) (sub_pos.mpr L.load_lt)) ht hne

/-- Eliminate the continuous decision without selecting among tied orders. -/
theorem joint_iff :
    (σ, t) ∈ L.best ↔
      σ ∈ Choice.maximizers (Preference.ofUtility fun s ↦ -L.optimized s) {s | IsTour s} ∧
      t = L.cycle σ := by
  rw [L.best_iff, Choice.mem_maximizers_ofUtility, isMaxOn_iff]
  constructor
  · rintro ⟨hx, hm⟩
    have hs := (L.feasible_iff.mp hx).1
    have he : t = L.cycle σ := by
      by_contra hn
      exact (L.strict hx hn).not_ge (hm _ (L.cycle_feasible hs))
    subst t
    exact ⟨⟨hs, fun s h ↦ neg_le_neg (hm _ (L.cycle_feasible h))⟩, rfl⟩
  · rintro ⟨⟨hs, hm⟩, rfl⟩
    refine ⟨L.cycle_feasible hs, ?_⟩
    rintro ⟨s, u⟩ hu
    have h : L.optimized σ ≤ L.optimized s :=
      neg_le_neg_iff.mp (hm s (L.feasible_iff.mp hu).1)
    by_cases he : u = L.cycle s
    · subst u
      exact h
    exact h.trans (L.strict hu he).le

/-- A finite menu of tours suffices even though periods range over the reals. -/
theorem exists_best (hne : ∃ s : Equiv.Perm I, IsTour s) : L.best.Nonempty := by
  classical
  obtain ⟨s, hs⟩ := Choice.maximizers_nonempty_of_finite
    (CompletePreference.ofUtility fun s ↦ -L.optimized s)
    (Set.toFinite {s | IsTour s}) hne
  exact ⟨(s, L.cycle s), L.joint_iff.mpr ⟨hs, rfl⟩⟩

/-- With order-independent setup cost, every tour fitting the fastest tour's
optimal period ties. A slow tour cannot compensate by changing the period. -/
theorem constant_setup_iff (hτ : IsTour τ)
    (hk : ∀ s, IsTour s → L.setup s = L.setup τ)
    (hd : ∀ s, IsTour s → L.down τ ≤ L.down s) :
    (σ, t) ∈ L.best ↔ (σ, t) ∈ L.feasible ∧ t = L.cycle τ := by
  have compare (s : Equiv.Perm I) (u : ℝ) (hu : (s, u) ∈ L.feasible)
      (hne : u ≠ L.cycle τ) : L.optimized τ < L.rate (s, u) := by
    have hs : IsTour s := hu.1
    have hf : (τ, u) ∈ L.feasible := ⟨hτ, (add_le_add le_rfl (hd s hs)).trans hu.2⟩
    have he : L.rate (s, u) = L.rate (τ, u) := by simp [rate, hk s hs]
    rw [he]
    exact L.strict hf hne
  rw [L.best_iff]
  constructor
  · rintro ⟨hx, hm⟩
    exact ⟨hx, by
      by_contra hn
      exact (compare σ t hx hn).not_ge (hm _ (L.cycle_feasible hτ))⟩
  · rintro ⟨hx, rfl⟩
    refine ⟨hx, ?_⟩
    rintro ⟨s, u⟩ hu
    have he : L.rate (σ, L.cycle τ) = L.optimized τ := by
      simp [optimized, rate, hk σ hx.1]
    rw [he]
    by_cases h : u = L.cycle τ
    · subst u
      exact le_of_eq (by simp [optimized, rate, hk s hu.1])
    exact (compare s u hu h).le

/-- A single upgraded plan covers the capital charge against every incumbent plan
exactly up to the discounted difference of the two optimized cost rates. -/
theorem capital_iff {old new : Line I} {x y : Equiv.Perm I × ℝ}
    (hx : x ∈ old.best) (hy : y ∈ new.best) {A : ℝ} (ha : 0 < A) (capital : ℝ) :
    (∃ z ∈ new.feasible, ∀ w ∈ old.feasible,
      capital + A * new.rate z ≤ A * old.rate w) ↔
      capital ≤ A * (old.rate x - new.rate y) := by
  obtain ⟨fx, mx⟩ := old.best_iff.mp hx
  obtain ⟨fy, my⟩ := new.best_iff.mp hy
  rw [mul_sub, le_sub_iff_add_le]
  constructor
  · rintro ⟨z, fz, hz⟩
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (my z fz) ha.le)).trans (hz x fx)
  · intro h
    exact ⟨y, fy, fun w fw ↦ h.trans (mul_le_mul_of_nonneg_left (mx w fw) ha.le)⟩

/-- No externally supplied optimizers are needed for a unique break-even threshold.
A negative threshold means the upgrade needs a subsidy even at zero purchase price. -/
theorem existsUnique_threshold (old new : Line I) (hne : ∃ s : Equiv.Perm I, IsTour s)
    {A : ℝ} (ha : 0 < A) :
    ∃! B : ℝ, ∀ C : ℝ, (∃ z ∈ new.feasible, ∀ w ∈ old.feasible,
      C + A * new.rate z ≤ A * old.rate w) ↔ C ≤ B := by
  obtain ⟨x, hx⟩ := old.exists_best hne
  obtain ⟨y, hy⟩ := new.exists_best hne
  have test := capital_iff hx hy ha
  refine ⟨_, test, ?_⟩
  intro b hb
  exact le_antisymm ((test b).mp ((hb b).mpr le_rfl)) ((hb _).mp ((test _).mpr le_rfl))

end Line

namespace Example

open ChangeoverOrder.Plant

/-- The directed cut supplies a global downtime bound without enumerating tours. -/
theorem one_wash {s : Equiv.Perm (Fin 4)} (hs : IsTour s) : 1 ≤ bill wash s := by
  have h := prices.lower hs
  rwa [← (prices.equality_iff grouped_tour).mpr grouped_tight, bills.1] at h

/-- At half load a wash takes one time unit. The retrofit removes three additional
units of fixed downtime. Setup expenditure stays at 16 per round. -/
def line (b : ℕ) : Line (Fin 4) where
  setup _ := 16
  down s := b + bill wash s
  load := 1 / 2
  holding := 1
  load_nonneg := by norm_num
  load_lt := by norm_num
  holding_pos := one_pos
  setup_pos _ _ := by norm_num
  down_pos _ hs := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (one_pos.trans_le (one_wash hs))

theorem best_iff (b : ℕ) {s : Equiv.Perm (Fin 4)} {t : ℝ} :
    (s, t) ∈ (line b).best ↔ (s, t) ∈ (line b).feasible ∧ t = (line b).cycle grouped := by
  apply (line b).constant_setup_iff grouped_tour (fun _ _ ↦ rfl)
  intro x hx
  change (b : ℝ) + bill wash grouped ≤ b + bill wash x
  rw [bills.1]
  exact add_le_add le_rfl (one_wash hx)

private theorem root : Real.sqrt 16 = 4 := by
  have e : (16 : ℝ) = 4 ^ 2 := by norm_num
  rw [e, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]

theorem incumbent : (grouped, 8) ∈ (line 3).best := by
  rw [best_iff, Line.feasible_iff]
  refine ⟨⟨grouped_tour, ?_⟩, ?_⟩ <;>
    norm_num [Line.cycle, Line.minimumTime, line, bills.1, period, root, max_def]

/-- After the investment the two-wash order fits the economic cycle. -/
theorem upgraded : (alternating, 4) ∈ (line 0).best := by
  rw [best_iff, Line.feasible_iff]
  refine ⟨⟨alternating_tour, ?_⟩, ?_⟩ <;>
    norm_num [Line.cycle, Line.minimumTime, line, bills.1, bills.2.1, period, root, max_def]

/-- The two-wash order was excluded at every possible incumbent period. -/
theorem alternating_excluded (t : ℝ) : (alternating, t) ∉ (line 3).best := by
  intro h
  obtain ⟨hf, he⟩ := (best_iff 3).mp h
  have ht : t = 8 := he.trans ((best_iff 3).mp incumbent).2.symm
  have htime := ((line 3).feasible_iff.mp hf).2
  norm_num [Line.minimumTime, line, bills.2.1, ht] at htime

/-- The original order and the formerly excluded one now tie. -/
theorem grouped_also_optimal : (grouped, 4) ∈ (line 0).best := by
  rw [best_iff, Line.feasible_iff]
  refine ⟨⟨grouped_tour, ?_⟩, ((best_iff 0).mp upgraded).2⟩
  norm_num [Line.minimumTime, line, bills.1]

/-- At present-value factor five the savings of two per time unit cover ten up front. -/
theorem retrofit_iff (C : ℝ) :
    (∃ z ∈ (line 0).feasible, ∀ w ∈ (line 3).feasible,
      C + 5 * (line 0).rate z ≤ 5 * (line 3).rate w) ↔ C ≤ 10 := by
  rw [Line.capital_iff incumbent upgraded (by norm_num : (0 : ℝ) < 5)]
  norm_num [Line.rate, line, cost]

end Example

end MathEconLib.ReactorInvestment
