/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Resource productivity on a finite menu

At price `r` per resource unit, maximize net benefit. The unique break-even price
is maximum productivity, and at that price the two choice sets coincide, ties included.
Only feasible costs must be positive. Benefits can be negative.

The iteration theorem covers any exact choice at each date starting from a feasible
project. Count distinct ratios, including the initial one. An approximate net benefit
oracle instead gives a price interval via `certified_interval`.

Reference: Werner Dinkelbach (1967), [On Nonlinear Fractional Programming](
https://doi.org/10.1287/mnsc.13.7.492), Management Science 13(7), 492–498.
-/

@[expose] public section

namespace MathEconLib.Optimization.Fractional

open Preferences

variable {X : Type*} {s : Finset X} (hs : s.Nonempty) (b c : X → ℝ)

/-- Greatest feasible benefit per resource unit. -/
noncomputable def optimum : ℝ := s.sup' hs (fun x => b x / c x)

/-- Highest net benefit at price `r` per unit. -/
noncomputable def residual (r : ℝ) : ℝ := s.sup' hs (fun x => b x - r * c x)

variable {b c} {r : ℝ} {x : X}

theorem mem_maximizers_iff (f : X → ℝ) :
    x ∈ Choice.maximizers (Preference.ofUtility f) (s : Set X) ↔
      x ∈ s ∧ s.sup' hs f = f x := by
  change (x ∈ s ∧ ∀ y ∈ s, f y ≤ f x) ↔ _
  exact and_congr_right fun hx =>
    ⟨fun h => le_antisymm ((Finset.sup'_le_iff hs f).2 h) (Finset.le_sup' f hx),
      fun h y hy => (Finset.le_sup' f hy).trans_eq h⟩

theorem attained :
    ∃ y ∈ Choice.maximizers (Preference.ofUtility (fun z => b z / c z)) (s : Set X),
      optimum hs b c = b y / c y := by
  obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_sup' hs (fun z => b z / c z)
  exact ⟨y, (mem_maximizers_iff hs _).2 ⟨hy, he⟩, he⟩

variable (hc : ∀ y ∈ s, 0 < c y)

include hc

theorem residual_pos_iff : 0 < residual hs b c r ↔ r < optimum hs b c := by
  unfold residual optimum
  rw [Finset.lt_sup'_iff, Finset.lt_sup'_iff]
  exact exists_congr fun y => and_congr_right fun hy =>
    sub_pos.trans (lt_div_iff₀ (hc y hy)).symm

theorem residual_neg_iff : residual hs b c r < 0 ↔ optimum hs b c < r := by
  unfold residual optimum
  rw [Finset.sup'_lt_iff, Finset.sup'_lt_iff]
  exact forall_congr' fun y => forall_congr' fun hy =>
    sub_neg.trans (div_lt_iff₀ (hc y hy)).symm

theorem certificate : r = optimum hs b c ↔ residual hs b c r = 0 := by
  have hp := residual_pos_iff hs (b := b) (r := r) hc
  have hn := residual_neg_iff hs (b := b) (r := r) hc
  constructor
  · intro e
    exact le_antisymm (le_of_not_gt fun h => (hp.mp h).ne e)
      (le_of_not_gt fun h => (hn.mp h).ne e.symm)
  · intro e
    exact le_antisymm (le_of_not_gt fun h => (hn.mpr h).ne e)
      (le_of_not_gt fun h => (hp.mpr h).ne e.symm)

/-- At the break-even price all ties carry over in both directions. -/
theorem maximizers_eq :
    Choice.maximizers (Preference.ofUtility (fun y => b y / c y)) (s : Set X) =
      Choice.maximizers (Preference.ofUtility
        (fun y => b y - optimum hs b c * c y)) (s : Set X) := by
  ext y
  rw [mem_maximizers_iff hs, mem_maximizers_iff hs]
  refine and_congr_right fun hy => ?_
  change optimum hs b c = b y / c y ↔
    residual hs b c (optimum hs b c) = b y - optimum hs b c * c y
  rw [(certificate hs hc).mp rfl, eq_comm (a := (0 : ℝ)), sub_eq_zero,
    eq_comm (a := optimum hs b c), div_eq_iff (hc y hy).ne']

/-- A constrained program with a finite feasible set can be solved at the break-even price. -/
theorem solutions_eq {I J : Type*} (P : ConstrainedProgram X I J)
    (hP : P.feasible = (s : Set X)) :
    ({ P with objective := fun y => P.objective y / c y }).solutions =
      ({ P with objective := fun y =>
        P.objective y - optimum hs P.objective c * c y }).solutions := by
  change Choice.maximizers _ P.feasible = Choice.maximizers _ P.feasible
  rw [hP]
  exact maximizers_eq hs hc

private theorem factor (hx : x ∈ s) :
    b x - r * c x = c x * (b x / c x - r) := by
  rw [mul_sub, mul_div_cancel₀ _ (hc x hx).ne', mul_comm (c x) r]

/-- Both coefficients are sharp, already on singleton menus. -/
theorem residual_bounds (hr : r ≤ optimum hs b c) :
    s.inf' hs c * (optimum hs b c - r) ≤ residual hs b c r ∧
      residual hs b c r ≤ s.sup' hs c * (optimum hs b c - r) := by
  obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_sup' hs (fun z => b z / c z)
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_right (Finset.inf'_le c hy) (sub_nonneg.mpr hr))
    unfold optimum
    rw [he, ← factor hc hy]
    exact Finset.le_sup' (fun z => b z - r * c z) hy
  · apply (Finset.sup'_le_iff hs _).2
    intro z hz
    rw [factor hc hz]
    exact (mul_le_mul_of_nonneg_left
      (sub_le_sub (Finset.le_sup' (fun w => b w / c w) hz) (le_refl r)) (hc z hz).le).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' c hz) (sub_nonneg.mpr hr))

/-- A feasible incumbent earns zero net benefit at its own ratio. If no competitor
can beat it by more than ε at that price, this interval encloses true productivity. -/
theorem certified_interval (hx : x ∈ s) {ε : ℝ}
    (hε : ∀ y ∈ s, b y - (b x / c x) * c y ≤ ε) :
    optimum hs b c ∈ Set.Icc (b x / c x) (b x / c x + ε / s.inf' hs c) := by
  have hlo : b x / c x ≤ optimum hs b c := Finset.le_sup' (fun z => b z / c z) hx
  have hp : 0 < s.inf' hs c := (Finset.lt_inf'_iff hs).2 hc
  refine ⟨hlo, ?_⟩
  have h := (residual_bounds hs hc hlo).1.trans ((Finset.sup'_le_iff hs _).2 hε)
  rw [mul_comm, ← le_div_iff₀ hp] at h
  linarith

/-- Every exact oracle selection improves a nonoptimal incumbent, even with ties. -/
theorem improves (hx : x ∈ s) (hne : b x / c x ≠ optimum hs b c) {y : X}
    (hy : y ∈ Choice.maximizers
      (Preference.ofUtility (fun z => b z - (b x / c x) * c z)) (s : Set X)) :
    b x / c x < b y / c y := by
  obtain ⟨hys, he⟩ := (mem_maximizers_iff hs _).1 hy
  have h := (residual_pos_iff hs hc).2
    (lt_of_le_of_ne (Finset.le_sup' (fun z => b z / c z) hx) hne)
  exact (lt_div_iff₀ (hc y hys)).2 (sub_pos.mp (h.trans_eq he))

/-- Before exhausting the distinct feasible ratios an exact iteration reaches zero
residual. The bound includes the initial ratio, so at most one fewer improvements
are required. The selection rule may vary with time. -/
theorem terminates (a : ℕ → X) (h₀ : a 0 ∈ s)
    (step : ∀ n, a (n + 1) ∈ Choice.maximizers
      (Preference.ofUtility (fun z => b z - (b (a n) / c (a n)) * c z)) (s : Set X)) :
    ∃ n < (s.image (fun z => b z / c z)).card,
      residual hs b c (b (a n) / c (a n)) = 0 := by
  let f := fun n => b (a n) / c (a n)
  let t := s.image (fun z => b z / c z)
  have ha : ∀ n, a n ∈ s
    | 0 => h₀
    | n + 1 => ((mem_maximizers_iff hs _).1 (step n)).1
  by_contra! bad
  have inc (n : ℕ) (hn : n < t.card) : f n < f (n + 1) :=
    improves hs hc (ha n) (fun e => bad n hn ((certificate hs hc).1 e)) (step n)
  have strict (i j : ℕ) (hij : i < j) (hj : j ≤ t.card) : f i < f j := by
    induction j, hij using Nat.le_induction with
    | base => exact inc i hj
    | succ k _ ih => exact (ih (by omega)).trans (inc k hj)
  have bound : (Finset.range (t.card + 1)).card ≤ t.card := by
    apply Finset.card_le_card_of_injOn f
    · exact fun n _ => Finset.mem_image_of_mem _ (ha n)
    · intro i hi j hj he
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      rcases lt_trichotomy i j with h | h | h
      · exact ((strict i j h (by omega)).ne he).elim
      · exact h
      · exact ((strict j i h (by omega)).ne he.symm).elim
  rw [Finset.card_range] at bound
  exact Nat.not_succ_le_self _ bound

omit hc

/-- The large project pays 10 for 8 units. The small project pays 6 for 3 units.
The strict comparisons on this two-point menu give opposite unique choices. -/
theorem project_reversal :
    let benefit : Bool → ℝ := fun large => if large then 10 else 6
    let cost : Bool → ℝ := fun large => if large then 8 else 3
    (∀ z, 0 < cost z) ∧
    Choice.maximizers (Preference.ofUtility benefit) Set.univ = {true} ∧
    Choice.maximizers (Preference.ofUtility (fun z => benefit z / cost z)) Set.univ = {false} := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · intro z
    cases z <;> norm_num
  · ext z
    change (z ∈ (Set.univ : Set Bool) ∧ ∀ w : Bool, w ∈ (Set.univ : Set Bool) →
      (if w then (10 : ℝ) else 6) ≤ (if z then 10 else 6)) ↔ z = true
    cases z <;> norm_num [Bool.forall_bool]
  · ext z
    change (z ∈ (Set.univ : Set Bool) ∧ ∀ w : Bool, w ∈ (Set.univ : Set Bool) →
      (if w then (10 : ℝ) else 6) / (if w then 8 else 3) ≤
      (if z then 10 else 6) / (if z then 8 else 3)) ↔ z = false
    cases z <;> norm_num [Bool.forall_bool]

/-- With zero cost, Lean's total division gives ratio zero but net benefit stays one. -/
theorem zero_cost_failure :
    let h := Finset.singleton_nonempty ()
    let gain := fun _ : Unit => (1 : ℝ)
    let cost := fun _ : Unit => (0 : ℝ)
    residual h gain cost (optimum h gain cost) ≠ 0 := by
  simp [residual]

end MathEconLib.Optimization.Fractional
