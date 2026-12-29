/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Basic
public import MathEconLib.Optimization.FiniteLP
import Mathlib.Tactic.NormNum

/-!
# Activity analysis with exact material balances

Columns are activities, rows are scarce resources or material accounts.
A net output column is output minus input. Zero deliveries close internal
accounts. A prescribed final demand can also be nonzero. Resource prices
are nonnegative while material prices are signed. All values refer to one
period. Technologies, physical units and yields are supplied by the modeler.
-/

@[expose] public section

namespace MathEconLibExamples.ActivityNetwork

open MathEconLib.Optimization FiniteLP

variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]

/-- Production program in MEL's nonnegative-slack convention. -/
noncomputable def program (A : R → I → ℝ) (b : R → ℝ) (S : J → I → ℝ)
    (d : J → ℝ) (c : I → ℝ) : ConstrainedProgram (I → ℝ) (R ⊕ I) J where
  objective := total c
  ineq := Sum.elim (fun r x ↦ b r - total (A r) x) (fun i x ↦ x i)
  eq j x := d j - total (S j) x

variable {A : R → I → ℝ} {b p : R → ℝ} {S : J → I → ℝ} {d q : J → ℝ} {c x : I → ℝ}

omit [Fintype R] [Fintype J] in
theorem feasible_iff :
    x ∈ (program A b S d c).feasible ↔ FiniteLP.Balanced A b S d x := by
  simp only [ConstrainedProgram.feasible, program, Set.mem_ofPred_eq, FiniteLP.Balanced, Feasible,
    Sum.forall, Sum.elim_inl, Sum.elim_inr, sub_nonneg, sub_eq_zero]
  exact ⟨fun ⟨⟨hr, hi⟩, he⟩ ↦ ⟨⟨hi, hr⟩, fun j ↦ (he j).symm⟩,
    fun ⟨⟨hi, hr⟩, he⟩ ↦ ⟨⟨hr, hi⟩, fun j ↦ (he j).symm⟩⟩

/-- A feasible activity plan solves the program exactly when some resource
and material prices cover all columns and reproduce its profit. -/
theorem solution_iff :
    x ∈ (program A b S d c).solutions ↔ FiniteLP.Balanced A b S d x ∧
      ∃ p q, Supports A S c p q ∧ total c x = total b p + total d q := by
  rw [ConstrainedProgram.mem_solutions_iff, feasible_iff]
  constructor
  · rintro ⟨hx, hm⟩
    have h (y) (hy : FiniteLP.Balanced A b S d y) : total c y ≤ total c x :=
      hm (feasible_iff.mpr hy)
    obtain ⟨y, p, q, hy, hp, he⟩ := strong_mixed hx ⟨_, h⟩
    exact ⟨hx, p, q, hp, le_antisymm (weak_mixed hx hp) (he.ge.trans (h y hy))⟩
  · rintro ⟨hx, p, q, hp, he⟩
    exact ⟨hx, fun _ hy ↦ (weak_mixed (feasible_iff.mp hy) hp).trans he.ge⟩

/-- Bounded profit and a feasible plan suffice for joint attainment. -/
theorem exists_supported (hx : FiniteLP.Balanced A b S d x)
    (h : ∃ M, ∀ y, FiniteLP.Balanced A b S d y → total c y ≤ M) :
    ∃ y p q, y ∈ (program A b S d c).solutions ∧ Supports A S c p q ∧
      total c y = total b p + total d q := by
  obtain ⟨y, p, q, hy, hp, he⟩ := strong_mixed hx h
  exact ⟨y, p, q, solution_iff.mpr ⟨hy, p, q, hp, he⟩, hp, he⟩

/-- With balanced flows the entire gap splits into unused resource value
and the excess of imputed cost over return on operated columns. -/
theorem gap (hx : FiniteLP.Balanced A b S d x) (c : I → ℝ) (p : R → ℝ) (q : J → ℝ) :
    total b p + total d q - total c x =
      (∑ r, (b r - total (A r) x) * p r) +
        ∑ i, ((∑ r, A r i * p r) + (∑ j, S j i * q j) - c i) * x i := by
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    accounting A p x, accounting S q x, hx.2]
  unfold total
  ring

/-- Under any covering prices, optimality at a matching bill is equivalent
to zero priced slack on every resource and zero margin on every active column. -/
theorem equality_iff (hx : FiniteLP.Balanced A b S d x) (hp : Supports A S c p q) :
    total c x = total b p + total d q ↔
    (∀ r, (b r - total (A r) x) * p r = 0) ∧
      ∀ i, ((∑ r, A r i * p r) + (∑ j, S j i * q j) - c i) * x i = 0 := by
  have hr (r : R) (_ : r ∈ Finset.univ) :=
    mul_nonneg (sub_nonneg.mpr (hx.1.2 r)) (hp.1 r)
  have hi (i : I) (_ : i ∈ Finset.univ) :=
    mul_nonneg (sub_nonneg.mpr (hp.2 i)) (hx.1.1 i)
  rw [eq_comm, ← sub_eq_zero, gap hx, add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg hr) (Finset.sum_nonneg hi),
    Finset.sum_eq_zero_iff_of_nonneg hr, Finset.sum_eq_zero_iff_of_nonneg hi]
  simp only [Finset.mem_univ, forall_const]

/-- One price system bounds the value of simultaneous resource and order changes. -/
theorem reprice {b' : R → ℝ} {d' : J → ℝ} {y : I → ℝ}
    (hp : Supports A S c p q) (he : total c x = total b p + total d q)
    (hy : FiniteLP.Balanced A b' S d' y) :
    total c y - total c x ≤ total (b' - b) p + total (d' - d) q := by
  have h := weak_mixed hy hp
  simp only [total, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at h he ⊢
  linarith

/-- For a square input-output technology with one unit of own output,
the net delivery row is exactly the Leontief balance. -/
theorem leontief [DecidableEq I] (T : I → I → ℝ) (i : I) (x : I → ℝ) :
    total (fun k ↦ (if k = i then 1 else 0) - T i k) x = x i - total (T i) x := by
  simp [total, sub_mul, Finset.sum_sub_distrib, ite_mul]

omit [Fintype R] in
/-- The square input-output model embeds without any assumption on the
invertibility of the technology matrix. -/
theorem leontief_iff [DecidableEq I] (T : I → I → ℝ) (d : I → ℝ) :
    x ∈ (program A b (fun i k ↦ (if k = i then 1 else 0) - T i k) d c).feasible ↔
      Feasible A b x ∧ ∀ i, x i = total (T i) x + d i := by
  rw [feasible_iff]
  simp only [FiniteLP.Balanced, leontief, sub_eq_iff_eq_add']

/-! ## A closed intermediate and residue loop

The three activities are fresh input, conversion and recovery. A conversion
uses one intermediate and produces one residue. Recovery uses two residues
to return one intermediate. Conversion earns five, recovery costs two.
The first balance is fresh + recovery = conversion, the second is
conversion = 2 × recovery. Only fresh input uses the outside resource.
-/

namespace Loop

/-- Fresh input, conversion and recovery rates in that order. -/
def rates (a b c : ℝ) : Unit ⊕ Bool → ℝ :=
  Sum.elim (fun _ ↦ a) (fun i ↦ if i then b else c)

/-- Exact optimum for every nonnegative fresh input allowance. The signed
prices correspond to the convention that positive net deliveries leave the plant. -/
theorem optimum (k : ℝ) (hk : 0 ≤ k) :
    let A := fun _ : Unit ↦ rates 1 0 0
    let S := fun j : Bool ↦ if j then rates 1 (-1) 1 else rates 0 1 (-2)
    let c := rates 0 5 (-2)
    let x := rates k (2 * k) k
    let q := fun j : Bool ↦ if j then (-8 : ℝ) else -3
    x ∈ (program A (fun _ ↦ k) S 0 c).solutions ∧ total c x = 8 * k ∧
      Supports A S c (fun _ ↦ 8) q := by
  dsimp only
  rw [solution_iff]
  refine ⟨⟨?_, fun _ ↦ 8, fun j ↦ if j then -8 else -3, ?_, ?_⟩, ?_, ?_⟩
  all_goals
    norm_num [FiniteLP.Balanced, Feasible, Supports, total, rates, Fintype.sum_sum_type,
      Sum.forall, Bool.forall_bool, hk]
  all_goals linarith

/-- Imposing nonnegative material prices would destroy dual feasibility. -/
theorem negative {p : Unit → ℝ} {q : Bool → ℝ}
    (h : Supports (fun _ ↦ rates 1 0 0)
      (fun j ↦ if j then rates 1 (-1) 1 else rates 0 1 (-2)) (rates 0 5 (-2)) p q) :
    q true ≤ -8 := by
  have h₁ := h.2 (.inr true)
  have h₂ := h.2 (.inr false)
  norm_num [rates] at h₁ h₂
  linarith

end Loop

end MathEconLibExamples.ActivityNetwork
