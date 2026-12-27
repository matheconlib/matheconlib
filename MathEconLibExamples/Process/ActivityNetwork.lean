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
noncomputable def program (A : Matrix R I ℝ) (b : R → ℝ) (S : Matrix J I ℝ)
    (d : J → ℝ) (c : I → ℝ) : ConstrainedProgram (I → ℝ) (R ⊕ I) J where
  objective := total c
  ineq := Sum.elim (fun r x ↦ b r - (A.mulVec x) r) (fun i x ↦ x i)
  eq j x := d j - (S.mulVec x) j

variable {A : Matrix R I ℝ} {b p : R → ℝ} {S : Matrix J I ℝ} {d q : J → ℝ} {c x : I → ℝ}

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

/-- A feasible plan and an objective bounded above on every feasible plan
suffice for joint attainment with signed material prices. -/
theorem exists_supported (hx : FiniteLP.Balanced A b S d x)
    (h : ∃ M, ∀ y, FiniteLP.Balanced A b S d y → total c y ≤ M) :
    ∃ y p q, y ∈ (program A b S d c).solutions ∧ Supports A S c p q ∧
      total c y = total b p + total d q := by
  obtain ⟨y, p, q, hy, hp, he⟩ := strong_mixed hx h
  exact ⟨y, p, q, solution_iff.mpr ⟨hy, p, q, hp, he⟩, hp, he⟩

/-- The shared LP gap specializes to this balanced activity plan. -/
theorem gap (hx : FiniteLP.Balanced A b S d x) (c : I → ℝ) (p : R → ℝ) (q : J → ℝ) :
    total b p + total d q - total c x =
      (∑ r, (b r - (A.mulVec x) r) * p r) +
        ∑ i, ((A.transpose.mulVec p) i + (S.transpose.mulVec q) i - c i) * x i :=
  FiniteLP.gap_mixed (funext hx.2) c p q

/-- The shared LP complementary-slackness criterion in the activity model. -/
theorem equality_iff (hx : FiniteLP.Balanced A b S d x) (hp : Supports A S c p q) :
    total c x = total b p + total d q ↔
    (∀ r, (b r - (A.mulVec x) r) * p r = 0) ∧
      ∀ i, ((A.transpose.mulVec p) i + (S.transpose.mulVec q) i - c i) * x i = 0 :=
  FiniteLP.eq_iff_complementary_slackness_mixed hx hp

/-- One price system bounds the value of simultaneous resource and order changes. -/
theorem reprice {b' : R → ℝ} {d' : J → ℝ} {y : I → ℝ}
    (hp : Supports A S c p q) (he : total c x = total b p + total d q)
    (hy : FiniteLP.Balanced A b' S d' y) :
    total c y - total c x ≤ total (b' - b) p + total (d' - d) q := by
  have h := weak_mixed hy hp
  simp only [total, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at h he ⊢
  linarith

/-- For a square input-output technology with one unit of own output,
the net delivery row is exactly the Leontief balance. -/
theorem leontief [DecidableEq I] (T : Matrix I I ℝ) (i : I) (x : I → ℝ) :
    (Matrix.of (fun i k ↦ (if k = i then 1 else 0) - T i k)).mulVec x i =
      x i - (T.mulVec x) i := by
  simp [Matrix.mulVec, Matrix.of_apply, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul]

omit [Fintype R] in
/-- The square input-output model embeds without any assumption on the
invertibility of the technology matrix. -/
theorem leontief_iff [DecidableEq I] (T : Matrix I I ℝ) (d : I → ℝ) :
    x ∈ (program A b (Matrix.of (fun i k ↦ (if k = i then 1 else 0) - T i k)) d c).feasible ↔
      Feasible A b x ∧ ∀ i, x i = (T.mulVec x) i + d i := by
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
    let A := Matrix.of (fun _ : Unit ↦ rates 1 0 0)
    let S := Matrix.of (fun j : Bool ↦ if j then rates 1 (-1) 1 else rates 0 1 (-2))
    let c := rates 0 5 (-2)
    let x := rates k (2 * k) k
    let q := fun j : Bool ↦ if j then (-8 : ℝ) else -3
    x ∈ (program A (fun _ ↦ k) S 0 c).solutions ∧ total c x = 8 * k ∧
      Supports A S c (fun _ ↦ 8) q := by
  dsimp only
  rw [solution_iff]
  refine ⟨⟨?_, fun _ ↦ 8, fun j ↦ if j then -8 else -3, ?_, ?_⟩, ?_, ?_⟩
  all_goals
    norm_num [FiniteLP.Balanced, Feasible, Supports, total, dotProduct, Matrix.mulVec,
      Matrix.transpose_apply, Matrix.of_apply, rates, Fintype.sum_sum_type,
      Sum.forall, Bool.forall_bool, hk]
  all_goals linarith

/-- Imposing nonnegative material prices would destroy dual feasibility. -/
theorem negative {p : Unit → ℝ} {q : Bool → ℝ}
    (h : Supports (Matrix.of (fun _ : Unit ↦ rates 1 0 0))
      (Matrix.of (fun j : Bool ↦ if j then rates 1 (-1) 1 else rates 0 1 (-2)))
      (rates 0 5 (-2)) p q) :
    q true ≤ -8 := by
  have h₁ := h.2 (.inr true)
  have h₂ := h.2 (.inr false)
  norm_num [rates, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, dotProduct] at h₁ h₂
  linarith

/-- The balance equations and capacity bound directly bound every feasible
loop plan's profit, independently of the price certificate. -/
theorem profit_upper (k : ℝ) {y : Unit ⊕ Bool → ℝ}
    (hy : FiniteLP.Balanced (Matrix.of (fun _ : Unit ↦ rates 1 0 0)) (fun _ ↦ k)
      (Matrix.of (fun j : Bool ↦ if j then rates 1 (-1) 1 else rates 0 1 (-2))) 0 y) :
    total (rates 0 5 (-2)) y ≤ 8 * k := by
  have hcap := hy.1.2 ()
  have hfirst := hy.2 true
  have hsecond := hy.2 false
  norm_num [total, dotProduct, Matrix.mulVec, Matrix.of_apply, rates, Fintype.sum_sum_type] at hcap hfirst hsecond ⊢
  linarith

/-- Exercise the general attainment theorem on the loop, using a feasible
plan and the exact upper bound. The returned material price is necessarily
negative, even though no price was supplied to the attainment theorem. -/
theorem attainment (k : ℝ) (hk : 0 ≤ k) :
    let A := Matrix.of (fun _ : Unit ↦ rates 1 0 0)
    let S := Matrix.of (fun j : Bool ↦ if j then rates 1 (-1) 1 else rates 0 1 (-2))
    let c := rates 0 5 (-2)
    ∃ y p q, y ∈ (program A (fun _ ↦ k) S 0 c).solutions ∧
      Supports A S c p q ∧ total c y = total (fun _ ↦ k) p + total 0 q ∧
      total c y = 8 * k ∧ q true ≤ -8 := by
  dsimp only
  have hfeas : FiniteLP.Balanced (Matrix.of (fun _ : Unit ↦ rates 1 0 0)) (fun _ ↦ k)
      (Matrix.of (fun j : Bool ↦ if j then rates 1 (-1) 1 else rates 0 1 (-2))) 0
      (rates k (2 * k) k) := by
    norm_num [FiniteLP.Balanced, Feasible, Matrix.mulVec, Matrix.of_apply, dotProduct, rates,
      Fintype.sum_sum_type, Sum.forall, Bool.forall_bool, hk]
    all_goals linarith
  obtain ⟨y, p, q, hy, hp, he⟩ := exists_supported (c := rates 0 5 (-2))
    hfeas ⟨8 * k, fun z hz ↦ profit_upper k hz⟩
  have hsol := (ConstrainedProgram.mem_solutions_iff _).mp hy
  have hupper := profit_upper k (feasible_iff.mp hsol.1)
  have hval : total (rates 0 5 (-2)) (rates k (2 * k) k) = 8 * k := by
    norm_num [total, dotProduct, rates, Fintype.sum_sum_type]
    <;> ring
  have hlower : 8 * k ≤ total (rates 0 5 (-2)) y := by
    rw [← hval]
    exact hsol.2 (feasible_iff.mpr hfeas)
  exact ⟨y, p, q, hy, hp, he, le_antisymm hupper hlower, negative hp⟩

end Loop

end MathEconLibExamples.ActivityNetwork
