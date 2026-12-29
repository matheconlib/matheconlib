/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module
public import MathEconLibExamples.Trade.Resistance
public import MathEconLib.ForMathlib.Schauder
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Scaling a positive trade kernel

Scale the columns to expenditures, then the rows to incomes. Normalizing the new
row factors gives a continuous self-map of the simplex. At a Schauder fixed point
the equality of world income and expenditure forces the normalizing factor to one.
-/
@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Trade
open scoped BigOperators
/-- A strictly positive rectangular kernel admits every pair of positive balanced margins. -/
theorem exists_gravity_margins {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] {Y : I → ℝ} {E : J → ℝ} {K : I → J → ℝ}
    (hy : ∀ i, 0 < Y i) (he : ∀ j, 0 < E j) (hk : ∀ i j, 0 < K i j)
    (hbal : (∑ i, Y i) = ∑ j, E j) : ∃ X, Gravity X K ∧ Margins X Y E := by
  classical
  let S : Set (I → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
  let a (u : S) (j : J) := ∑ i, u.val i * K i j
  have ha (u : S) (j : J) : 0 < a u j := by
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => u.property.1 i)).mp
      (show 0 < ∑ i, u.val i by rw [u.property.2]; norm_num)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (u.property.1 i) (hk i j).le)
      ⟨i, Finset.mem_univ i, mul_pos hi (hk i j)⟩
  let v (u : S) (j : J) := E j / a u j
  have hv (u : S) (j : J) : 0 < v u j := div_pos (he j) (ha u j)
  let b (u : S) (i : I) := ∑ j, v u j * K i j
  have hb (u : S) (i : I) : 0 < b u i :=
    Finset.sum_pos (fun j _ => mul_pos (hv u j) (hk i j)) Finset.univ_nonempty
  let w (u : S) (i : I) := Y i / b u i
  have hw (u : S) (i : I) : 0 < w u i := div_pos (hy i) (hb u i)
  let c (u : S) := ∑ i, w u i
  have hc (u : S) : 0 < c u :=
    Finset.sum_pos (fun i _ => hw u i) Finset.univ_nonempty
  let f : S → S := fun u => ⟨fun i => w u i / c u,
    fun i => (div_pos (hw u i) (hc u)).le,
    by rw [← Finset.sum_div]; exact div_self (hc u).ne'⟩
  have ca (j : J) : Continuous (fun u : S => a u j) := by
    exact continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul_const _)
  have cv (j : J) : Continuous (fun u : S => v u j) :=
    continuous_const.div (ca j) (fun u => (ha u j).ne')
  have cb (i : I) : Continuous (fun u : S => b u i) :=
    continuous_finsetSum _ (fun j _ => (cv j).mul_const _)
  have cw (i : I) : Continuous (fun u : S => w u i) :=
    continuous_const.div (cb i) (fun u => (hb u i).ne')
  have cc : Continuous c := continuous_finsetSum _ (fun i _ => cw i)
  have cf : Continuous f :=
    (continuous_pi (fun i => (cw i).div cc (fun u => (hc u).ne'))).subtype_mk _
  have sn : S.Nonempty := by
    refine ⟨Pi.single (Classical.arbitrary I) 1, ?_, ?_⟩
    · intro i
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    · simp
  have sc : IsCompact S := by
    apply (isCompact_Icc : IsCompact (Set.Icc (0 : I → ℝ) 1)).of_isClosed_subset
    · have hnonneg : IsClosed {x : I → ℝ | ∀ i, 0 ≤ x i} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
      exact hnonneg.inter
        (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
    · intro x hx
      exact ⟨hx.1, fun i => by
        have h := Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
        simpa only [hx.2, Pi.one_apply] using h⟩
  have sx : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    constructor
    · intro i
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · change (∑ i, (a * x i + b * y i)) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
      simpa using hab
  obtain ⟨u, hu⟩ := cf.exists_fixedPt_of_isConvex_isCompact sc sx sn
  have hfix (i : I) : w u i / c u = u.val i := congrArg (fun z : S => z.val i) hu
  have up (i : I) : 0 < u.val i := (hfix i) ▸ div_pos (hw u i) (hc u)
  have row (i : I) : (∑ j, u.val i * v u j * K i j) = Y i / c u := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    change u.val i * b u i = Y i / c u
    rw [← hfix i]
    dsimp only [w]
    field_simp [(hb u i).ne', (hc u).ne']
  have col (j : J) : (∑ i, u.val i * v u j * K i j) = E j := by
    calc
      _ = (∑ i, u.val i * K i j) * v u j := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intros
        ring
      _ = E j := by change a u j * (E j / a u j) = E j; field_simp [(ha u j).ne']
  have total : (∑ i, Y i) / c u = ∑ j, E j := by
    rw [Finset.sum_div]
    simp_rw [← row]
    rw [Finset.sum_comm]
    simp_rw [col]
  have yt : 0 < ∑ i, Y i := Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty
  have ceq : c u = 1 := by
    rw [← hbal, div_eq_iff (hc u).ne'] at total
    nlinarith
  refine ⟨fun i j => u.val i * v u j * K i j, ⟨u.val, v u, up, hv u, fun _ _ => rfl⟩, ?_⟩
  exact ⟨fun i => by simpa [ceq] using row i, col⟩
end MathEconLib.Examples.Trade
