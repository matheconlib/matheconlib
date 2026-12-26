/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.Choice.RationalInattention.ActionElimination
import Mathlib.Tactic.NormNum

/-!
# Joint deletion and a binding but unused action

Two interchangeable actions can each be dropped. Keeping only the worse
outside option cannot attain the optimum. A separate example shows that
a binding entry inequality need not permit positive use.
-/

noncomputable section
open MathEconLib.Probability MathEconLib.Choice.RI

namespace MathEconLibTest.ActionElimination

private def prior : FinDist Bool :=
  ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, by rw [Fintype.sum_bool]; norm_num⟩

private def products (_ : Bool) : Option Bool → ℝ
  | none => Real.log (1 / 2)
  | some _ => 0

private lemma twins (i : Bool) : Certified prior products (FinDist.pure (some i)) := by
  intro j
  have h (s : Bool) : partition (FinDist.pure (some i)) (products s) = 1 := by
    simp [partition, products]
  simp only [score, h, div_one]
  cases j <;> norm_num [products, FinDist.expect_const, Real.exp_log]

example (i : Bool) : SafeMenu prior products {j | j ≠ some i} := by
  refine (safeMenu_iff (twins (!i)) _).mpr ⟨FinDist.pure (some (!i)), ?_, rfl⟩
  intro j hj
  have e : j = some i := by_contra hj
  cases i <;> simp [e]

example : ¬ SafeMenu prior products {none} := by
  rintro ⟨p, hp, hr⟩
  have hz : (prior.finMixture p).pmf none = 0 :=
    optimal_zero_of_score_lt (twins true) (by
      have h (s : Bool) : partition (FinDist.pure (some true)) (products s) = 1 := by
        simp [partition, products]
      simp only [score, h, div_one]
      norm_num [products, FinDist.expect_const, Real.exp_log]) hp
  obtain ⟨j, hj⟩ := (prior.finMixture p).exists_pmf_pos
  cases j with
  | none => exact hj.ne' hz
  | some i =>
    apply hj.ne'
    rw [FinDist.finMixture_pmf]
    exact Finset.sum_eq_zero fun s _ ↦ by rw [hr s (some i) (by simp), mul_zero]

private def entry (s j : Bool) : ℝ :=
  if j then Real.log (if s then 3 / 2 else 1 / 2) else 0

private lemma binding (j : Bool) : score prior entry (FinDist.pure false) j = 1 := by
  have h (s : Bool) : partition (FinDist.pure false) (entry s) = 1 := by
    simp [partition, entry]
  simp only [score, h, FinDist.expect_eq_sum, Fintype.sum_bool, prior, FinDist.pmf,
    smul_eq_mul]
  cases j <;> norm_num [entry, Real.exp_log]

example : ∀ p, Optimal prior entry p → (prior.finMixture p).pmf true = 0 := by
  have hm : Certified prior entry (FinDist.pure false) := fun j ↦ (binding j).le
  rw [always_unused_iff hm]
  rintro ⟨n, hn, hp⟩
  have he := (certified_iff_partition_eq prior entry _ n hm).mp
    ((certified_iff_column_mean hm n).mpr hn) true (by change (0 : ℝ) < 1 / 2; norm_num)
  have hs := n.sum_one
  rw [Fintype.sum_bool] at hs
  norm_num [partition, entry, FinDist.pure_pmf, Real.exp_log] at he
  change 0 < n true at hp
  change n true + n false = 1 at hs
  linarith

end MathEconLibTest.ActionElimination
