/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.NormNum

/-!
# A contract with all three costs positive

Fair output and signal coins give wages (0, 4) and (4, 16). Square-root utility gives
row certainty equivalents 1 and 9 and an overall certainty equivalent of 4.
At reservation wage 1 the excess wage bill is 1 + 1 + 3.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Decision MathEconLib.ContractTheory.HiddenAction

namespace MathEconLibTest.ContractTheory.WageDecomposition

universe uA uX uY

example : ∀ {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    {P : A → FinDist X} {Q : X → FinDist Y} {u : ℝ → ℝ} {I : Set ℝ}
    {c : A → ℝ} {a : A} {outside b : ℝ} {w : X × Y → ℝ}
    (_hp : Participates (jointSignal P Q) u c outside w a)
    (_hI : Convex ℝ I) (_hu : ContinuousOn u I) (_hr : LotteryRiskAverse u I)
    (_hm : StrictMonoOn u I) (_hb : b ∈ I) (_he : u b = outside + c a)
    (_hw : ∀ x y, 0 < (Q x).pmf y → w (x, y) ∈ I),
    ∃ (t : X → ℝ) (z : ℝ),
      (∀ x, IsCertaintyEquivalent u I (Q x) (w ∘ Prod.mk x) (t x)) ∧
      agentUtility P u c t = agentUtility (jointSignal P Q) u c w ∧
      IsCertaintyEquivalent u I (P a) t z ∧
      b ≤ z ∧ z ≤ (P a).expect t ∧ (P a).expect t ≤ (jointSignal P Q a).expect w ∧
      (jointSignal P Q a).expect w - b =
        (P a).expect (fun x ↦ (Q x).expect (w ∘ Prod.mk x) - t x) +
          ((P a).expect t - z) + (z - b) :=
  @Participates.exists_wage_decomposition.{uA, uX, uY}

example : ∀ {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    {P : A → FinDist X} {Q : X → FinDist Y} {u : ℝ → ℝ} {I : Set ℝ}
    {c : A → ℝ} {a : A} {outside b : ℝ} {w : X × Y → ℝ}
    (_hp : Participates (jointSignal P Q) u c outside w a)
    (_hI : Convex ℝ I) (_hr : LotteryRiskAverse u I) (_hm : StrictMonoOn u I)
    (_hb : b ∈ I) (_he : u b = outside + c a)
    (_hw : ∀ x y, 0 < (Q x).pmf y → w (x, y) ∈ I)
    {t : X → ℝ} (_ht : ∀ x, IsCertaintyEquivalent u I (Q x) (w ∘ Prod.mk x) (t x)),
    (jointSignal P Q a).expect w = b ↔
      (agentUtility P u c t a = outside ∧ (P a).expect (u ∘ t) = u ((P a).expect t)) ∧
      ∀ x, 0 < (P a).pmf x → t x = (Q x).expect (w ∘ Prod.mk x) :=
  @Participates.joint_wage_eq_iff.{uA, uX, uY}

private noncomputable def output (_ : Unit) : FinDist Bool := FinDist.uniform
private noncomputable def signal (_ : Bool) : FinDist Bool := FinDist.uniform
private noncomputable def wage (p : Bool × Bool) : ℝ :=
  if p.1 then (if p.2 then 16 else 4) else (if p.2 then 4 else 0)
private noncomputable def insured (x : Bool) : ℝ := if x then 9 else 1

private theorem rows (x : Bool) :
    IsCertaintyEquivalent Real.sqrt (Set.Ici 0) (signal x) (wage ∘ Prod.mk x) (insured x) := by
  have h4 : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2
    (by norm_num)
  have h9 : Real.sqrt 9 = 3 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2
    (by norm_num)
  have h16 : Real.sqrt 16 = 4 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2
    (by norm_num)
  cases x <;> norm_num [IsCertaintyEquivalent, signal, wage, insured, FinDist.expect_eq_sum,
    Fintype.sum_bool, FinDist.uniform_pmf, h4, h9, h16]

example :
    (jointSignal output signal ()).expect wage - (output ()).expect insured = 1 ∧
    (output ()).expect insured - 4 = 1 ∧ (4 : ℝ) - 1 = 3 ∧
    IsCertaintyEquivalent Real.sqrt (Set.Ici 0) (output ()) insured 4 := by
  have h4 : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2
    (by norm_num)
  have h9 : Real.sqrt 9 = 3 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2
    (by norm_num)
  rw [expect_jointSignal]
  norm_num [IsCertaintyEquivalent, output, signal, wage, insured, FinDist.expect_eq_sum,
    Fintype.sum_bool, FinDist.uniform_pmf, h4, h9]

example (hp : Participates (jointSignal output signal) Real.sqrt (fun _ ↦ 0) 1 wage ()) :
    (jointSignal output signal ()).expect wage ≠ 1 := by
  have hw : ∀ x y, 0 < (signal x).pmf y → wage (x, y) ∈ Set.Ici (0 : ℝ) := by
    intro x y _
    cases x <;> cases y <;> norm_num [wage]
  intro h
  have heq := (hp.joint_wage_eq_iff (convex_Ici (0 : ℝ))
    (lotteryRiskAverse_of_concaveOn Real.strictConcaveOn_sqrt.concaveOn)
    Real.strictMonoOn_sqrt (b := 1) (by norm_num) (by norm_num) hw (t := insured) rows).mp h
  have hrow := heq.2 false (by norm_num [output, FinDist.uniform_pmf])
  norm_num [insured, signal, wage, FinDist.expect_eq_sum, Fintype.sum_bool,
    FinDist.uniform_pmf] at hrow

end MathEconLibTest.ContractTheory.WageDecomposition
