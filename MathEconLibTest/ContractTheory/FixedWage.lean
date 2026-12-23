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
# Fixed wage four for square-root utility

Low effort costs zero and high effort costs one. Neither output law is specified.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Decision MathEconLib.ContractTheory.HiddenAction

namespace MathEconLibTest.ContractTheory.FixedWage

variable {X : Type*} [Fintype X] (P : Bool → FinDist X)

private noncomputable def cost (a : Bool) : ℝ := if a then 1 else 0

private theorem reservation : Real.sqrt 4 = 2 + cost false := by
  have h : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2 (by norm_num)
  simp [cost, h]

example :
    EffortIC P Real.sqrt cost (fun _ ↦ 4) false ∧
    agentUtility P Real.sqrt cost (fun _ ↦ 4) false = 2 ∧
    Participates P Real.sqrt cost 2 (fun _ ↦ 4) false ∧
    ∀ t : X → ℝ, (∀ x, 0 ≤ t x) → EffortIC P Real.sqrt cost t false →
      Participates P Real.sqrt cost 2 t false → 4 ≤ (P false).expect t := by
  have hcost : ∀ a, cost false ≤ cost a := by
    intro a
    cases a <;> norm_num [cost]
  simpa only [Set.mem_Ici, FinDist.expect_const] using
    fixedWage_minimizes P hcost (convex_Ici (0 : ℝ))
      (lotteryRiskAverse_of_concaveOn Real.strictConcaveOn_sqrt.concaveOn)
      Real.strictMonoOn_sqrt (b := 4) (outside := 2) (by norm_num) reservation

example : agentUtility P Real.sqrt cost (fun _ ↦ 4) true <
    agentUtility P Real.sqrt cost (fun _ ↦ 4) false := by
  rw [agentUtility_const, agentUtility_const, sub_lt_sub_iff_left]
  norm_num [cost]

example (t : X → ℝ) (ht : ∀ x, 0 < (P false).pmf x → 0 ≤ t x)
    (hp : Participates P Real.sqrt cost 2 t false) : 4 ≤ (P false).expect t :=
  hp.le_expect_wage (convex_Ici (0 : ℝ))
    (lotteryRiskAverse_of_concaveOn Real.strictConcaveOn_sqrt.concaveOn)
    Real.strictMonoOn_sqrt (by norm_num) reservation ht

example (a : Bool) : EffortIC P Real.sqrt (fun _ ↦ 0) (fun _ ↦ 4) a :=
  effortIC_const_iff.mpr fun _ ↦ le_rfl

-- Even a binding contract costs strictly more if the Jensen inequality is strict.
example (t : X → ℝ) (ht : ∀ x, 0 < (P false).pmf x → 0 ≤ t x)
    (hp : Participates P Real.sqrt cost 2 t false)
    (hj : (P false).expect (Real.sqrt ∘ t) < Real.sqrt ((P false).expect t)) :
    4 < (P false).expect t := by
  have hr := lotteryRiskAverse_of_concaveOn Real.strictConcaveOn_sqrt.concaveOn
  have hI : Convex ℝ (Set.Ici (0 : ℝ)) := convex_Ici _
  have hb : (4 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
  refine lt_of_le_of_ne (hp.le_expect_wage hI hr Real.strictMonoOn_sqrt hb reservation ht) ?_
  intro h
  exact hj.ne ((hp.expect_wage_eq_iff hI hr Real.strictMonoOn_sqrt hb reservation ht).mp h.symm).2

universe uA uX

example : ∀ {A : Type uA} {X : Type uX} [Fintype X]
    {P : A → FinDist X} {u : ℝ → ℝ} {c : A → ℝ} {a : A} {b outside : ℝ} {I : Set ℝ}
    {t : X → ℝ},
    Participates P u c outside t a → Convex ℝ I → LotteryRiskAverse u I → StrictMonoOn u I →
    b ∈ I → u b = outside + c a → (∀ x, 0 < (P a).pmf x → t x ∈ I) →
    ((P a).expect t = b ↔
      agentUtility P u c t a = outside ∧ (P a).expect (u ∘ t) = u ((P a).expect t)) :=
  @Participates.expect_wage_eq_iff.{uA, uX}

private noncomputable def fair (_ : Bool) : FinDist Bool := FinDist.uniform

private noncomputable def lottery (x : Bool) : ℝ := if x then 16 else 0

-- The worker gets exactly the outside utility. All four extra wage units pay for risk.
example :
    agentUtility fair Real.sqrt cost lottery false = 2 ∧
    Participates fair Real.sqrt cost 2 lottery false ∧
    (fair false).expect lottery = 8 ∧
    (fair false).expect (Real.sqrt ∘ lottery) < Real.sqrt ((fair false).expect lottery) ∧
    IsCertaintyEquivalent Real.sqrt (Set.Ici 0) (fair false) lottery 4 ∧
    IsRiskPremium Real.sqrt (Set.Ici 0) (fair false) lottery 4 := by
  have h16 : Real.sqrt 16 = 4 :=
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2 (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by simpa [cost] using reservation
  have hpay : (fair false).expect lottery = 8 := by
    norm_num [fair, lottery, FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf]
  have hu : (fair false).expect (Real.sqrt ∘ lottery) = 2 := by
    norm_num [fair, lottery, FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf, h16]
  have hbind : agentUtility fair Real.sqrt cost lottery false = 2 := by
    rw [agentUtility, hu]
    norm_num [cost]
  have hce : IsCertaintyEquivalent Real.sqrt (Set.Ici 0) (fair false) lottery 4 :=
    ⟨by norm_num, h4.trans hu.symm⟩
  refine ⟨hbind, hbind.ge, hpay, ?_, hce, ?_⟩
  · rw [hu, hpay, ← h4]
    exact Real.strictMonoOn_sqrt (by norm_num) (by norm_num) (by norm_num)
  · have hp := hce.isRiskPremium
    rw [hpay, show (8 : ℝ) - 4 = 4 by norm_num] at hp
    exact hp

end MathEconLibTest.ContractTheory.FixedWage
