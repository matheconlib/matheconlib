/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Regression tests for redundant wage signals

A fair signal pays 1 or 9 at high output and a constant 4 at low output.
Under square-root utility, paying 4 everywhere preserves utility even when effort
switches the entire support. Only high output produces savings.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Decision MathEconLib.ContractTheory.HiddenAction

universe uA uX uY

noncomputable example : ∀ {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y],
    (A → FinDist X) → (X → FinDist Y) → A → FinDist (X × Y) :=
  @jointSignal.{uA, uX, uY}

example : ∀ {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (P : A → FinDist X) (Q : X → FinDist Y) (a : A)
    (w : X × Y → ℝ),
    (jointSignal P Q a).expect w = (P a).expect (fun x ↦ (Q x).expect (w ∘ Prod.mk x)) :=
  @expect_jointSignal.{uA, uX, uY}

example : ∀ {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (P : A → FinDist X) (Q : X → FinDist Y)
    {u : ℝ → ℝ} {I : Set ℝ} {w : X × Y → ℝ} {t : X → ℝ} (c : A → ℝ),
    (∀ x, IsCertaintyEquivalent u I (Q x) (w ∘ Prod.mk x) (t x)) →
    agentUtility P u c t = agentUtility (jointSignal P Q) u c w :=
  @agentUtility_jointSignal.{uA, uX, uY}

example : ∀ {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (P : A → FinDist X) (Q : X → FinDist Y) (a : A)
    (w : X × Y → ℝ) (t : X → ℝ),
    (jointSignal P Q a).expect w - (P a).expect t =
      (P a).expect (fun x ↦ (Q x).expect (w ∘ Prod.mk x) - t x) :=
  @jointSignal_savings.{uA, uX, uY}

example : ∀ {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (P : A → FinDist X) (Q : X → FinDist Y)
    {w : X × Y → ℝ} {t : X → ℝ} (a : A),
    (∀ x, t x ≤ (Q x).expect (w ∘ Prod.mk x)) →
    ((P a).expect t < (jointSignal P Q a).expect w ↔
      ∃ x, 0 < (P a).pmf x ∧ t x < (Q x).expect (w ∘ Prod.mk x)) :=
  @jointSignal_strict_savings_iff.{uA, uX, uY}

example : ∀ {A : Type uA} {X : Type uX} {Y : Type uY} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (P : A → FinDist X) (Q : X → FinDist Y)
    {u : ℝ → ℝ} {I : Set ℝ} {w : X × Y → ℝ} (c : A → ℝ),
    Convex ℝ I → ContinuousOn u I → LotteryRiskAverse u I → StrictMonoOn u I →
    (∀ x y, 0 < (Q x).pmf y → w (x, y) ∈ I) →
    ∃ t : X → ℝ, (∀ x, IsCertaintyEquivalent u I (Q x) (w ∘ Prod.mk x) (t x)) ∧
      (∀ x, t x ≤ (Q x).expect (w ∘ Prod.mk x)) ∧
      ∀ a, (EffortIC P u c t a ↔ EffortIC (jointSignal P Q) u c w a) ∧
        (∀ outside, Participates P u c outside t a ↔
          Participates (jointSignal P Q) u c outside w a) ∧
        (P a).expect t ≤ (jointSignal P Q a).expect w :=
  @exists_redundantSignal_replacement.{uA, uX, uY}

namespace RedundantSignalTest

private noncomputable def output (a : Bool) : FinDist Bool := FinDist.pure a

private noncomputable def signal (_ : Bool) : FinDist Bool := FinDist.uniform

private noncomputable def wage (z : Bool × Bool) : ℝ :=
  if z.1 then (if z.2 then 9 else 1) else 4

private theorem rows (x : Bool) :
    IsCertaintyEquivalent Real.sqrt (Set.Ici 0) (signal x) (wage ∘ Prod.mk x) 4 := by
  have h4 : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2
    (by norm_num)
  have h9 : Real.sqrt 9 = 3 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2
    (by norm_num)
  cases x <;> norm_num [IsCertaintyEquivalent, signal, wage, FinDist.expect_eq_sum,
    Fintype.sum_bool, FinDist.uniform_pmf, h4, h9]

example (c : Bool → ℝ) :
    agentUtility output Real.sqrt c (fun _ ↦ 4) =
      agentUtility (jointSignal output signal) Real.sqrt c wage :=
  agentUtility_jointSignal output signal c (t := fun _ ↦ 4) rows

example (a : Bool) :
    (jointSignal output signal a).expect wage - (output a).expect (fun _ ↦ (4 : ℝ)) =
      if a then 1 else 0 := by
  rw [jointSignal_savings, output, FinDist.expect_pure]
  cases a <;> norm_num [signal, wage, FinDist.expect_eq_sum, Fintype.sum_bool,
    FinDist.uniform_pmf]

private theorem rowWage (x : Bool) :
    (signal x).expect (wage ∘ Prod.mk x) = if x then 5 else 4 := by
  cases x <;> norm_num [signal, wage, FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf]

private theorem hle (x : Bool) : (4 : ℝ) ≤ (signal x).expect (wage ∘ Prod.mk x) := by
  rw [rowWage]
  cases x <;> norm_num

example (a : Bool) :
    (output a).expect (fun _ ↦ (4 : ℝ)) < (jointSignal output signal a).expect wage ↔ a = true := by
  rw [jointSignal_strict_savings_iff output signal (w := wage) (t := fun _ ↦ 4) a hle]
  cases a
  · simp only [Bool.false_eq_true, iff_false]
    rintro ⟨x, hx, hp⟩
    cases x
    · norm_num [rowWage] at hp
    · rw [output, FinDist.pure_pmf_of_ne (by decide : false ≠ true)] at hx
      exact (lt_irrefl _ hx).elim
  · constructor
    · intro _
      rfl
    · intro _
      refine ⟨true, ?_, ?_⟩
      · norm_num [output, FinDist.pure_pmf_self]
      · norm_num [rowWage]

/-- With pay 4 both efforts tie. Revenue 10 at one effort does not guarantee profit 6
when the other effort earns only 7. The exact guaranteed profit is 3. -/
example (p : ℝ) :
    GuaranteesProfit output id (fun _ ↦ 0) 4 (fun x ↦ if x then 10 else 7)
      (fun _ ↦ 4) p ↔ p ≤ 3 := by
  have hic (a : Bool) : EffortIC output id (fun _ ↦ 0) (fun _ ↦ 4) a := by
    rw [effortIC_iff]
    intro b
    simp [agentUtility, output, FinDist.expect_pure]
  constructor
  · intro h
    have hp := h.2 false (hic false)
    norm_num [principalPayoff, output, FinDist.expect_pure] at hp
    exact hp
  · intro hp
    refine ⟨⟨false, hic false, ?_⟩, fun a _ ↦ hp.trans ?_⟩
    · norm_num [Participates, agentUtility, output, FinDist.expect_pure]
    · cases a <;> norm_num [principalPayoff, output, FinDist.expect_pure]

section Pins

variable {A X Y : Type*} [Fintype X] [Fintype Y]
variable (P : A → FinDist X) (S : A → FinDist Y) (u : ℝ → ℝ) (c : A → ℝ)
    (outside floor : ℝ) (r t : X → ℝ) (s w : Y → ℝ)

example : GuaranteesProfit P u c outside r t floor ↔
    (∃ a, EffortIC P u c t a ∧ Participates P u c outside t a) ∧
      ∀ a, EffortIC P u c t a → floor ≤ principalPayoff P r t a := Iff.rfl

example (h : GuaranteesProfit P u c outside r t floor)
    (hu : agentUtility S u c w = agentUtility P u c t)
    (hp : ∀ a, principalPayoff P r t a ≤ principalPayoff S s w a) :
    GuaranteesProfit S u c outside s w floor :=
  GuaranteesProfit.transfer h hu hp

example [DecidableEq X] [DecidableEq Y] (Q : X → FinDist Y) (R : X × Y → ℝ)
    {I : Set ℝ} (hI : Convex ℝ I) (hu : ContinuousOn u I) (hr : LotteryRiskAverse u I)
    (hm : StrictMonoOn u I) :
    (∃ z : X × Y → ℝ, (∀ x y, 0 < (Q x).pmf y → z (x, y) ∈ I) ∧
      GuaranteesProfit (jointSignal P Q) u c outside R z floor) ↔
    ∃ v : X → ℝ, (∀ x, v x ∈ I) ∧
      GuaranteesProfit P u c outside (fun x ↦ (Q x).expect (R ∘ Prod.mk x)) v floor :=
  exists_guaranteesProfit_jointSignal_iff P Q R c outside floor hI hu hr hm

end Pins

private noncomputable def revenue (z : Bool × Bool) : ℝ :=
  if z.1 then (if z.2 then 12 else 8) else (if z.2 then 8 else 6)

private theorem means (x : Bool) :
    (signal x).expect (revenue ∘ Prod.mk x) = if x then 10 else 7 := by
  cases x <;> norm_num [signal, revenue, FinDist.expect_eq_sum, Fintype.sum_bool,
    FinDist.uniform_pmf]

private theorem jointProfit (a : Bool) :
    principalPayoff (jointSignal output signal) revenue wage a = if a then 5 else 3 := by
  rw [principalPayoff, FinDist.expect_sub, expect_jointSignal, expect_jointSignal,
    output, FinDist.expect_pure, FinDist.expect_pure, means, rowWage]
  cases a <;> norm_num

private theorem tied (a : Bool) :
    agentUtility (jointSignal output signal) Real.sqrt (fun _ ↦ 0) wage a = 2 := by
  have h4 : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2 (by norm_num)
  rw [← agentUtility_jointSignal output signal (fun _ ↦ 0) (t := fun _ ↦ 4) rows]
  simp [agentUtility, output, FinDist.expect_pure, h4]

private theorem exactFloor (p : ℝ) :
    GuaranteesProfit (jointSignal output signal) Real.sqrt (fun _ ↦ 0) 2 revenue wage p ↔
      p ≤ 3 := by
  have hic (a : Bool) : EffortIC (jointSignal output signal) Real.sqrt (fun _ ↦ 0) wage a := by
    rw [effortIC_iff]
    intro b
    rw [tied, tied]
  constructor
  · intro h
    simpa only [jointProfit, Bool.false_eq_true, ite_false] using h.2 false (hic false)
  · intro hp
    refine ⟨⟨false, hic false, ?_⟩, fun a _ ↦ hp.trans ?_⟩
    · exact (tied false).ge
    · rw [jointProfit]
      cases a <;> norm_num

/-- Conditional on acceptance, the joint schedule guarantees three under either tie choice.
Apply the public equivalence to obtain an output-only witness at that same floor. -/
example : ∃ t : Bool → ℝ, (∀ x, t x ∈ Set.Ici (0 : ℝ)) ∧
    GuaranteesProfit output Real.sqrt (fun _ ↦ 0) 2 (fun x ↦ if x then 10 else 7) t 3 := by
  have h := (exists_guaranteesProfit_jointSignal_iff output signal revenue (fun _ ↦ 0) 2 3
    (convex_Ici (0 : ℝ)) Real.continuous_sqrt.continuousOn
    (lotteryRiskAverse_of_concaveOn Real.strictConcaveOn_sqrt.concaveOn)
    Real.strictMonoOn_sqrt).mp
  have hw : ∀ x y, 0 < (signal x).pmf y → wage (x, y) ∈ Set.Ici (0 : ℝ) := by
    intro x y _
    cases x <;> cases y <;> norm_num [wage]
  simpa only [means] using h ⟨wage, hw, (exactFloor 3).mpr le_rfl⟩

end RedundantSignalTest
