/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib
import MathEconLibExamples.CausalInference.Encouragement

/-!
# Compliance restrictions: compatibility and boundary cases

Pin the definitions, check the bridge to the no-defiers assumption, and separate restrictions that
are easy to confuse. Most cases use a single instrument contrast, `false` to `true`, and describe
each type by its move, such as `0 → 1`.
-/

set_option linter.privateModule false

open MathEconLib.CausalInference MathEconLib.Probability
open PotentialResponse

namespace ComplianceTest

/-! ## Definitions -/

section API

variable {Z Ω T C ι : Type*} (D : PotentialResponse Z Ω T) (S : Set Ω) (E : Z → Z → Prop)
  (A : ι → Set T)

example (B : Set T) (z z' : Z) :
    NoExit D S B z z' = ∀ ω ∈ S, D z ω ∈ B → D z' ω ∈ B := rfl

example : EventwiseMonotone D S E A =
    ∀ ⦃z z'⦄, E z z' → ∀ i, NoExit D S (A i) z z' ∨ NoExit D S (A i) z' z := rfl

example : UniformlyMonotone D S E A =
    ∀ ⦃z z'⦄, E z z' → (∀ i, NoExit D S (A i) z z') ∨ ∀ i, NoExit D S (A i) z' z := rfl

/-- Monotonicity over the cells of a partition is unordered monotonicity of the coarsened
treatment. -/
example (q : T → C) :
    EventwiseMonotone D S E (fun c ↦ q ⁻¹' {c}) ↔
      EventwiseMonotone (fun z ω ↦ q (D z ω)) S E fun c ↦ {c} :=
  eventwiseMonotone_preimage_iff q _

/-- The no-defiers assumption, required at states of positive probability. -/
example [Fintype Ω] (μ : FinDist Ω) (D : PotentialResponse Bool Ω Bool) :
    NoExit D {ω | 0 < μ ω} {true} false true ↔
      ∀ ω, 0 < μ ω → D false ω = true → D true ω = true :=
  Iff.rfl

end API

/-- The two-regime response in which type `ω` moves from `a ω` to `b ω`. -/
private def move {Ω T : Type*} (a b : Ω → T) : PotentialResponse Bool Ω T :=
  fun z ω ↦ if z then b ω else a ω

/-- The single contrast from `false` to `true`. -/
private def switchOn (z z' : Bool) : Prop := z = false ∧ z' = true

private theorem eventwise_move {Ω T ι : Type*} {a b : Ω → T} {A : ι → Set T} :
    EventwiseMonotone (move a b) Set.univ switchOn A ↔
      ∀ i, (∀ ω, a ω ∈ A i → b ω ∈ A i) ∨ ∀ ω, b ω ∈ A i → a ω ∈ A i := by
  simp [EventwiseMonotone, NoExit, switchOn, move]

private theorem uniform_move {Ω T : Type*} [Preorder T] {a b : Ω → T} :
    UniformlyMonotone (move a b) Set.univ switchOn Set.Ici ↔
      (∀ ω, a ω ≤ b ω) ∨ ∀ ω, b ω ≤ a ω := by
  simp [uniformlyMonotone_Ici_iff, switchOn, move]

/-! ## Eventwise and uniform threshold monotonicity differ

With moves `0 → 1` and `3 → 2` in the reals, every threshold has a common direction, but one dose
rises and the other falls. -/

example : EventwiseMonotone (move ![(0 : ℝ), 3] ![1, 2]) Set.univ switchOn Set.Ici := by
  rw [eventwise_move]
  intro t
  simp only [Fin.forall_fin_two, Set.mem_Ici, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases le_or_gt t 1 with h | h
  · exact .inl ⟨fun _ ↦ h, fun _ ↦ by linarith⟩
  · exact .inr ⟨fun h' ↦ by linarith, fun _ ↦ by linarith⟩

example : ¬ UniformlyMonotone (move ![(0 : ℝ), 3] ![1, 2]) Set.univ switchOn Set.Ici := by
  rw [uniform_move]
  norm_num [Fin.forall_fin_two]

/-! ## Coarsening neither preserves nor reflects monotonicity -/

/-- Moves `0 → 1` and `2 → 3` satisfy unordered monotonicity. -/
example : EventwiseMonotone (move ![(0 : Fin 4), 2] ![1, 3]) Set.univ switchOn fun t ↦ {t} := by
  rw [eventwise_move]
  simp only [Set.mem_singleton_iff]
  decide

/-- Merging `1` and `2` breaks it: one type enters the merged category and the other leaves. -/
example : ¬ EventwiseMonotone (move ![(0 : Fin 4), 2] ![1, 3]) Set.univ switchOn
    fun c ↦ ![(0 : Fin 3), 1, 1, 2] ⁻¹' {c} := by
  rw [eventwise_move]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  decide

/-- Moves `0 → 1` and `1 → 0` violate unordered monotonicity. -/
example : ¬ EventwiseMonotone (move ![(0 : Fin 2), 1] ![1, 0]) Set.univ switchOn fun t ↦ {t} := by
  rw [eventwise_move]
  simp only [Set.mem_singleton_iff]
  decide

/-- Merging the two treatments hides the violation. -/
example : EventwiseMonotone (move ![(0 : Fin 2), 1] ![1, 0]) Set.univ switchOn
    fun c : Unit ↦ (fun _ ↦ ()) ⁻¹' {c} := by
  simp [eventwise_move]

/-! ## Ordered monotonicity does not give unordered monotonicity

With moves `0 → 1` and `1 → 2`, both doses rise, but one type enters `{1}` and the other leaves. The
converse fails in `MathEconLib.Examples.CausalInference.Encouragement`. -/

example : UniformlyMonotone (move ![(0 : Fin 3), 1] ![1, 2]) Set.univ switchOn Set.Ici := by
  rw [uniform_move]
  decide

example : ¬ EventwiseMonotone (move ![(0 : Fin 3), 1] ![1, 2]) Set.univ switchOn fun t ↦ {t} := by
  rw [eventwise_move]
  simp only [Set.mem_singleton_iff]
  decide

/-! ## The set of contrasts matters

One type follows the first of two binary instruments and the other follows the second. Changing one
instrument at a time never moves them in opposite directions, which is partial monotonicity.
Changing both can, so the assumption fails over all pairs. With the usual order on each instrument,
raising the instruments never takes anyone out of treatment, which gives vector monotonicity. -/

private def follow : PotentialResponse (Bool × Bool) Bool Bool :=
  fun z first ↦ if first then z.1 else z.2

example : EventwiseMonotone follow Set.univ (fun z z' ↦ z.1 = z'.1 ∨ z.2 = z'.2) fun b ↦ {b} := by
  rw [eventwiseMonotone_singleton_bool_iff]
  simp only [NoExit, Set.mem_univ, Set.mem_singleton_iff, true_imp_iff, follow]
  decide

example : ¬ EventwiseMonotone follow Set.univ (fun _ _ ↦ True) fun b ↦ {b} := by
  rw [eventwiseMonotone_singleton_bool_iff]
  simp only [NoExit, Set.mem_univ, Set.mem_singleton_iff, true_imp_iff, follow]
  decide

example : ∀ ⦃z z' : Bool × Bool⦄, z ≤ z' → NoExit follow Set.univ {true} z z' := by
  simp only [NoExit, Set.mem_univ, Set.mem_singleton_iff, true_imp_iff, follow]
  decide

/-! ## Partial monotonicity does not give vector monotonicity

A single type is treated when exactly one of two binary instruments is on. With one type, every
contrast has a direction. Raising the first instrument brings the type into treatment when the
second is off and out of it when the second is on. No choice of an order on each instrument, fixed
for all contrasts, gives no exit from treatment. The flags `a` and `b` reverse the two orders. -/

private def exclusiveOr : PotentialResponse (Bool × Bool) Unit Bool :=
  fun z _ ↦ xor z.1 z.2

example : EventwiseMonotone exclusiveOr Set.univ (fun z z' ↦ z.1 = z'.1 ∨ z.2 = z'.2)
    fun b ↦ {b} := by
  rw [eventwiseMonotone_singleton_bool_iff]
  simp only [NoExit, Set.mem_univ, Set.mem_singleton_iff, true_imp_iff, exclusiveOr]
  decide

example : ¬ ∃ a b : Bool, ∀ ⦃z z' : Bool × Bool⦄, xor a z.1 ≤ xor a z'.1 → xor b z.2 ≤ xor b z'.2 →
    NoExit exclusiveOr Set.univ {true} z z' := by
  simp only [NoExit, Set.mem_univ, Set.mem_singleton_iff, true_imp_iff, exclusiveOr]
  decide

/-! ## The support of the instruments matters

If the two instruments are never both on, the first instrument has a direction on the support, and
the same type satisfies vector monotonicity there. -/

example : ∀ ⦃z z' : Bool × Bool⦄, z ≠ (true, true) → z' ≠ (true, true) → z ≤ z' →
    NoExit exclusiveOr Set.univ {true} z z' := by
  simp only [NoExit, Set.mem_univ, Set.mem_singleton_iff, true_imp_iff, exclusiveOr]
  decide

/-! ## A reference arm with one treatment

Everyone receives treatment `1` in arm `0`. One type receives `0` in arm `1` and `2` in arm `2`, and
the other receives the reverse. Every event has a direction at contrasts with arm `0`. The direction
is not uniform over thresholds, and contrasts between the other two arms are not restricted. -/

private def reference : PotentialResponse (Fin 3) Bool (Fin 3)
  | 0, _ => 1
  | 1, ω => if ω then 0 else 2
  | 2, ω => if ω then 2 else 0

example {ι : Type*} (A : ι → Set (Fin 3)) :
    EventwiseMonotone reference Set.univ (fun z _ ↦ z = 0) A :=
  eventwiseMonotone_of_forall_eq fun _ _ ↦ rfl

example : ¬ UniformlyMonotone reference Set.univ (fun z _ ↦ z = 0) Set.Ici := by
  rw [uniformlyMonotone_Ici_iff]
  simp only [Set.mem_univ, true_imp_iff]
  decide

example : ¬ EventwiseMonotone reference Set.univ (fun _ _ ↦ True) fun t ↦ {t} := by
  simp only [EventwiseMonotone, NoExit, Set.mem_univ, Set.mem_singleton_iff, true_imp_iff]
  decide

/-! ## Types of probability zero

A defier of probability zero does not violate the restriction on the support. -/

example : NoExit (move id not) {ω | 0 < (FinDist.pure false).pmf ω} {true} false true := by
  simp [NoExit, move]

example : ¬ NoExit (move id not) Set.univ {true} false true := by
  simp [NoExit, move]

/-! ## Offsetting flows

When two equally likely types exchange treatments, the treatment shares do not change, but everyone
switches. Half of the population enters each treatment and half leaves it, so the hidden flows sum
to one. -/

private theorem tv_exchange : ((FinDist.uniform : FinDist Bool).map (move id not false)).tv
    ((FinDist.uniform : FinDist Bool).map (move id not true)) = 0 := by
  have h (z c : Bool) : ((FinDist.uniform : FinDist Bool).map (move id not z)).pmf c = 1 / 2 := by
    rw [FinDist.pmf_eq_coe, FinDist.map_apply]
    simp only [← FinDist.pmf_eq_coe, FinDist.uniform_pmf, Finset.sum_const]
    cases z <;> cases c <;> simp [move, Finset.filter_eq']
  simp only [FinDist.tv, h, sub_self, abs_zero, Finset.sum_const_zero, zero_div]

example : (FinDist.uniform : FinDist Bool).probEvent
    {ω | move id not false ω ≠ move id not true ω} = 1 := by
  simp [FinDist.probEvent, move, ← FinDist.pmf_eq_coe, FinDist.uniform_pmf]

/-! ## Origins and destinations are not determined

With two equally likely types, the moves `0 → 2` and `1 → 3` give the same category laws as `0 → 3`
and `1 → 2`. Both satisfy unordered monotonicity, so all flows into and out of each category agree,
but the types moving from `0` go to different places. -/

example : EventwiseMonotone (move ![(0 : Fin 4), 1] ![2, 3]) Set.univ switchOn fun t ↦ {t} := by
  rw [eventwise_move]
  simp only [Set.mem_singleton_iff]
  decide

example : EventwiseMonotone (move ![(0 : Fin 4), 1] ![3, 2]) Set.univ switchOn fun t ↦ {t} := by
  rw [eventwise_move]
  simp only [Set.mem_singleton_iff]
  decide

example : (FinDist.uniform : FinDist (Fin 2)).map ![(2 : Fin 4), 3] =
    (FinDist.uniform : FinDist (Fin 2)).map ![3, 2] := by
  refine FinDist.ext _ _ fun t ↦ ?_
  rw [FinDist.map_pmf_eq_probEvent, FinDist.map_pmf_eq_probEvent]
  simp only [FinDist.probEvent_eq_sum_ite, Fin.sum_univ_two, ← FinDist.pmf_eq_coe,
    FinDist.uniform_pmf]
  exact add_comm _ _

example : (FinDist.uniform : FinDist (Fin 2)).probEvent
    {ω | ![(0 : Fin 4), 1] ω = 0 ∧ ![(2 : Fin 4), 3] ω = 2} = 1 / 2 := by
  simp [FinDist.probEvent_eq_sum_ite, ← FinDist.pmf_eq_coe, FinDist.uniform_pmf]

example : (FinDist.uniform : FinDist (Fin 2)).probEvent
    {ω | ![(0 : Fin 4), 1] ω = 0 ∧ ![(3 : Fin 4), 2] ω = 2} = 0 := by
  simp [FinDist.probEvent_eq_sum_ite, ← FinDist.pmf_eq_coe, FinDist.uniform_pmf]

/-! ## Partly offsetting flows

Four equally likely types move `0 → 1`, `1 → 0`, `0 → 1`, and `2 → 2`. Three quarters of the
population switches, and the total variation distance between the shares is one quarter. The other
half is the total of the hidden flows. It is also the total error from reading outflows off the
shares: the outflow from `0` is `1/2` and its share falls by `1/4`, and the outflow from `1` is
`1/4` although its share rises. -/

private def mixed : PotentialResponse Bool (Fin 4) (Fin 3) :=
  move ![0, 1, 0, 2] ![1, 0, 1, 2]

private theorem switch_mixed : (FinDist.uniform : FinDist (Fin 4)).probEvent
    {ω | mixed false ω ≠ mixed true ω} = 3 / 4 := by
  norm_num [FinDist.probEvent_eq_sum_ite, Fin.sum_univ_four, mixed, move]

private theorem tv_mixed : ((FinDist.uniform : FinDist (Fin 4)).map (mixed false)).tv
    ((FinDist.uniform : FinDist (Fin 4)).map (mixed true)) = 1 / 4 := by
  simp only [FinDist.tv, FinDist.map_pmf_eq_probEvent]
  norm_num [FinDist.probEvent_eq_sum_ite, Fin.sum_univ_four, Fin.sum_univ_three, mixed, move,
    abs_of_nonneg, abs_of_neg]

example : ∑ c, min
    ((FinDist.uniform : FinDist (Fin 4)).probEvent {ω | mixed false ω ≠ c ∧ mixed true ω = c})
    ((FinDist.uniform : FinDist (Fin 4)).probEvent {ω | mixed false ω = c ∧ mixed true ω ≠ c}) =
      1 / 2 := by
  rw [← FinDist.probEvent_ne_sub_tv_map, switch_mixed, tv_mixed]
  norm_num

example : ∑ c, |(FinDist.uniform : FinDist (Fin 4)).probEvent
      {ω | mixed false ω = c ∧ mixed true ω ≠ c} -
        max (((FinDist.uniform : FinDist (Fin 4)).map (mixed false)).pmf c -
          ((FinDist.uniform : FinDist (Fin 4)).map (mixed true)).pmf c) 0| = 1 / 2 := by
  refine (sum_abs_outflow_sub_max _ mixed id false true).trans ?_
  exact (congrArg₂ (· - ·) switch_mixed tv_mixed).trans (by norm_num)

/-- The outflow from `0`, computed directly. -/
example : (FinDist.uniform : FinDist (Fin 4)).probEvent
    {ω | mixed false ω = 0 ∧ mixed true ω ≠ 0} = 1 / 2 := by
  norm_num [FinDist.probEvent_eq_sum_ite, Fin.sum_univ_four, mixed, move]

/-! ## A maximal coupling is another population

The uniform law of two exchanged types has equal treatment shares, and everyone switches. A joint
law with the same shares and no switching exists, but it is not the law of these types. -/

example : ∃ J : FinDist (Bool × Bool),
    J.map Prod.fst = (FinDist.uniform : FinDist Bool).map (move id not false) ∧
    J.map Prod.snd = (FinDist.uniform : FinDist Bool).map (move id not true) ∧
    J.probEvent {x | x.1 ≠ x.2} = 0 := by
  obtain ⟨J, h₁, h₂, -, h⟩ := FinDist.exists_map_fst_map_snd_tv
    ((FinDist.uniform : FinDist Bool).map (move id not false))
    ((FinDist.uniform : FinDist Bool).map (move id not true))
  exact ⟨J, h₁, h₂, h.trans tv_exchange⟩

/-! ## Two thresholds of a real-valued dose

Desired doses are 0, 1, and 3 with equal probability. Raising the guarantee from 0 to 2 makes one
third of the population newly meet the threshold 1 and two thirds newly meet the threshold 2. The
first type newly meets both, so the two flows count it twice. -/

open MathEconLib.Examples.CausalInference.Encouragement in
example : (FinDist.uniform : FinDist (Fin 3)).probEvent
    {ω | dose 0 (![0, 1, 3] ω) ∉ Set.Ici 1 ∧ dose 2 (![0, 1, 3] ω) ∈ Set.Ici 1} = 1 / 3 := by
  rw [probEvent_newly_meet _ _ (by norm_num)]
  norm_num [FinDist.probEvent_eq_sum_ite, Fin.sum_univ_three, dose]

open MathEconLib.Examples.CausalInference.Encouragement in
example : (FinDist.uniform : FinDist (Fin 3)).probEvent
    {ω | dose 0 (![0, 1, 3] ω) ∉ Set.Ici 2 ∧ dose 2 (![0, 1, 3] ω) ∈ Set.Ici 2} = 2 / 3 := by
  rw [probEvent_newly_meet _ _ (by norm_num)]
  norm_num [FinDist.probEvent_eq_sum_ite, Fin.sum_univ_three, dose]

/-! ## Weighted flows

With weight one, the weighted identity is the flow identity. With the treatment effect as the
weight, and nobody leaving treatment, it gives the numerator of the instrumental-variables estimand
of Imbens and Angrist (1994): the change in the mean outcome is the total effect on the types that
enter treatment. -/

section Weighted

variable {Z Ω T : Type*} [Fintype Ω] {μ : FinDist Ω} {z z' : Z}

example {D : PotentialResponse Z Ω T} {A : Set T} [DecidablePred (· ∈ A)]
    (h : NoExit D {ω | 0 < μ.pmf ω} A z z') :
    μ.probEvent {ω | D z ω ∉ A ∧ D z' ω ∈ A} =
      μ.probEvent {ω | D z' ω ∈ A} - μ.probEvent {ω | D z ω ∈ A} := by
  simpa [FinDist.probEvent_eq_sum_ite, FinDist.expect_eq_sum] using h.expect_enter_eq fun _ ↦ 1

example {D : PotentialResponse Z Ω Bool} (Y : PotentialResponse Bool Ω ℝ)
    (h : NoExit D {ω | 0 < μ.pmf ω} {true} z z') :
    μ.expect (Y.comp D z') - μ.expect (Y.comp D z) =
      μ.expect fun ω ↦ if D z ω ∉ ({true} : Set Bool) ∧ D z' ω ∈ ({true} : Set Bool) then
        Y true ω - Y false ω else 0 := by
  rw [h.expect_enter_eq fun ω ↦ Y true ω - Y false ω]
  simp only [FinDist.expect_eq_sum, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  congr 1
  cases h₁ : D z ω <;> cases h₂ : D z' ω <;> simp [h₁, h₂]

end Weighted

/-! A worked case has three equally likely types. The first is always treated and has weight seven.
The other two enter treatment and have weights two and minus five. The treatment share rises, but
the weight on the treated falls by one, which is the total weight of the entrants. -/

private def joining : PotentialResponse Bool (Fin 3) Bool :=
  move ![true, false, false] ![true, true, true]

private theorem joining_noExit :
    NoExit joining {ω | 0 < (FinDist.uniform : FinDist (Fin 3)).pmf ω} {true} false true := by
  simp [NoExit, joining, move, Fin.forall_fin_succ]

/-- The total weight of the entrants. -/
example : (FinDist.uniform : FinDist (Fin 3)).expect (fun ω ↦
    if joining false ω ∉ ({true} : Set Bool) ∧ joining true ω ∈ ({true} : Set Bool) then
      ![(7 : ℝ), 2, -5] ω else 0) = -1 := by
  norm_num [FinDist.expect_eq_sum, Fin.sum_univ_three, joining, move, ← FinDist.pmf_eq_coe,
    FinDist.uniform_pmf]

/-- The change in the weight on the treated, through the identity. -/
example : (FinDist.uniform : FinDist (Fin 3)).expect (fun ω ↦
      if joining true ω ∈ ({true} : Set Bool) then ![(7 : ℝ), 2, -5] ω else 0) -
    (FinDist.uniform : FinDist (Fin 3)).expect (fun ω ↦
      if joining false ω ∈ ({true} : Set Bool) then ![(7 : ℝ), 2, -5] ω else 0) = -1 := by
  rw [← joining_noExit.expect_enter_eq]
  norm_num [FinDist.expect_eq_sum, Fin.sum_univ_three, joining, move, ← FinDist.pmf_eq_coe,
    FinDist.uniform_pmf]

/-- The treatment share rises. -/
example : (FinDist.uniform : FinDist (Fin 3)).probEvent
      {ω | joining false ω ∈ ({true} : Set Bool)} <
    (FinDist.uniform : FinDist (Fin 3)).probEvent
      {ω | joining true ω ∈ ({true} : Set Bool)} := by
  norm_num [FinDist.probEvent_eq_sum_ite, Fin.sum_univ_three, joining, move,
    ← FinDist.pmf_eq_coe, FinDist.uniform_pmf]

/-! ## The shares reveal the direction

Under eventwise monotonicity over all pairs, the treatment shares order the instrument values.
Monotonicity is maintained here, and the shares cannot establish it. When two types exchange
treatments, the shares are equal, but one type leaves. In `mixed` above, the share of `1` rises
strictly, and one type still leaves it. -/

example {Z Ω : Type*} [Fintype Ω] {μ : FinDist Ω} {D : PotentialResponse Z Ω Bool}
    (h : EventwiseMonotone D {ω | 0 < μ.pmf ω} (fun _ _ ↦ True) fun b ↦ {b}) (z z' : Z) :
    NoExit D {ω | 0 < μ.pmf ω} {true} z z' ↔
      μ.probEvent {ω | D z ω ∈ ({true} : Set Bool)} ≤
        μ.probEvent {ω | D z' ω ∈ ({true} : Set Bool)} :=
  noExit_iff_probEvent_le (h trivial true)

example : (FinDist.uniform : FinDist Bool).probEvent
        {ω | move id not false ω ∈ ({true} : Set Bool)} ≤
      (FinDist.uniform : FinDist Bool).probEvent {ω | move id not true ω ∈ ({true} : Set Bool)} ∧
    ¬ NoExit (move id not) {ω | 0 < (FinDist.uniform : FinDist Bool).pmf ω} {true} false true := by
  constructor
  · simp [FinDist.probEvent_eq_sum_ite, move, ← FinDist.pmf_eq_coe, FinDist.uniform_pmf]
  · simp [NoExit, move]

example : (FinDist.uniform : FinDist (Fin 4)).probEvent {ω | mixed false ω ∈ ({1} : Set (Fin 3))} <
      (FinDist.uniform : FinDist (Fin 4)).probEvent {ω | mixed true ω ∈ ({1} : Set (Fin 3))} ∧
    ¬ NoExit mixed {ω | 0 < (FinDist.uniform : FinDist (Fin 4)).pmf ω} {1} false true := by
  constructor
  · norm_num [FinDist.probEvent_eq_sum_ite, Fin.sum_univ_four, mixed, move,
      ← FinDist.pmf_eq_coe, FinDist.uniform_pmf]
  · simp [NoExit, mixed, move, Fin.forall_fin_succ]

/-! In a tie, both directions hold. One type is always treated and one never is, each with
probability one half. A third type leaves treatment but has probability zero. The shares are equal,
and no type of positive probability crosses. -/

private noncomputable def tieLaw : FinDist (Fin 3) :=
  ⟨![1 / 2, 1 / 2, 0], by simp [Fin.forall_fin_succ], by norm_num [Fin.sum_univ_three]⟩

private def tie : PotentialResponse Bool (Fin 3) Bool :=
  move ![true, false, true] ![true, false, false]

private theorem tie_noExit : NoExit tie {ω | 0 < tieLaw.pmf ω} {true} true false := by
  simp [NoExit, tie, move, Fin.forall_fin_succ]

private theorem tie_share : tieLaw.probEvent {ω | tie false ω ∈ ({true} : Set Bool)} =
    tieLaw.probEvent {ω | tie true ω ∈ ({true} : Set Bool)} := by
  have h : tieLaw.pmf 2 = 0 := rfl
  simp [FinDist.probEvent_eq_sum_ite, Fin.sum_univ_three, tie, move, ← FinDist.pmf_eq_coe, h]

/-- One direction and equal shares give the other direction. -/
example : NoExit tie {ω | 0 < tieLaw.pmf ω} {true} false true :=
  (noExit_iff_probEvent_le (.inr tie_noExit)).2 tie_share.le

/-- The type of probability zero still leaves. -/
example : ¬ NoExit tie Set.univ {true} false true := by
  simp [NoExit, tie, move, Fin.forall_fin_succ]

/-! ## Applications through the public imports -/

open MathEconLib.Examples.CausalInference.Encouragement in
example : EventwiseMonotone (program (T := Fin 3)) Set.univ (fun _ _ ↦ True) fun t ↦ {t} :=
  program_eventwiseMonotone

end ComplianceTest
