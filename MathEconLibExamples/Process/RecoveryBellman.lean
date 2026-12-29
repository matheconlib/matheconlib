/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Process.RecoveryValue
public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multistage industrial recovery

Choose a strategic action before the disruption report. It determines
the plant, the observation experiment and the law of the next operating
state. Within this action, optimize shared commitments and contingent
dispatch. These continuous decisions affect current costs only. Changes
to future inventory or installed capacity must be represented in the
strategic menu. The two experiments share that menu and transition rows.

The gain from a report can change the best strategic action. Test every
candidate against its original Bellman shortfall, including tied actions.
-/

@[expose] public section

namespace MathEconLibExamples.Recovery

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

noncomputable section

/-- Data of one recovery problem after the strategic action is fixed. -/
structure Plant (I S J R K U V : Type*) [Fintype S] [Fintype U] [Fintype V] where
  /-- Delivery coefficients by disruption and product. -/
  G : S × J → I → ℝ
  /-- Capacity tests. -/
  H : S → R → I → ℝ
  /-- Required deliveries. -/
  d : S × J → ℝ
  /-- Available capacity. -/
  b : S → R → ℝ
  /-- Coordinates committed before the report. -/
  shared : K → I
  /-- Conditional disruption law. -/
  prior : FinDist S
  /-- Costs of activities. -/
  cost : S → I → ℝ
  /-- Improved report. -/
  signal : S → FinDist U
  /-- Postprocessing that reproduces the old report. -/
  channel : U → FinDist V

variable {I S J R K U V : Type*} [Fintype I] [Fintype S] [Fintype U] [Fintype V]
  {E : Plant I S J R K U V}

/-- The two bills are attained by admissible policies, with the same plant. -/
def Plant.Prices (E : Plant I S J R K U V) (old new : ℝ) : Prop :=
  let p := fun s ↦ FinDist.finMixture (E.signal s) E.channel
  ∃ x y, Optimal E.G E.H E.d E.b E.shared E.prior E.cost p x ∧
    Optimal E.G E.H E.d E.b E.shared E.prior E.cost E.signal y ∧
    old = expectedBill E.prior E.cost p x ∧ new = expectedBill E.prior E.cost E.signal y

/-- One feasible old policy suffices for both stage minima. -/
theorem Plant.prices_exist [Finite J] [Finite R] [Finite K]
    (hc : ∀ s i, 0 ≤ E.cost s i) {x : V → I → ℝ}
    (hx : Implementable E.G E.H E.d E.b E.shared
      (fun s ↦ FinDist.finMixture (E.signal s) E.channel) x) :
    ∃ old new, E.Prices old new := by
  obtain ⟨u, hu⟩ := optimal_exists hx E.prior hc
  obtain ⟨v, hv⟩ := optimal_exists (implement_garbling E.signal E.channel hx E.prior E.cost).1
    E.prior hc
  exact ⟨_, _, u, v, hu, hv, rfl, rfl⟩

/-- The old report can always be simulated at the improved plant. -/
theorem Plant.Prices.le {old new : ℝ} (h : E.Prices old new) : new ≤ old := by
  obtain ⟨x, y, hx, hy, rfl, rfl⟩ := h
  exact sub_nonneg.mp (information_premium E.signal E.channel hx hy).1

variable {X A : Type*} [Fintype X] (M : Model X A) (β : ℝ≥0)

/-- Deduct optimized recovery costs from the gross strategic return. -/
def net (bill : X → A → ℝ) : Model X A :=
  { M with reward := fun i a ↦ M.reward i a - bill i a }

/-- Optimal value with n periods remaining and terminal salvage w. -/
def stages (w : X → ℝ) : ℕ → X → ℝ
  | 0 => w
  | n + 1 => bellman M β (stages w n)

/-- A calendar indexed by remaining horizon, evaluated under the actual
action-dependent Markov rows. Index zero acts on the last operating day. -/
def calendarValue (π : ℕ → X → A) (w : X → ℝ) : ℕ → X → ℝ
  | 0 => w
  | n + 1 => policyStep M β (π n) (calendarValue π w n)

/-- One feedback calendar attains every finite horizon simultaneously.
Every feasible calendar is dominated, including at zero discount. -/
theorem calendar_optimal (w : X → ℝ) :
    (∃ π : ℕ → X → A, (∀ n i, π n i ∈ M.menu i) ∧
      ∀ n, calendarValue M β π w n = stages M β w n) ∧
    (∀ π : ℕ → X → A, (∀ n i, π n i ∈ M.menu i) →
      ∀ n i, calendarValue M β π w n i ≤ stages M β w n i) := by
  constructor
  · choose π ha he using fun n i ↦ attained M β (stages M β w n) i
    refine ⟨π, ha, ?_⟩
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [calendarValue, ih, stages]
      exact funext fun i ↦ (he n i).symm
  · intro π ha n
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih =>
      intro i
      rw [calendarValue, stages]
      apply le_trans _ (score_le_bellman M β _ i (ha n i))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((M.row i (π n i)).expect_mono _ _ ih) β.coe_nonneg)


variable (old new : X → A → ℝ)

/-- Immediate savings plus the expected change in continuation value. -/
def benefit (v w : X → ℝ) (i : X) (a : A) : ℝ :=
  old i a - new i a + (β : ℝ) * (M.row i a).expect (fun j ↦ w j - v j)

/-- The old opportunity cost of a strategic action. -/
def shortfall (v : X → ℝ) (i : X) (a : A) : ℝ :=
  bellman (net M old) β v i - score (net M old) β v i a

/-- The premium exceeds any proposed fee exactly when some feasible
action clears both its old shortfall and that fee. -/
theorem premium_test (v w : X → ℝ) (i : X) (fee : ℝ) :
    fee < bellman (net M new) β w i - bellman (net M old) β v i ↔
      ∃ a ∈ M.menu i, fee + shortfall M β old v i a < benefit M β old new v w i a := by
  have h (a : A) : benefit M β old new v w i a - shortfall M β old v i a =
      score (net M new) β w i a - bellman (net M old) β v i := by
    unfold benefit shortfall score
    rw [FinDist.expect_sub]
    simp only [net]
    ring!
  constructor
  · intro ht
    obtain ⟨a, ha, he⟩ := attained (net M new) β w i
    exact ⟨a, ha, by linarith only [h a, ht, he]⟩
  · rintro ⟨a, ha, ht⟩
    linarith only [h a, ht, score_le_bellman (net M new) β w i ha]

/-- Savings survive arbitrary changes in the optimizing strategic policy. -/
theorem stages_mono (hle : ∀ i, ∀ a ∈ M.menu i, new i a ≤ old i a)
    (w : X → ℝ) (n : ℕ) (i : X) :
    stages (net M old) β w n i ≤ stages (net M new) β w n i := by
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    rw [stages, stages]
    obtain ⟨a, ha, he⟩ := attained (net M old) β (stages (net M old) β w n) i
    rw [he]
    apply le_trans _ (score_le_bellman (net M new) β _ i ha)
    exact add_le_add (sub_le_sub_left (hle i a ha) _)
      (mul_le_mul_of_nonneg_left ((M.row i a).expect_mono _ _ ih) β.coe_nonneg)

/-- A Blackwell improvement has nonnegative multistage value, with
a sharp entry fee for any initial operating state. -/
theorem multistage_value (plant : X → A → Plant I S J R K U V)
    (hp : ∀ i, ∀ a ∈ M.menu i, (plant i a).Prices (old i a) (new i a))
    (w : X → ℝ) (n : ℕ) (i : X) (fee : ℝ) :
    let v := stages (net M old) β w n
    let u := stages (net M new) β w n
    let gain := stages (net M new) β w (n + 1) i - stages (net M old) β w (n + 1) i
    0 ≤ gain ∧ (fee < gain ↔
      ∃ a ∈ M.menu i, fee + shortfall M β old v i a < benefit M β old new v u i a) := by
  refine ⟨sub_nonneg.mpr (stages_mono M β old new (fun s a ha ↦ (hp s a ha).le) w _ i), ?_⟩
  exact premium_test M β old new _ _ i fee

/-- Starting idle, the plant can pay one to enter a productive state.
In that state the old bill consumes the entire gross return of two.
Improvement is worthless for one period but worth one for two periods.
At the initial state both actions have zero immediate savings. -/
theorem delayed_saving :
    let M : Model Bool Bool :=
      { menu := fun _ ↦ {false, true}
        available := fun _ ↦ ⟨false, by simp⟩
        reward := fun i a ↦ (if i then 2 else 0) - (if a then 1 else 0)
        row := fun _ a ↦ FinDist.pure a }
    let old := fun (i _ : Bool) ↦ if i then (2 : ℝ) else 0
    let gain := fun n ↦ stages (net M 0) 1 0 n false - stages (net M old) 1 0 n false
    gain 1 = 0 ∧ gain 2 = 1 := by
  intro M old gain
  norm_num [gain, stages, bellman, score, net, M, old, Finset.sup'_insert,
    FinDist.expect_pure]

end

end MathEconLibExamples.Recovery
