/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.PriorityLottery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Truthful discovery procurement in expectation

Reports precede a public random draw independent of discovery. Only the incentive
and participation constraints are averaged over the draw. Even at a seed of
zero mass the treasury must cover simultaneous discovery.

A dual certificate uses the two low-cost deviations, participation at the two
mixed profiles and the cash ceiling at low-low. The resulting bound is attained
even with participation conditional on the realized draw.
-/

@[expose] public section

namespace MathEconLibExamples.ExpectedProcurement

open SharedProcurement FieldPortfolio SharedCheck PriorityLottery
open MathEconLib.Probability

/-- One outcome of the randomization. Incentives may vary across draws. -/
structure Draw {X L Ω : Type*} (M : Model X L Ω) where
  fund : X → Finset L
  award : X → L → ℝ
  safe : M.Solvent fund award

variable {I X L Ω : Type*} [Fintype I] {M : Model X L Ω}

/-- Expected payoff conditional on a report, averaging over the mechanism. -/
noncomputable def payoff (μ : FinDist I) (a : I → Draw M) (i : L) (x y : X) :=
  μ.expect fun z ↦ M.utility (a z).fund (a z).award i x y

/-- Each lab can opt out or change its own report before the draw. -/
def Honest (μ : FinDist I) (a : I → Draw M) :=
  ∀ i x, 0 ≤ payoff μ a i x x ∧
    ∀ y, M.Same i x y → payoff μ a i x y ≤ payoff μ a i x x

/-- Compare to any affordable full-information choice at the given profile. -/
def Guarantee (μ : FinDist I) (a : I → Draw M) (D : ℝ) :=
  ∀ x s, M.Affordable x s →
    μ.expect (fun z ↦ M.welfare x s - M.welfare x ((a z).fund x)) ≤ D

private noncomputable def gap (t : Draw m) (x : Pair) :=
  m.welfare x pair - m.welfare x (t.fund x)

private noncomputable def u (t : Draw m) := m.utility t.fund t.award

private theorem cash (t : Draw m) :
    (u t false ll ll + u t true ll ll) + (u t false ll ll + u t true ll ll) ≤
      gap t ll + 2 := by
  have cap := t.safe ll hh
  unfold gap u Model.utility Model.welfare
  rcases subsets (t.fund ll) with h | h | h | h <;> rw [h] at cap ⊢ <;>
    norm_num [Market.payout, m, bit, hh] at cap <;>
    norm_num [m, pair, cost, bit, ll, Finset.ext_iff] <;> linarith

private theorem mixed (t : Draw m) (i : Bool) (x : Pair)
    (hx : x = if i then lh else hl) :
    1 + u t i x x ≤ gap t x + u t i ll x := by
  subst x
  unfold gap u Model.utility Model.welfare
  cases i <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rcases subsets (t.fund hl) with h | h | h | h <;> rw [h] <;>
      norm_num [m, pair, cost, bit, ll, hl, Finset.ext_iff] <;> linarith
  · rcases subsets (t.fund lh) with h | h | h | h <;> rw [h] <;>
      norm_num [m, pair, cost, bit, ll, lh, Finset.ext_iff] <;> linarith

/-- Any finite seed space and any real award schedules satisfying the constraints. -/
theorem lower {μ : FinDist I} {a : I → Draw m} {D : ℝ}
    (ic : Honest μ a) (ok : Guarantee μ a D) : 2 / 5 ≤ D := by
  let g := fun x z ↦ gap (a z) x
  let v := fun i x y z ↦ u (a z) i x y
  have bound (x : Pair) (h : x ≠ hh) : μ.expect (g x) ≤ D :=
    ok x pair (pair_fits x h)
  have rent (i : Bool) (x : Pair) (hx : x = if i then lh else hl) :
      1 ≤ D + μ.expect (v i ll ll) := by
    have h := μ.expect_mono ((fun _ ↦ (1 : ℝ)) + v i x x)
      (g x + v i ll x) (fun z ↦ mixed (a z) i x hx)
    rw [μ.expect_add, μ.expect_add, μ.expect_const] at h
    have ir : 0 ≤ μ.expect (v i x x) := (ic i x).1
    have dev : μ.expect (v i ll x) ≤ μ.expect (v i ll ll) :=
      (ic i ll).2 x (by
        subst x
        intro j hj
        cases i <;> cases j <;> first | rfl | exact (hj rfl).elim)
    have ne : x ≠ hh := by subst x; cases i <;> decide
    linarith [bound x ne]
  let total := v false ll ll + v true ll ll
  have c := μ.expect_mono (total + total) (g ll + fun _ ↦ (2 : ℝ))
    (fun z ↦ cash (a z))
  unfold total at c
  simp only [FinDist.expect_add, FinDist.expect_const] at c
  linarith [bound ll (by decide), rent false hl rfl, rent true lh rfl]

/-- Seed probabilities 1/10, 1/10, 4/10 and 4/10 in lexicographic order. -/
noncomputable def seed : FinDist Pair :=
  ⟨fun z ↦ if z.1 then 4 / 10 else 1 / 10, by
    constructor
    · rintro ⟨a,b⟩; cases a <;> norm_num
    · rw [states]; norm_num⟩

private theorem average (f : Pair → ℝ) :
    seed.expect f = f ll / 10 + f lh / 10 + 4 * f hl / 10 + 4 * f hh / 10 := by
  have mass (z : Pair) : seed.pmf z = (if z.1 then 4 / 10 else 1 / 10) := rfl
  norm_num [FinDist.expect_eq_sum, states, mass, -FinDist.pmf_eq_coe, ll, lh, hl, hh]
  ring

/-- At low-low choose both with probability 4/5. At mixed costs always choose
the cheaper lab and include the expensive lab with probability 3/5. -/
def fund (z x : Pair) : Finset Bool :=
  if x = ll then (if z.1 then pair else {z.2})
  else if x = hh then {z.2}
  else if z = hh then {x.1} else pair

/-- Awards are payable only to successful selected labs. -/
noncomputable def award (z x : Pair) (i : Bool) : ℝ :=
  if x = ll then (if z.1 then 3 else 6)
  else if x = hh then 4
  else if z = hh then 9 / 2 else if bit x i then 4 else 2

set_option maxHeartbeats 3000000 in
-- Check all 64 combinations of seed, reports and discovery state.
theorem solvent (z : Pair) : m.Solvent (fund z) (award z) := by
  obtain ⟨i,j⟩ := z
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Market.payout, m, fund, award, ll, hh, pair, bit]

noncomputable def plan (z : Pair) : Draw m := ⟨fund z, award z, solvent z⟩

set_option maxHeartbeats 2000000 in
-- Check participation separately for each realized contract.
theorem voluntary (z : Pair) (i : Bool) (x : Pair) :
    0 ≤ m.utility (plan z).fund (plan z).award i x x := by
  obtain ⟨j,k⟩ := z
  obtain ⟨a,b⟩ := x
  cases j <;> cases k <;> cases i <;> cases a <;> cases b <;>
    norm_num [Model.utility, m, cost, plan, fund, award, bit, ll, hh, pair]

set_option maxHeartbeats 3000000 in
-- Expand the four seeds for every admissible unilateral deviation.
theorem honest : Honest seed plan := by
  intro i x
  constructor
  · unfold payoff
    rw [← seed.expect_const 0]
    exact seed.expect_mono _ _ (fun z ↦ voluntary z i x)
  rintro ⟨c,d⟩ same
  obtain ⟨a,b⟩ := x
  have hf := same false
  have ht := same true
  cases i <;> cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [m, cost, bit] at hf <;> norm_num [m, cost, bit] at ht <;>
    norm_num [payoff, average, Model.utility, m, cost, plan, fund, award,
      bit, ll, lh, hl, hh, pair]

set_option maxHeartbeats 3000000 in
-- Check each full-information alternative against all four expected outcomes.
theorem upper : Guarantee seed plan (2 / 5) := by
  rintro ⟨a,b⟩ s hs
  have h := hs hh
  rcases subsets s with rfl | rfl | rfl | rfl <;> cases a <;> cases b <;>
    norm_num [Market.payout, m, bit, cost, hh] at h <;>
    norm_num [average, m, bit, cost, Model.welfare, plan, fund, ll, lh, hl, hh,
      pair, Finset.ext_iff]

/-- Exact attainable guarantees under truthfulness in expectation. -/
theorem sharp (D : ℝ) :
    (∃ (J : Type) (_ : Fintype J) (μ : FinDist J) (a : J → Draw m),
      Honest μ a ∧ Guarantee μ a D) ↔ 2 / 5 ≤ D := by
  constructor
  · rintro ⟨_, _, _, _, h, g⟩
    exact lower h g
  · exact fun h ↦ ⟨Pair, inferInstance, seed, plan, honest,
      fun x s hs ↦ (upper x s hs).trans h⟩

/-- The exhibited guarantee is impossible with universally truthful tickets. -/
theorem separation :
    (Honest seed plan ∧ Guarantee seed plan (2 / 5)) ∧
    ¬ (∃ (J : Type) (_ : Fintype J) (μ : FinDist J) (t : J → Lottery.Ticket m),
      Lottery.Guarantee μ t (2 / 5)) := by
  rw [original_sharp]
  exact ⟨⟨honest, upper⟩, by norm_num⟩

end MathEconLibExamples.ExpectedProcurement
