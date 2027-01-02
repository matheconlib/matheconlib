/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Earmarked grants for a cooperative facing uncertain outside options

A single payment plan must cover every group's outside earnings in every season.
The entire grant and the baseline budget must be distributed. Hard payment ceilings
therefore impose an upper bound even if extra funding is free. The program minimizes
the total payment by maximizing its negative. Only the membership must be finite.

Two growers illustrate the cost of making payments before learning the season.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.GrantInterval

open Finset Optimization

variable {I Ω : Type*} [Fintype I]

/-- Baseline budget, individual floors and ceilings, and all group-season claims. -/
abbrev Row (I Ω : Type*) := Option (I ⊕ I ⊕ (Finset I × Ω))

/-- The cooperative may raise any nonnegative grant, with no disposal of funds. -/
def program (lo hi : I → ℝ) (v : Finset I → Ω → ℝ) (B : ℝ) :
    ConstrainedProgram (I → ℝ) (Row I Ω) Empty where
  objective x := -(∑ i, x i)
  ineq
    | none, x => (∑ i, x i) - B
    | some (.inl i), x => x i - lo i
    | some (.inr (.inl i)), x => hi i - x i
    | some (.inr (.inr (S, ω))), x => (∑ i ∈ S, x i) - v S ω
  eq j := nomatch j

variable (lo hi : I → ℝ) (v : Finset I → Ω → ℝ) (B : ℝ)

/-- Unpack program feasibility without requiring an enumeration of seasons. -/
theorem feasible_iff (x : I → ℝ) :
    x ∈ (program lo hi v B).feasible ↔
      B ≤ (∑ i, x i) ∧ x ∈ Set.Icc lo hi ∧ ∀ S ω, v S ω ≤ ∑ i ∈ S, x i := by
  constructor
  · rintro ⟨h, _⟩
    exact ⟨sub_nonneg.mp (h none),
      ⟨fun i => sub_nonneg.mp (h (some (.inl i))),
        fun i => sub_nonneg.mp (h (some (.inr (.inl i))))⟩,
      fun S ω => sub_nonneg.mp (h (some (.inr (.inr (S, ω)))))⟩
  · rintro ⟨hb, ⟨hl, hu⟩, hv⟩
    refine ⟨?_, fun j => nomatch j⟩
    rintro (_ | (i | i | ⟨S, ω⟩))
    · exact sub_nonneg.mpr hb
    · exact sub_nonneg.mpr (hl i)
    · exact sub_nonneg.mpr (hu i)
    · exact sub_nonneg.mpr (hv S ω)

/-- A grant is feasible when a single allocation distributes it and the baseline. -/
def Funds (g : ℝ) : Prop :=
  ∃ x ∈ (program lo hi v B).feasible, (∑ i, x i) = B + g

/-- A failed test at the ceilings rules out every grant. -/
theorem exists_iff :
    (∃ g, Funds lo hi v B g) ↔ hi ∈ (program lo hi v B).feasible := by
  constructor
  · rintro ⟨_, x, hx, _⟩
    obtain ⟨hb, ⟨hl, hu⟩, hv⟩ := (feasible_iff lo hi v B x).mp hx
    exact (feasible_iff lo hi v B hi).mpr
      ⟨hb.trans (sum_le_sum fun i _ => hu i), ⟨hl.trans hu, le_rfl⟩,
        fun S ω => (hv S ω).trans (sum_le_sum fun i _ => hu i)⟩
  · exact fun h => ⟨(∑ i, hi i) - B, hi, h, by ring⟩

private theorem compact_feasible : IsCompact (program lo hi v B).feasible := by
  have he : (program lo hi v B).feasible =
      Set.Icc lo hi ∩ {x : I → ℝ | B ≤ (∑ i, x i) ∧ ∀ S ω, v S ω ≤ ∑ i ∈ S, x i} := by
    ext x
    rw [feasible_iff]
    exact and_left_comm
  rw [he]
  apply isCompact_Icc.inter_right
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop))

/-- Fill the same fraction of each member's remaining room. -/
private theorem fill (x : I → ℝ) (hx : x ∈ (program lo hi v B).feasible)
    (g : ℝ) (hl : (∑ i, x i) ≤ B + g) (hu : B + g ≤ ∑ i, hi i) :
    Funds lo hi v B g := by
  obtain ⟨hb, ⟨hf, hc⟩, hv⟩ := (feasible_iff lo hi v B x).mp hx
  rcases (hl.trans hu).eq_or_lt with h | h
  · exact ⟨x, hx, le_antisymm hl (hu.trans h.ge)⟩
  let t := (B + g - ∑ i, x i) / ((∑ i, hi i) - ∑ i, x i)
  have hp := sub_pos.mpr h
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hp.le
  have ht' : t ≤ 1 := (div_le_one hp).mpr (by linarith)
  let y := fun i => x i + t * (hi i - x i)
  have hxy : x ≤ y := fun i => le_add_of_nonneg_right (mul_nonneg ht (sub_nonneg.mpr (hc i)))
  have hy : y ≤ hi := by
    intro i
    unfold y
    linarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr (hc i))]
  refine ⟨y, (feasible_iff lo hi v B y).mpr
    ⟨hb.trans (sum_le_sum fun i _ => hxy i), ⟨hf.trans hxy, hy⟩,
      fun S ω => (hv S ω).trans (sum_le_sum fun i _ => hxy i)⟩, ?_⟩
  unfold y
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
  unfold t
  rw [div_mul_cancel₀ _ hp.ne']
  ring

/-- A minimizing payment plan and the exact closed interval of feasible grants. -/
theorem grant_interval (h : hi ∈ (program lo hi v B).feasible) :
    ∃ x ∈ (program lo hi v B).solutions, B ≤ (∑ i, x i) ∧
      ∀ g, Funds lo hi v B g ↔ g ∈ Set.Icc ((∑ i, x i) - B) ((∑ i, hi i) - B) := by
  obtain ⟨x, hx, hm⟩ := (compact_feasible lo hi v B).exists_isMinOn ⟨hi, h⟩
    (show Continuous (fun x : I → ℝ => ∑ i, x i) by fun_prop).continuousOn
  refine ⟨x, ((program lo hi v B).mem_solutions_iff).mpr
    ⟨hx, fun y hy => neg_le_neg (hm hy)⟩, ((feasible_iff lo hi v B x).mp hx).1, fun g => ?_⟩
  constructor
  · rintro ⟨y, hy, he⟩
    have hl : (∑ i, x i) ≤ ∑ i, y i := hm hy
    have hu : (∑ i, y i) ≤ ∑ i, hi i :=
      sum_le_sum fun i _ => ((feasible_iff lo hi v B y).mp hy).2.1.2 i
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩
    exact fill lo hi v B x hx g (by linarith) (by linarith)

namespace Growers

/-- The exposed grower can earn one unit alone. Other departures yield zero. -/
def outside (S : Finset Bool) (dry : Bool) : ℝ := if S = {dry} then 1 else 0

private theorem covers (x : Bool → ℝ) (hx : ∀ i, 0 ≤ x i) (dry : Bool) (hd : 1 ≤ x dry)
    (S : Finset Bool) : outside S dry ≤ ∑ i ∈ S, x i := by
  by_cases h : S = {dry}
  · simpa [h, outside] using hd
  · simpa [outside, h] using sum_nonneg (s := S) (fun i _ => hx i)

-- With the season known, the baseline unit alone suffices.
example (dry : Bool) : Funds (fun _ => 0) (fun _ => 2)
    (fun S (_ : Unit) => outside S dry) 1 0 := by
  let x := fun i => if i = dry then (1 : ℝ) else 0
  have he : ∑ i, x i = 1 := by simp [x]
  have hx : ∀ i, 0 ≤ x i := by intro i; unfold x; split <;> norm_num
  refine ⟨x, (feasible_iff _ _ _ _ _).mpr
    ⟨he.ge, ⟨hx, ?_⟩, fun S _ => covers x hx dry (by simp [x]) S⟩, by simpa using he⟩
  intro i
  unfold x
  split <;> norm_num

-- In advance one extra unit is necessary. More than three cannot be disbursed.
example (g : ℝ) : Funds (fun _ => 0) (fun _ => 2) outside 1 g ↔ g ∈ Set.Icc 1 3 := by
  have plan (c : ℝ) (h1 : 1 ≤ c) (h2 : c ≤ 2) :
      (fun _ => c) ∈ (program (fun _ => 0) (fun _ => 2) outside 1).feasible :=
    (feasible_iff _ _ _ _ _).mpr
      ⟨by rw [Fintype.sum_bool]; linarith,
        ⟨fun _ => zero_le_one.trans h1, fun _ => h2⟩,
        fun S ω => covers _ (fun _ => zero_le_one.trans h1) ω h1 S⟩
  obtain ⟨x, hx, _, hg⟩ := grant_interval _ _ _ _ (plan 2 one_le_two le_rfl)
  obtain ⟨hf, hm⟩ := (program _ _ _ _).mem_solutions_iff.mp hx
  have claim (i : Bool) : 1 ≤ x i := by
    simpa [outside] using ((feasible_iff _ _ _ _ _).mp hf).2.2 {i} i
  have hmin := isMaxOn_iff.mp hm _ (plan 1 le_rfl one_le_two)
  have hs : ∑ i, x i = 2 := by
    simp only [program, Fintype.sum_bool] at hmin ⊢
    linarith [claim true, claim false]
  rw [hg, hs, Fintype.sum_bool]
  norm_num
-- Ceilings of one half cannot cover either claim, so no grant works.
example : ¬ ∃ g, Funds (fun _ => 0) (fun _ => (1 / 2 : ℝ)) outside 1 g := by
  rw [exists_iff, feasible_iff]
  rintro ⟨_, _, hv⟩
  have h := hv {true} true
  norm_num [outside] at h

end Growers

end MathEconLib.Examples.GrantInterval
