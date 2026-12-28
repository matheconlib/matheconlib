/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Probability.FinDist.Expect
import MathEconLib.GameTheory.Strategic.Mixed.Minimax
import MathEconLib.Probability.FinDist.Map

/-!
# How many recipients reach their maximin share when the split is hidden?

Two recipients have identical additive values. For `K = k + 2` possible scenarios, the allocator
first assigns `s = 2(K - 1)` unit goods irrevocably. The final two goods are worth `D - j` and
`D - (s - j)`, where `D = s + 1` and `0 ≤ j < K`. The first of them reveals the scenario.
The horizon, total value and exact maximin share are the same in every scenario. The adversary
chooses the scenario without observing the allocator's random draw.

The players of the zero-sum game are the allocator and the adversary, not the recipients.
A pure plan specifies the first recipient's subset of unit goods and, for each possible
revelation, who receives each remaining good (`true` means the first recipient). Thus the
prefix cannot depend on the scenario, but even assigning both final goods together is allowed.
A lottery over plans can correlate all these decisions.

`hiddenSplit_value` proves the share is `D` and the best fixed-input guarantee on the
expected number of full recipients is `1 + 1/K`. A plan can fill both bundles only when
the smaller prefix load equals `j`. Guessing that load uniformly and splitting the suffix
in order attains the bound. An application of the mixed saddle-point theorems verifies
both security values without restricting the allocator to guessing strategies.

## References

Yuanhongde Wang (2026), *Tightened Bounds for Online Maximin Share Allocations with Advice*,
[DOI](https://doi.org/10.5281/zenodo.24963161), “Optimal Oblivious Expected Full-MMS Count”,
Theorem 2 (`thm:oblivious-dual`) and the following remark (December 8 manuscript).
[Source](https://github.com/zianyan233/online-mms-advice-bounds), `lean/EndToEnd.lean`,
`hiddenSplit_equipartition` and `oblivious_expected_full_count_le`.
This example derives the finite game's exact value for two recipients from allocations.
It does not establish the unrestricted online optimum, the general population bound or
a guarantee on the expected minimum utility.
-/

noncomputable section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibExamples.GameTheory.HiddenSplit

private abbrev Plan (k : ℕ) :=
  Finset (Fin (2 * (k + 1))) × (Fin (k + 2) → Bool × Bool)

variable {k : ℕ}

/-- The two terminal bundle values. The complement assigns every remaining unit good. -/
private def loads (p : Plan k) (j : Fin (k + 2)) : ℕ × ℕ :=
  let d := 2 * (k + 1) + 1
  let a := d - j.val
  let b := j.val + 1
  (p.1.card + (if (p.2 j).1 then a else 0) + (if (p.2 j).2 then b else 0),
   p.1ᶜ.card + (if (p.2 j).1 then 0 else a) + (if (p.2 j).2 then 0 else b))

private lemma total (p : Plan k) (j : Fin (k + 2)) :
    (loads p j).1 + (loads p j).2 = 2 * (2 * (k + 1) + 1) := by
  have h := p.1.card_add_card_compl
  rw [Fintype.card_fin] at h
  unfold loads
  split_ifs <;> simp only <;> omega

/-- Seed the first bundle with the guessed number of units and split the suffix in order. -/
private def guess (g : Fin (k + 2)) : Plan k :=
  (Finset.Iio ⟨g.val, by omega⟩, fun _ ↦ (true, false))

private lemma guess_loads (g j : Fin (k + 2)) :
    loads (guess g) j =
      (g.val + (2 * (k + 1) + 1 - j.val), 2 * (k + 1) - g.val + (j.val + 1)) := by
  simp [loads, guess, Finset.card_compl, Fin.card_Iio]

/-- At a fixed scenario the plans realize all bipartitions. No minimum beats half the
total, and the matching guess attains it. -/
private lemma exact_share (j : Fin (k + 2)) :
    IsGreatest (Set.range fun p : Plan k ↦ min (loads p j).1 (loads p j).2)
      (2 * (k + 1) + 1) := by
  constructor
  · refine ⟨guess j, ?_⟩
    simp only [guess_loads]
    omega
  · rintro _ ⟨p, rfl⟩
    dsimp only
    have := total p j
    omega

private def count (p : Plan k) (j : Fin (k + 2)) : ℝ :=
  let d := 2 * (k + 1) + 1
  (if d ≤ (loads p j).1 then 1 else 0) + (if d ≤ (loads p j).2 then 1 else 0)

/-- Only a correct guess fills both bundles. A wrong guess still fills one. -/
private lemma count_guess (g j : Fin (k + 2)) :
    count (guess g) j = 1 + if g = j then 1 else 0 := by
  unfold count
  rw [guess_loads]
  simp only [Fin.ext_iff]
  split_ifs <;> norm_num <;> omega

/-- Two full bundles require one suffix good each. The smaller prefix load then identifies
the unique scenario in which the plan can fill both. -/
private lemma count_le (p : Plan k) :
    ∃ g : Fin (k + 2), ∀ j, count p j ≤ count (guess g) j := by
  have h := p.1.card_add_card_compl
  rw [Fintype.card_fin] at h
  refine ⟨⟨min p.1.card p.1ᶜ.card, by omega⟩, fun j ↦ ?_⟩
  rw [count_guess]
  by_cases he : min p.1.card p.1ᶜ.card = j.val
  · rw [ite_eq_left (Fin.ext he)]
    simp only [count]
    split_ifs <;> norm_num
  · have hnot : ¬ (2 * (k + 1) + 1 ≤ (loads p j).1 ∧
        2 * (k + 1) + 1 ≤ (loads p j).2) := by
      unfold loads
      split_ifs <;> simp only <;> omega
    rw [ite_eq_right (mt Fin.ext_iff.mp he)]
    simp only [count]
    split_ifs <;> norm_num
    omega

private abbrev Actions (k : ℕ) : Fin 2 → Type := ![Plan k, Fin (k + 2)]

local instance (k : ℕ) : ∀ i, Fintype (Actions k i) :=
  (piFinTwoEquiv fun i ↦ Fintype (Actions k i)).symm
    (inferInstanceAs (Fintype (Plan k)), inferInstanceAs (Fintype (Fin (k + 2))))

private def game (k : ℕ) : StrategicGame (Fin 2) (Actions k) ℝ where
  payoff i a := if i = 0 then count (a 0) (a 1) else -count (a 0) (a 1)

private lemma by_plan (σ : StrategicGame.FiniteMixedStrategy (Actions k)) :
    (game k).finiteExpectedPayoff 0 σ =
      (σ 0).expect (fun p ↦ (σ 1).expect fun j ↦ count p j) := by
  rw [StrategicGame.finiteExpectedPayoff_eq_sum,
    ← (piFinTwoEquiv (Actions k)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.prod_univ_two, game, ↓reduceIte, FinDist.expect_eq_sum,
    FinDist.pmf_eq_coe, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rfl

/-- The allocator can evaluate a lottery over plans against each fixed scenario first. -/
private lemma by_scenario (σ : StrategicGame.FiniteMixedStrategy (Actions k)) :
    (game k).finiteExpectedPayoff 0 σ =
      (σ 1).expect (fun j ↦ (σ 0).expect fun p ↦ count p j) := by
  rw [by_plan]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  exact mul_left_comm _ _ _

/-- Uniformly guessing the split equalizes the expected count across all fixed inputs. -/
private lemma guess_equalizes (j : Fin (k + 2)) :
    (FinDist.uniform.map guess).expect (fun p ↦ count p j) =
      1 + 1 / ((k : ℝ) + 2) := by
  rw [FinDist.expect_map]
  simp only [Function.comp_def, count_guess, FinDist.expect_const_add]
  simp [FinDist.expect_eq_sum, one_div]

/-- Against uniform scenarios, even a plan with discretionary suffix routing cannot do better. -/
private lemma uniform_caps (p : Plan k) :
    FinDist.uniform.expect (count p) ≤ 1 + 1 / ((k : ℝ) + 2) := by
  obtain ⟨g, hg⟩ := count_le p
  refine (FinDist.uniform.expect_mono _ _ hg).trans_eq ?_
  change FinDist.uniform.expect (fun j ↦ count (guess g) j) = _
  simp only [count_guess, FinDist.expect_const_add]
  simp [FinDist.expect_eq_sum, one_div]

private def uniformProfile (k : ℕ) : StrategicGame.FiniteMixedStrategy (Actions k) :=
  (piFinTwoEquiv fun i ↦ FinDist (Actions k i)).symm
    (show FinDist (Plan k) from FinDist.uniform.map (guess (k := k)),
      (FinDist.uniform : FinDist (Fin (k + 2))))

private lemma allocator_bound (μ : FinDist (Actions k 0)) :
    (game k).finiteExpectedPayoff 0 (Function.update (uniformProfile k) 0 μ) ≤
      1 + 1 / ((k : ℝ) + 2) := by
  rw [by_plan, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  let m : FinDist (Plan k) := μ
  exact (m.expect_mono (fun p ↦ FinDist.uniform.expect (count p)) _ uniform_caps).trans_eq
    (m.expect_const _)

private lemma adversary_payoff (ν : FinDist (Actions k 1)) :
    (game k).finiteExpectedPayoff 0 (Function.update (uniformProfile k) 1 ν) =
      1 + 1 / ((k : ℝ) + 2) := by
  rw [by_scenario, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  let n : FinDist (Fin (k + 2)) := ν
  change n.expect (fun j ↦ (FinDist.uniform.map guess).expect fun p ↦ count p j) = _
  simp only [guess_equalizes, FinDist.expect_const]

private lemma uniform_payoff :
    (game k).finiteExpectedPayoff 0 (uniformProfile k) = 1 + 1 / ((k : ℝ) + 2) := by
  simpa only [Function.update_eq_self] using adversary_payoff (k := k) (uniformProfile k 1)

/-- The uniform guess and the uniform scenario form a saddle point in the full game.
Both mixed security values therefore equal the expected number of full recipients. -/
example (k : ℕ) :
    (⨆ σ : StrategicGame.FiniteMixedStrategy (Actions k), ⨅ ν : FinDist (Actions k 1),
      (game k).finiteExpectedPayoff 0 (Function.update σ 1 ν)) = 1 + 1 / ((k : ℝ) + 2) ∧
    (⨅ σ : StrategicGame.FiniteMixedStrategy (Actions k), ⨆ μ : FinDist (Actions k 0),
      (game k).finiteExpectedPayoff 0 (Function.update σ 0 μ)) = 1 + 1 / ((k : ℝ) + 2) := by
  have h₀ := fun μ ↦ (allocator_bound (k := k) μ).trans_eq uniform_payoff.symm
  have h₁ := fun ν ↦ (uniform_payoff.trans (adversary_payoff (k := k) ν).symm).le
  exact ⟨((game k).iSup_iInf_finiteExpectedPayoff_eq_of_saddlePoint h₀ h₁).trans uniform_payoff,
    ((game k).iInf_iSup_finiteExpectedPayoff_eq_of_saddlePoint h₀ h₁).trans uniform_payoff⟩

/-- Average over scenarios *after* taking the expectation over plans. This extracts one
fixed input, not an input chosen in response to the realized plan. -/
private lemma fixed_scenario (μ : FinDist (Plan k)) :
    ∃ j : Fin (k + 2), μ.expect (fun p ↦ count p j) ≤ 1 + 1 / ((k : ℝ) + 2) := by
  have h := allocator_bound (k := k) μ
  rw [by_scenario] at h
  change FinDist.uniform.expect (fun j : Fin (k + 2) ↦ μ.expect fun p ↦ count p j) ≤ _ at h
  rw [FinDist.expect_uniform] at h
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h
  exact ⟨j, hj⟩

/-- **Two-recipient hidden split.** The greatest attainable smaller bundle is exactly
`d` in each scenario. Some lottery over online plans yields `1 + 1 / (k + 2)` full recipients
in expectation on every input, and every such lottery faces a fixed input yielding at most
this many. The argument uses the realized count, not a threshold on expected utility. -/
public theorem hiddenSplit_value (k : ℕ) :
    let s := 2 * (k + 1)
    let d := s + 1
    let P := Finset (Fin s) × (Fin (k + 2) → Bool × Bool)
    let values := fun (p : P) (j : Fin (k + 2)) ↦
      let a := d - j.val
      let b := j.val + 1
      (p.1.card + (if (p.2 j).1 then a else 0) + (if (p.2 j).2 then b else 0),
       p.1ᶜ.card + (if (p.2 j).1 then 0 else a) + (if (p.2 j).2 then 0 else b))
    let full := fun (j : Fin (k + 2)) (p : P) ↦
      (if d ≤ (values p j).1 then (1 : ℝ) else 0) + (if d ≤ (values p j).2 then 1 else 0)
    let v := 1 + 1 / ((k : ℝ) + 2)
    (∀ j, IsGreatest (Set.range fun p ↦ min (values p j).1 (values p j).2) d) ∧
      (∃ μ : FinDist P, ∀ j, μ.expect (full j) = v) ∧
      (∀ μ : FinDist P, ∃ j, μ.expect (full j) ≤ v) :=
  ⟨exact_share, ⟨FinDist.uniform.map (guess (k := k)), guess_equalizes⟩, fixed_scenario⟩

end MathEconLibExamples.GameTheory.HiddenSplit
