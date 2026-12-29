/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.Spatial.Profit
import Mathlib.Data.Finset.Max

/-!
# Sequential location decisions and the index

The infinite penalty in equation (4) is a feasibility constraint. A plant with a
previously located partner must join it. A plant without such a partner maximizes
its own profit. The first plant in each cluster therefore determines every location
in the cluster. We compute the probability of every profile of unconstrained maximizers
under independent shocks and push it through this rule.

Glenn Ellison and Edward L. Glaeser (1997), *Geographic Concentration in U.S. Manufacturing
Industries: A Dartboard Approach*, JPE 105(5), 889–927, Proposition 1 and equation (5).
[DOI: 10.1086/262098](https://doi.org/10.1086/262098).
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory MathEconLib.Probability

namespace MathEconLibExamples.EllisonGlaeser

variable {P R C W : Type*} [LinearOrder P] [Fintype P] [DecidableEq C]

/-- First plant in the cluster of plant k, under the exogenous order of entry. -/
def leader (c : P → C) (k : P) : P :=
  (Finset.univ.filter fun j ↦ c j = c k).min' ⟨k, by simp⟩

private lemma leader_mem (c : P → C) (k : P) : c (leader c k) = c k :=
  (Finset.mem_filter.mp ((Finset.univ.filter fun j ↦ c j = c k).min'_mem
    ⟨k, by simp⟩)).2

private lemma leader_le (c : P → C) {j k : P} (h : c j = c k) : leader c k ≤ j :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)

/-- Sharing a leader is exactly the original spillover relation. -/
theorem leader_eq_iff (c : P → C) (j k : P) : leader c j = leader c k ↔ c j = c k := by
  refine ⟨fun h ↦ (leader_mem c j).symm.trans ((congrArg c h).trans (leader_mem c k)), ?_⟩
  intro h
  exact le_antisymm (leader_le c ((leader_mem c k).trans h.symm))
    (leader_le c ((leader_mem c j).trans h))

/-- Equation (4) with a hard colocation constraint and free profit maximizers `v`. -/
def Sequential (c : P → C) (v actual : P → R) : Prop :=
  ∀ k, (∀ j, j < k → c j = c k → actual k = actual j) ∧
    ((∀ j, j < k → c j ≠ c k) → actual k = v k)

/-- The simultaneous cluster representation is the unique sequential outcome. -/
theorem sequential_iff (c : P → C) (v actual : P → R) :
    Sequential c v actual ↔ actual = v ∘ leader c := by
  constructor
  · intro h
    funext k
    have hm : actual (leader c k) = v (leader c k) :=
      (h _).2 fun j hj he ↦ hj.not_ge (leader_le c (he.trans (leader_mem c k)))
    rcases (leader_le c (j := k) rfl).eq_or_lt with he | hl
    · simpa [he] using hm
    exact ((h k).1 _ hl (leader_mem c k)).trans hm
  · rintro rfl k
    refine ⟨fun j _ he ↦ congrArg v ((leader_eq_iff c j k).mpr he).symm, fun h ↦ ?_⟩
    exact congrArg v ((leader_le c (j := k) rfl).eq_or_lt.resolve_right
      (fun hl ↦ h _ hl (leader_mem c k)))

variable [Fintype R] [Fintype W] {b : R → ℝ}

/-- The actual winning probabilities under independent profit shocks form a simplex point.
In particular, the strict-winner events already exhaust probability one. -/
def profitLaw [Nonempty R] (b : R → ℝ) (hb : ∀ i, 0 < b i) : FinDist R :=
  ⟨fun i ↦ (shocks R).real (wins b i), fun i ↦ measureReal_nonneg, by
    simp_rw [win_probability hb, ← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun i _ ↦ hb i) Finset.univ_nonempty).ne'⟩

omit [LinearOrder P] in
/-- The probability of a profile of strict profit maximizers factors across plants. -/
theorem profile_mass (v : P → R) :
    (Measure.pi (fun _ : P ↦ shocks R)).real (Set.univ.pi fun k ↦ wins b (v k)) =
      ∏ k, (shocks R).real (wins b (v k)) := by
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have : IsProbabilityMeasure (shocks R) := by
    unfold shocks
    infer_instance
  rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- Expected statistic at fixed profitability. Each profile of unconstrained choices
is weighted by its probability under independent plant and region shocks. -/
def sequentialDraw (law : FinDist W) (c : W → P → C) (b : R → ℝ) (stat : (P → R) → ℝ) : ℝ :=
  law.expect fun w ↦ ∑ v : P → R,
    (Measure.pi (fun _ : P ↦ shocks R)).real (Set.univ.pi fun k ↦ wins b (v k)) *
      stat (v ∘ leader (c w))

theorem sequentialDraw_eq [Nonempty R] (law : FinDist W) (c : W → P → C)
    (hb : ∀ i, 0 < b i) (stat : (P → R) → ℝ) :
    sequentialDraw law c b stat =
      draw law (fun w ↦ leader (c w)) (profitLaw b hb) stat := by
  unfold sequentialDraw
  simp_rw [profile_mass]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [DecidableEq R] {law : FinDist W} {c : W → P → C} {a s : ℝ}

/-- From equations (2)–(4) to the expected value of equation (5). The moment assumptions
refer to primitive regional profitability ratios. The conclusion concerns realized
employment shares under the sequential choices. -/
theorem sequential_unbiased (B : Ω → R → ℝ) (hB : ∀ ω i, 0 < B ω i)
    (x : FinDist R) (z : FinDist P)
    (hmeas : ∀ i, Measurable fun ω ↦ B ω i / ∑ j, B ω j)
    (hmean : ∀ i, ∫ ω, B ω i / (∑ j, B ω j) ∂μ = x i)
    (hvar : ∀ i, ∫ ω, (B ω i / (∑ j, B ω j) - x i) ^ 2 ∂μ = a * x i * (1 - x i))
    (links : LinkedWith law c s) (hx : x.herfindahl < 1) (hz : z.herfindahl < 1) :
    (∫ ω, sequentialDraw law c (B ω) (index x z) ∂μ) = combined a s := by
  have : Nonempty R := x.exists_pmf_pos.nonempty
  have hm : NaturalAdvantage μ (fun ω ↦ profitLaw (B ω) (hB ω)) x a := by
    have he (ω : Ω) (i : R) :
        profitLaw (B ω) (hB ω) i = B ω i / ∑ j, B ω j := win_probability (hB ω) i
    constructor <;> simp_rw [he]
    · exact hmeas
    · exact hmean
    · exact hvar
  have hl : LinkedWith law (fun w ↦ leader (c w)) s := by
    intro j k hjk
    simp_rw [leader_eq_iff]
    exact links j k hjk
  simp_rw [fun ω ↦ sequentialDraw_eq law c (hB ω)]
  exact unbiased hm hl z hx hz

end MathEconLibExamples.EllisonGlaeser
