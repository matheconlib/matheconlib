/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.MartingaleUniqueness
public import MathEconLibExamples.Probability.RareClaimLaws
import Mathlib.Tactic.NormNum

/-!
# A half-open interval of common martingale valuations

State `0` pays on every asset. Each positive state `n + 1` pays only on asset `n`.
The state-zero payment is chosen so both geometric laws price every asset. A law
pricing the market is determined by its mass at zero. As `n` grows, the nonnegativity
of its mass at `n + 1` forces its mass at zero to be at most `1/2`.

Among **equivalent** common martingale laws the values of the state-zero claim
form exactly `(0, 1/2]`. The upper endpoint is attained uniquely by `law`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace MathEconLib.Examples.RareClaims

noncomputable section

/-- No information before the first trade, full information afterwards. -/
def information : Filtration ℕ (inferInstance : MeasurableSpace ℕ) where
  seq t := if t = 0 then ⊥ else inferInstance
  mono' := by
    intro s t h
    by_cases hs : s = 0
    · simp [hs]
    · have ht : t ≠ 0 := by omega
      simp [hs, ht]
  le' t := by split <;> simp

/-- Asset `n` pays one in state `n + 1` and a smaller amount in state zero. -/
def payoff (n : ℕ) : ℕ → ℝ :=
  ({n + 1} : Set ℕ).indicator (fun _ ↦ 1) +
  ({0} : Set ℕ).indicator (fun _ ↦ 2 * quote n * (1 - ratio n))

/-- After the initial quote the price is constant at the realized payoff. -/
def asset (n t : ℕ) : ℕ → ℝ := if t = 0 then fun _ ↦ quote n else payoff n

theorem adapted (n : ℕ) : StronglyAdapted information (asset n) := by
  intro t
  cases t with
  | zero => exact stronglyMeasurable_const
  | succ t => exact (measurable_of_countable (payoff n)).stronglyMeasurable

variable {M : Measure ℕ} [IsProbabilityMeasure M]

theorem integrable_payoff (n : ℕ) : Integrable (payoff n) M :=
  ((integrable_const _).indicator (measurableSet_singleton _)).add
    ((integrable_const _).indicator (measurableSet_singleton _))

private lemma mean_payoff (n : ℕ) :
    (∫ ω, payoff n ω ∂M) =
      M.real {n + 1} + M.real {0} * (2 * quote n * (1 - ratio n)) := by
  simp only [payoff, Pi.add_apply]
  rw [integral_add ((integrable_const _).indicator (measurableSet_singleton _))
    ((integrable_const _).indicator (measurableSet_singleton _)),
    integral_indicator (measurableSet_singleton _), integral_indicator (measurableSet_singleton _),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]

theorem martingale_iff :
    (∀ n, Martingale (asset n) information M) ↔
      ∀ n, M.real {n + 1} = quote n * (1 - 2 * M.real {0} * (1 - ratio n)) := by
  constructor
  · intro h n
    have he := (h n).setIntegral_eq (show 0 ≤ (1 : ℕ) by decide) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at he
    change (∫ ω, quote n ∂M) = ∫ ω, payoff n ω ∂M at he
    rw [mean_payoff, integral_const, probReal_univ, one_smul] at he
    linarith
  · intro h
    refine martingale_of_integral_eventIncrements_eq_zero adapted ?_ ?_
    · intro n t
      unfold asset
      split
      · exact integrable_const _
      · exact integrable_payoff n
    · rintro _ ⟨n, s, t, hst, A, hA, rfl⟩
      by_cases hs : s = 0
      · subst s
        rw [integral_indicator (information.le 0 _ hA)]
        have hA' : MeasurableSet[⊥] A := hA
        rcases MeasurableSpace.measurableSet_bot_iff.mp hA' with rfl | rfl
        · simp
        rw [setIntegral_univ]
        by_cases ht : t = 0
        · simp [ht]
        rw [show asset n t = payoff n by simp [asset, ht],
          show asset n 0 = (fun _ ↦ quote n) from rfl]
        rw [integral_sub (integrable_payoff n) (integrable_const _), mean_payoff,
          integral_const, probReal_univ, one_smul, h]
        ring
      · have ht : t ≠ 0 := by omega
        simp [asset, hs, ht]

/-- Every mixture is a common martingale law. -/
theorem blend_martingale {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ n, Martingale (asset n) information (blend t) := by
  have := probability_blend ht
  apply martingale_iff.mpr
  intro n
  rw [blend_real ht, blend_real ht, law_zero, law_succ, tail_zero, tail_succ]
  ring

/-- The reference law itself prices the market. -/
theorem law_martingale : ∀ n, Martingale (asset n) information law := by
  apply martingale_iff.mpr
  intro n
  rw [law_succ, law_zero]
  ring

/-- The upper bound follows from all the state probabilities being nonnegative. -/
theorem upper (hm : ∀ n, Martingale (asset n) information M) : M.real {0} ≤ 1 / 2 := by
  have ht : Tendsto (fun n ↦ 1 - 2 * M.real {0} * (1 - ratio n)) atTop
      (𝓝 (1 - 2 * M.real {0} * (1 - 0))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub ratio_zero))
  have h := ge_of_tendsto' ht (b := 0) fun n ↦ by
    apply nonneg_of_mul_nonneg_right _ (quote_pos n)
    rw [← martingale_iff.mp hm n]
    exact measureReal_nonneg
  linarith

/-- The state-zero price determines every other state price. -/
theorem eq_of_zero {N : Measure ℕ} [IsProbabilityMeasure N]
    (hm : ∀ n, Martingale (asset n) information M)
    (hn : ∀ n, Martingale (asset n) information N)
    (he : M.real {0} = N.real {0}) : M = N := by
  apply ext_iff_measureReal_singleton.mpr
  intro i
  cases i with
  | zero => exact he
  | succ n => rw [martingale_iff.mp hm n, martingale_iff.mp hn n, he]

/-- The possible prices of one unit in state zero form a half-open interval. -/
theorem prices :
    {a : ℝ | ∃ M : Measure ℕ, IsProbabilityMeasure M ∧ M ≪ law ∧ law ≪ M ∧
      (∀ n, Martingale (asset n) information M) ∧ M.real {0} = a} = Ioc 0 (1 / 2) := by
  ext a
  constructor
  · rintro ⟨M, hM, _, hac, hm, rfl⟩
    refine ⟨ENNReal.toReal_pos ?_ (measure_ne_top M _), upper hm⟩
    intro h
    exact (law_pos 0).ne' (by simp [measureReal_def, hac h])
  · rintro ⟨h, h'⟩
    have ht : 2 * a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨_, probability_blend ht, absolutelyContinuous_law _, law_ac_blend (by linarith),
      blend_martingale ht, ?_⟩
    rw [blend_real ht, law_zero, tail_zero]
    ring

end

end MathEconLib.Examples.RareClaims
