/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.EmpiricalProcess.Centered
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FunProp

/-!
# A functional CLT for interval-outcome regression moments

Victor Chernozhukov, Han Hong and Elie Tamer, *Estimation and Confidence Regions for Parameter
Sets in Econometric Models*, Econometrica 75 (2007), 1243–1284,
[DOI](https://doi.org/10.1111/j.1468-0262.2007.00794.x), motivate the paired
moments `(L - β'X) Zⱼ` and `(β'X - U) Zⱼ`. See Example 2, p. 7 of their
[MIT working paper 06-18B](https://hdl.handle.net/1721.1/63545).

Stacking `Zⱼ L`, `Zⱼ U`, and `Zⱼ Xₖ` turns both moments into linear readings
of one finite-dimensional observation. Joint iid sampling and a finite second
moment of this feature vector give a uniform-norm Gaussian limit jointly over
all instruments, both inequalities, and any compact continuously parametrized
set of regression coefficients. No independence within an observation is used.

For the economic interpretation, nonnegative instruments and conditional mean
bounds imply the population inequalities. These economic restrictions are
separate from the sampling assumptions of the process CLT proved here.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Examples.Econometrics.CHT.IntervalRegression

open MeasureTheory ProbabilityTheory Filter
open MathEconLib.Statistics.EmpiricalProcess
open scoped Topology BigOperators

/-- Each instrument contributes two outcome products and all regressor products. -/
abbrev Features (d m : ℕ) := EuclideanSpace ℝ (Fin m × (Bool ⊕ Fin d))

/-- The products needed by the moment inequalities, before taking expectations. -/
def stack {d m : ℕ} (lower upper : ℝ) (x : Fin d → ℝ) (z : Fin m → ℝ) :
    Features d m :=
  WithLp.toLp 2 fun q => z q.1 * Sum.elim (fun b => if b then upper else lower) x q.2

/-- Observed lower outcome, upper outcome, regressors, and instruments. -/
abbrev Observation (d m : ℕ) := ℝ × ℝ × (Fin d → ℝ) × (Fin m → ℝ)

/-- Construct the entire feature vector from one economic observation. -/
def observationFeatures {d m : ℕ} (y : Observation d m) : Features d m :=
  stack y.1 y.2.1 y.2.2.1 y.2.2.2

theorem observationFeatures_continuous {d m : ℕ} :
    Continuous (observationFeatures (d := d) (m := m)) := by
  unfold observationFeatures stack
  apply (PiLp.continuous_toLp 2 (fun _ : Fin m × (Bool ⊕ Fin d) => ℝ)).comp
  apply continuous_pi
  rintro ⟨j, b | k⟩
  · cases b <;> dsimp <;> fun_prop
  · dsimp
    fun_prop

/-- Read a single coordinate of the stacked observation. -/
def coordinate {d m : ℕ} (q : Fin m × (Bool ⊕ Fin d)) : Features d m →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ => ℝ) q

/-- `false` is the lower inequality and `true` is the upper inequality.
Both use the convention that a feasible population moment is nonpositive. -/
def reading {d m : ℕ} (β : Fin d → ℝ) (j : Fin m) (upperSide : Bool) :
    Features d m →L[ℝ] ℝ :=
  if upperSide then
    (∑ k, β k • coordinate (j, Sum.inr k)) - coordinate (j, Sum.inl true)
  else
    coordinate (j, Sum.inl false) - ∑ k, β k • coordinate (j, Sum.inr k)

/-- The lower linear reading is exactly the instrument-weighted lower residual. -/
theorem reading_stack_lower {d m : ℕ} (β x : Fin d → ℝ) (z : Fin m → ℝ)
    (lower upper : ℝ) (j : Fin m) :
    reading β j false (stack lower upper x z) = (lower - ∑ k, β k * x k) * z j := by
  rw [sub_mul, Finset.sum_mul]
  simp [reading, coordinate, stack, mul_comm, mul_left_comm]

/-- The upper reading has the opposite residual sign. -/
theorem reading_stack_upper {d m : ℕ} (β x : Fin d → ℝ) (z : Fin m → ℝ)
    (lower upper : ℝ) (j : Fin m) :
    reading β j true (stack lower upper x z) = (∑ k, β k * x k - upper) * z j := by
  rw [sub_mul, Finset.sum_mul]
  simp [reading, coordinate, stack, mul_comm, mul_left_comm]

variable {T : Type*} [TopologicalSpace T] {d m : ℕ}

/-- Index all instruments and both sides together with the coefficient parameter. -/
def readings (β : C(T, Fin d → ℝ)) :
    C(T × (Fin m × Bool), Features d m →L[ℝ] ℝ) where
  toFun t := reading (β t.1) t.2.1 t.2.2
  continuous_toFun := by
    apply continuous_prod_of_discrete_right.mpr
    rintro ⟨j, b⟩
    cases b <;> simp only [reading, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

variable [CompactSpace T]

/-- All the raw moment readings form one continuous path. -/
def momentPaths (β : C(T, Fin d → ℝ)) :
    Features d m →L[ℝ] C(T × (Fin m × Bool), ℝ) :=
  pathOperator (readings β)

omit [CompactSpace T] in
/-- Point evaluation connects the path-valued observation to the economic moment. -/
theorem momentPaths_stack_lower (β : C(T, Fin d → ℝ))
    (x : Fin d → ℝ) (z : Fin m → ℝ) (lower upper : ℝ) (t : T) (j : Fin m) :
    momentPaths β (stack lower upper x z) (t, j, false) =
      (lower - ∑ k, β t k * x k) * z j :=
  reading_stack_lower (β t) x z lower upper j

variable {Ω : Type*} [MeasurableSpace Ω] (W : ℕ → Ω → Features d m)
    (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Centering and sampling commute with the linear moment-path map. -/
theorem empirical_momentPaths_eq (β : C(T, Fin d → ℝ))
    (hLp : MemLp (W 0) 2 μ) (n : ℕ) (ω : Ω) :
    empirical (fun i ω => momentPaths β (W i ω)) μ n ω =
      momentPaths β (empirical W μ n ω) := by
  have hi := (momentPaths β).integral_comp_comm (hLp.integrable (by norm_num))
  have hc : center (fun i ω => momentPaths β (W i ω)) μ =
      fun i ω => momentPaths β (center W μ i ω) := by
    funext i ω
    simp only [center, hi, map_sub]
  unfold empirical
  rw [hc]
  exact normalized_operator (momentPaths β) (center W μ) n ω

/-- A joint functional CLT from iid stacked features with finite second moment.
The limit identifies every continuous linear contrast of the whole moment path,
including contrasts involving different instruments and different inequalities. -/
theorem momentPaths_clt (β : C(T, Fin d → ℝ))
    (hLp : MemLp (W 0) 2 μ) (hi : iIndepFun W μ)
    (hd : ∀ i, IdentDistrib (W i) (W 0) μ μ) :
    ∃ Q : ProbabilityMeasure (Features d m),
      TendstoInDistribution (empirical (fun i ω => momentPaths β (W i ω)) μ)
        atTop (momentPaths β) (fun _ => μ) (Q : Measure (Features d m)) ∧
      ∀ L : C(T × (Fin m × Bool), ℝ) →L[ℝ] ℝ,
        (Q.map (momentPaths β)).map L = projectedGaussian W μ (L.comp (momentPaths β)) := by
  obtain ⟨Q, hQ, hproj⟩ := empirical_clt W μ hLp hi hd
  refine ⟨Q, ?_, operator_projection_law Q _ hproj (momentPaths β)⟩
  have he : empirical (fun i ω => momentPaths β (W i ω)) μ =
      fun n ω => momentPaths β (empirical W μ n ω) := by
    funext n ω
    exact empirical_momentPaths_eq W μ β hLp n ω
  rw [he]
  exact hQ.continuous_comp (momentPaths β).continuous

/-- Primitive iid economic observations imply the functional CLT. The moment
condition is on the products used in the regression moments; separate second
moments of the raw regressors and instruments would not suffice. -/
theorem regression_clt (Y : ℕ → Ω → Observation d m) (β : C(T, Fin d → ℝ))
    (hLp : MemLp (observationFeatures ∘ Y 0) 2 μ) (hi : iIndepFun Y μ)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) :
    ∃ Q : ProbabilityMeasure (Features d m),
      TendstoInDistribution
        (empirical (fun i ω => momentPaths β (observationFeatures (Y i ω))) μ)
        atTop (momentPaths β) (fun _ => μ) (Q : Measure (Features d m)) ∧
      ∀ L : C(T × (Fin m × Bool), ℝ) →L[ℝ] ℝ,
        (Q.map (momentPaths β)).map L =
          projectedGaussian (fun i => observationFeatures ∘ Y i) μ
            (L.comp (momentPaths β)) := by
  have hm := (observationFeatures_continuous (d := d) (m := m)).measurable
  exact momentPaths_clt (fun i => observationFeatures ∘ Y i) μ β hLp
    (hi.comp (fun _ => observationFeatures) (fun _ => hm)) (fun i => (hd i).comp hm)

end MathEconLib.Examples.Econometrics.CHT.IntervalRegression
