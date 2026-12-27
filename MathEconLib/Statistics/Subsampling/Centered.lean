/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.Subsampling.Asymptotic
public import MathEconLib.Statistics.EmpiricalQuantileContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Subsampling intervals centered at the full-sample estimator

For a measurable real estimator, the feasible block absolute error differs from
its population-centered counterpart by at most the scaled full-sample error.
Weak convergence gives tightness, and a vanishing ratio of normalizations makes
this perturbation negligible. A continuous smallest quantile crossing then
provides asymptotic lower coverage for intervals in the estimator's original units.
The conclusion is at least the nominal level in the limit, not convergence to it.
This specializes the subsampling method of Politis and Romano (1994) to real
absolute-error roots with iid sampling in the all-subsets wrapper. The general
count interface also supports other designs. Studentization and dependent-data
results from the source are outside this module's scope.

## References

Dimitris N. Politis and Joseph P. Romano (1994), *Large Sample Confidence Regions
Based on Subsamples under Minimal Assumptions*, Annals of Statistics **22**(4),
2031–2050. [DOI: 10.1214/aos/1176325770](https://doi.org/10.1214/aos/1176325770).
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace MathEconLib.Statistics.Subsampling

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- The absolute estimation error, with its sample-size normalization. -/
def absoluteRoot (estimate : (n : ℕ) → (Fin n → E) → ℝ)
    (a : ℕ → ℝ) (θ : ℝ) : Root E :=
  fun n x => a n * |estimate n x - θ|

/-- Feasible block absolute errors centered at the full-sample estimator. -/
def centeredScore (P : Sample Ω E)
    (estimate : (n : ℕ) → (Fin n → E) → ℝ) (a : ℕ → ℝ)
    (n b : ℕ) (ω : Ω) (s : AllSubsets.Subset n b) : ℝ :=
  a b * |estimate b (P.block ω s) - estimate n (P.data n ω)|

/-- The radius of the centered subsampling interval in the original units. -/
def centeredRadius (P : Sample Ω E)
    (estimate : (n : ℕ) → (Fin n → E) → ℝ) (a : ℕ → ℝ)
    (n b : ℕ) (p : ℝ) (ω : Ω) : ℝ :=
  Quantile.empiricalCutoff (centeredScore P estimate a n b ω) p / a n

/-- Measurability of the population-centered absolute-error root. -/
theorem measurable_absoluteRoot
    (estimate : (n : ℕ) → (Fin n → E) → ℝ)
    (hmeas : ∀ n, Measurable (estimate n)) (a : ℕ → ℝ) (θ : ℝ) :
    ∀ n, Measurable (absoluteRoot estimate a θ n) := by
  intro n
  exact measurable_const.mul (continuous_abs.measurable.comp ((hmeas n).sub measurable_const))

/-- The reverse triangle inequality bounds the centering error by one
common multiple of the full-sample absolute-error root. -/
theorem centeredScore_error (x y θ : ℝ) {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    abs (d * |y - θ| - d * |y - x|) ≤ (d / a) * (a * |x - θ|) := by
  have htri := abs_abs_sub_abs_le_abs_sub (y - θ) (y - x)
  rw [show y - θ - (y - x) = x - θ by ring] at htri
  rw [← mul_sub, abs_mul, abs_of_nonneg hd]
  calc
    _ ≤ d * |x - θ| := mul_le_mul_of_nonneg_left htri hd
    _ = _ := by field_simp

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)]

/-- Radius for any block design, given the full estimate and the array of
block estimates. The two scales apply to the full and block estimates. -/
def intervalRadius {I : Type*} [Fintype I] (x : ℝ) (y : I → ℝ) (a d p : ℝ) : ℝ :=
  Quantile.empiricalCutoff (fun i => d * |y i - x|) p / a

/-- The radius is measurable for every finite collection of measurable estimates. -/
theorem measurable_intervalRadius {I : Type*} [Fintype I] [Nonempty I]
    {x : Ω → ℝ} {y : Ω → I → ℝ} (hx : Measurable x)
    (hy : ∀ i, Measurable fun ω => y ω i) (a d : ℝ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    Measurable fun ω => intervalRadius (x ω) (y ω) a d p :=
  (Quantile.measurable_empiricalCutoff (z := fun ω i => d * |y ω i - x ω|) hp hp1
    (fun i => measurable_const.mul (continuous_abs.measurable.comp ((hy i).sub hx)))).div_const a

/-- The all-subsets interval radius is a statistic of the original sample. -/
theorem measurable_centeredRadius (P : Sample Ω E)
    (estimate : (n : ℕ) → (Fin n → E) → ℝ) (hmeas : ∀ n, Measurable (estimate n))
    (a : ℕ → ℝ) {n b : ℕ} (hfit : b ≤ n) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    Measurable (centeredRadius P estimate a n b p) := by
  let _ := subsets_nonempty hfit
  exact measurable_intervalRadius
    (x := fun ω => estimate n (P.data n ω))
    (y := fun ω s => estimate b (P.block (n := n) ω s))
    ((hmeas n).comp (Measurable.of_eval fun i => P.measurable i.val))
    (fun s => (hmeas b).comp
      (Measurable.of_eval fun i => P.measurable (AllSubsets.enum s i).val.val))
    (a n) (a b) hp hp1

/-- Tightness and a vanishing scale ratio establish the generic stability
condition for full-sample centering. Block growth suffices; fit, a vanishing
sampling fraction, and blockwise independence are not required here. -/
theorem centered_approximates (P : Sample Ω E)
    (estimate : (n : ℕ) → (Fin n → E) → ℝ)
    (hmeas : ∀ n, Measurable (estimate n)) (a : ℕ → ℝ) (θ : ℝ)
    {b : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < a n)
    (hratio : Tendsto (fun n => a (b n) / a n) atTop (𝓝 0))
    (F : ProbabilityMeasure ℝ)
    (hweak : Tendsto (rootLaw P (absoluteRoot estimate a θ)
      (measurable_absoluteRoot estimate hmeas a θ)) atTop (𝓝 F))
    (T : (n : ℕ) → Ω → ι n → ℝ) :
    Approximates P.μ (fun n ω i => a (b n) * |T n ω i - θ|)
      (fun n ω i => a (b n) * |T n ω i - estimate n (P.data n ω)|) := by
  intro t ht γ hγ
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact Eventually.of_forall (fun _ => hr.trans_le measureReal_nonneg)
  · intro ε hε
    obtain ⟨M, hM⟩ := upper_tight_of_tendsto_probabilityMeasure _ F hweak
      (ε / 2) (half_pos hε)
    have hlim : Tendsto (fun n => (a (b n) / a n) * M) atTop (𝓝 0) := by
      simpa using hratio.mul_const M
    have hsmall : ∀ᶠ n in atTop, (a (b n) / a n) * M < t :=
      hlim.eventually (gt_mem_nhds ht)
    filter_upwards [hM, hpos, hb.eventually hpos, hsmall] with n hn han hab hsn
    have hsubset : {ω | γ ≤ badFraction
        (fun i => a (b n) * |T n ω i - θ|)
        (fun i => a (b n) * |T n ω i - estimate n (P.data n ω)|) t} ⊆
        {ω | M < absoluteRoot estimate a θ n (P.data n ω)} := by
      intro ω hω
      by_contra h
      have hroot : absoluteRoot estimate a θ n (P.data n ω) ≤ M := le_of_not_gt h
      have herr : ∀ i, abs (a (b n) * |T n ω i - θ| -
          a (b n) * |T n ω i - estimate n (P.data n ω)|) ≤ t := by
        intro i
        exact (centeredScore_error _ _ _ han hab.le).trans
          ((mul_le_mul_of_nonneg_left hroot (div_nonneg hab.le han.le)).trans hsn.le)
      simp only [Set.mem_ofPred_eq] at hω
      rw [badFraction_zero herr] at hω
      exact (not_le_of_gt hγ) hω
    have htail : P.μ.real {ω | M < absoluteRoot estimate a θ n (P.data n ω)} ≤ ε / 2 := by
      rw [rootLaw_apply P (absoluteRoot estimate a θ)
        (measurable_absoluteRoot estimate hmeas a θ) n (A := {x | M < x})
        measurableSet_Ioi] at hn
      exact hn
    exact ((measureReal_mono hsubset).trans htail).trans_lt (half_lt_self hε)

/-- Count control and block growth bound the outer probability of a centered
interval miss. No measurability of the block estimates `T` is needed. Thus the
bound also controls inner coverage, even for a nonmeasurable interval event. -/
theorem centered_miss_of_counts (P : Sample Ω E)
    (estimate : (n : ℕ) → (Fin n → E) → ℝ)
    (hmeas : ∀ n, Measurable (estimate n)) (a : ℕ → ℝ) (θ : ℝ)
    {b : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < a n)
    (hratio : Tendsto (fun n => a (b n) / a n) atTop (𝓝 0))
    (F : ProbabilityMeasure ℝ)
    (hweak : Tendsto (rootLaw P (absoluteRoot estimate a θ)
      (measurable_absoluteRoot estimate hmeas a θ)) atTop (𝓝 F))
    (T : (n : ℕ) → Ω → ι n → ℝ) (hne : ∀ᶠ n in atTop, Nonempty (ι n))
    (hcounts : ControlsCounts P.μ (fun n ω i => a (b n) * |T n ω i - θ|)
      (fun n => rootLaw P (absoluteRoot estimate a θ)
        (measurable_absoluteRoot estimate hmeas a θ) (b n)))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      P.μ.real {ω |
        intervalRadius (estimate n (P.data n ω)) (T n ω) (a n) (a (b n)) p <
          |estimate n (P.data n ω) - θ|} ≤ 1 - p + ε := by
  intro ε hε
  let R := absoluteRoot estimate a θ
  have hR := measurable_absoluteRoot estimate hmeas a θ
  have hcal := transfer P.μ (fun n ω => R n (P.data n ω))
    (fun n => (hR n).comp (Measurable.of_eval fun i => P.measurable i.val))
    _ _ hne (rootLaw P R hR) (fun n => rootLaw P R hR (b n)) F
    (fun n _ => rootLaw_apply P R hR n measurableSet_Iic)
    hweak (hweak.comp hb) hcounts
    (centered_approximates P estimate hmeas a θ hb hpos hratio F hweak T)
    hp0 hp1 hq hcont ε hε
  filter_upwards [hcal, hpos] with n hn han
  convert hn using 1
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, intervalRadius, R, absoluteRoot, div_lt_iff₀ han,
    mul_comm]

/-- A lower bound on the outer measure of centered interval coverage, retained
for compatibility. For arbitrary, possibly nonmeasurable block estimates, use
`centered_miss_of_counts`, whose upper bound on outer miss is stronger. If the
radius is measurable, this conclusion is an ordinary coverage guarantee. -/
theorem centered_coverage_of_counts (P : Sample Ω E)
    (estimate : (n : ℕ) → (Fin n → E) → ℝ)
    (hmeas : ∀ n, Measurable (estimate n)) (a : ℕ → ℝ) (θ : ℝ)
    {b : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < a n)
    (hratio : Tendsto (fun n => a (b n) / a n) atTop (𝓝 0))
    (F : ProbabilityMeasure ℝ)
    (hweak : Tendsto (rootLaw P (absoluteRoot estimate a θ)
      (measurable_absoluteRoot estimate hmeas a θ)) atTop (𝓝 F))
    (T : (n : ℕ) → Ω → ι n → ℝ) (hne : ∀ᶠ n in atTop, Nonempty (ι n))
    (hcounts : ControlsCounts P.μ (fun n ω i => a (b n) * |T n ω i - θ|)
      (fun n => rootLaw P (absoluteRoot estimate a θ)
        (measurable_absoluteRoot estimate hmeas a θ) (b n)))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      p - ε ≤ P.μ.real {ω | |estimate n (P.data n ω) - θ| ≤
        intervalRadius (estimate n (P.data n ω)) (T n ω) (a n) (a (b n)) p} := by
  intro ε hε
  have hmiss := centered_miss_of_counts P estimate hmeas a θ hb hpos hratio F hweak
    T hne hcounts hp0 hp1 hq hcont ε hε
  filter_upwards [hmiss] with n hn
  let A := {ω | |estimate n (P.data n ω) - θ| ≤
    intervalRadius (estimate n (P.data n ω)) (T n ω) (a n) (a (b n)) p}
  have hsum := measureReal_union_le (μ := P.μ) A Aᶜ
  rw [Set.union_compl_self, probReal_univ] at hsum
  have hmiss' : P.μ.real Aᶜ ≤ 1 - p + ε := by
    simpa only [A, Set.compl_ofPred, not_le] using hn
  change p - ε ≤ P.μ.real A
  linarith

/-- All-subsets centered intervals have asymptotic coverage at least `p`.
The interval radius is the feasible block quantile divided by the full-sample
normalization, so this conclusion is in the estimator's original units. -/
theorem centered_interval_coverage (P : Sample Ω E)
    (estimate : (n : ℕ) → (Fin n → E) → ℝ)
    (hmeas : ∀ n, Measurable (estimate n)) (a : ℕ → ℝ) (θ : ℝ)
    {b : ℕ → ℕ} (hb : BlockRate b)
    (hpos : ∀ᶠ n in atTop, 0 < a n)
    (hratio : Tendsto (fun n => a (b n) / a n) atTop (𝓝 0))
    (F : ProbabilityMeasure ℝ)
    (hweak : Tendsto (rootLaw P (absoluteRoot estimate a θ)
      (measurable_absoluteRoot estimate hmeas a θ)) atTop (𝓝 F))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      p - ε ≤ P.μ.real {ω | |estimate n (P.data n ω) - θ| ≤
        centeredRadius P estimate a n (b n) p ω} :=
  centered_coverage_of_counts P estimate hmeas a θ hb.grow hpos hratio F hweak
    (fun n ω s => estimate (b n) (P.block (n := n) ω s))
    (Eventually.of_forall fun n => subsets_nonempty (hb.fit n))
    (controlsCounts_iid P (absoluteRoot estimate a θ)
      (measurable_absoluteRoot estimate hmeas a θ) hb) hp0 hp1 hq hcont

end MathEconLib.Statistics.Subsampling
