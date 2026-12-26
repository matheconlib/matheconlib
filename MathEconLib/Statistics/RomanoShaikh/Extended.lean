/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.RomanoShaikh.Coverage
public import Mathlib.Order.WithBot

/-! # Extended candidate cutoffs

Candidate sets may have unbounded scores. A candidate with no finite empirical
CDF crossing receives cutoff `⊤`. Only the true-set supremum must be finite and
measurable. Coverage is stated as an outer miss bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace MathEconLib.Statistics.RomanoShaikh.Extended

variable {ι Θ Ω E D : Type*} [Fintype ι]

/-- Empirical probability that all candidate scores lie below a real threshold. -/
def candidateCDF (Z : ι → Θ → ℝ) (K : Set Θ) (x : ℝ) : ℝ := by
  classical
  exact (∑ i, if ∀ θ ∈ K, Z i θ ≤ x then (1 : ℝ) else 0) / Fintype.card ι

/-- No finite crossing means an infinite critical value. -/
def candidateCutoff (Z : ι → Θ → ℝ) (K : Set Θ) (p : ℝ) : WithTop ℝ := by
  classical
  exact if h : {x | p ≤ candidateCDF Z K x}.Nonempty then
    ↑(sInf {x | p ≤ candidateCDF Z K x}) else ⊤

lemma candidateCDF_anti (Z : ι → Θ → ℝ) {I K : Set Θ} (hIK : I ⊆ K) (x : ℝ) :
    candidateCDF Z K x ≤ candidateCDF Z I x := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hk hi
  · exact le_rfl
  · exact (hi (fun θ hθ => hk θ (hIK hθ))).elim
  · exact zero_le_one
  · exact le_rfl

lemma candidateCDF_eq (Z : ι → Θ → ℝ) (I : Set Θ) (hne : I.Nonempty)
    (hbd : ∀ i, BddAbove (Z i '' I)) (x : ℝ) :
    candidateCDF Z I x = Quantile.empiricalCDF (fun i => sSup (Z i '' I)) x := by
  classical
  have he : ∀ i, (∀ θ ∈ I, Z i θ ≤ x) ↔ sSup (Z i '' I) ≤ x := by
    intro i
    constructor
    · intro h
      exact csSup_le (hne.image _) (by rintro _ ⟨θ, hθ, rfl⟩; exact h θ hθ)
    · intro h θ hθ
      exact (le_csSup (hbd i) (mem_image_of_mem _ hθ)).trans h
  simp only [candidateCDF, Quantile.empiricalCDF, he]

lemma oracle_le_candidate (Z : ι → Θ → ℝ) (I K : Set Θ)
    (hne : I.Nonempty) (hbd : ∀ i, BddAbove (Z i '' I)) (hIK : I ⊆ K)
    {p : ℝ} (hp : 0 < p) :
    (↑(Quantile.empiricalCutoff (fun i => sSup (Z i '' I)) p) : WithTop ℝ) ≤
      candidateCutoff Z K p := by
  classical
  unfold candidateCutoff
  split_ifs with h
  · apply WithTop.coe_le_coe.mpr
    apply le_csInf h
    intro x hx
    apply Quantile.cutoff_le (Quantile.empiricalCDF_crossing_bddBelow _ hp)
    rw [← candidateCDF_eq Z I hne hbd x]
    exact hx.trans (candidateCDF_anti Z hIK x)
  · exact le_top

lemma candidateCutoff_eq [Nonempty ι] (Z : ι → Θ → ℝ) (I : Set Θ)
    (hne : I.Nonempty) (hbd : ∀ i, BddAbove (Z i '' I)) {p : ℝ} (hp : p ≤ 1) :
    candidateCutoff Z I p =
      (↑(Quantile.empiricalCutoff (fun i => sSup (Z i '' I)) p) : WithTop ℝ) := by
  classical
  have he : candidateCDF Z I = Quantile.empiricalCDF (fun i => sSup (Z i '' I)) :=
    funext (candidateCDF_eq Z I hne hbd)
  simp only [candidateCutoff, he,
    dite_eq_left (Quantile.empiricalCDF_crossing_nonempty _ hp),
    Quantile.empiricalCutoff, Quantile.cutoff]

variable [MeasurableSpace Ω] [MeasurableSpace E]

/-- Regularity only on the true set, with no candidate boundedness premise. -/
structure OracleRegular (T : Score E Θ) (I : Set Θ) : Prop where
  nonempty : I.Nonempty
  bounded : ∀ n x, BddAbove (T n x '' I)
  measurable : ∀ n, Measurable (supremum T I n)

/-- Extended cutoff computed from every unordered subsample. -/
def critical (P : Sample Ω E) (T : Score E Θ) (n b : ℕ) (p : ℝ)
    (ω : Ω) (K : Set Θ) : WithTop ℝ :=
  candidateCutoff (fun s : Subsampling.AllSubsets.Subset n b => T b (P.block ω s)) K p

/-- On the true set the extended cutoff equals the existing real oracle cutoff. -/
lemma critical_eq_oracle (P : Sample Ω E) (T : Score E Θ) (I : Set Θ)
    (h : OracleRegular T I) {n b : ℕ} (hfit : b ≤ n) {p : ℝ} (hp : p ≤ 1)
    (ω : Ω) : critical P T n b p ω I =
      (↑(RomanoShaikh.critical P T n b p ω I) : WithTop ℝ) := by
  let _ := subsets_nonempty hfit
  exact candidateCutoff_eq _ I h.nonempty (fun s => h.bounded b (P.block ω s)) hp

/-- Every candidate containing the true set dominates its finite oracle cutoff. -/
lemma oracle_critical_le (P : Sample Ω E) (T : Score E Θ) (I K : Set Θ)
    (h : OracleRegular T I) {n b : ℕ} {p : ℝ} (hp : 0 < p)
    (ω : Ω) (hIK : I ⊆ K) :
    (↑(RomanoShaikh.critical P T n b p ω I) : WithTop ℝ) ≤ critical P T n b p ω K := by
  exact oracle_le_candidate _ I K h.nonempty (fun s => h.bounded b (P.block ω s)) hIK hp

/-- Step-down intersection with finite scores and extended cutoffs. -/
def region (P : Sample Ω E) (T : Score E Θ) (n b : ℕ) (p : ℝ) (ω : Ω) : Set Θ :=
  finalRegion (fun ω θ => (↑(observed P T n ω θ) : WithTop ℝ))
    (critical P T n b p) (fun _ => Set.univ) ω

lemma miss_subset (P : Sample Ω E) (T : Score E Θ) (I : Set Θ)
    (h : OracleRegular T I) {n b : ℕ} (hfit : b ≤ n) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) :
    {ω | ¬ I ⊆ region P T n b p ω} ⊆ exceedance P (supremum T I) n b p := by
  let _ := subsets_nonempty hfit
  have hm : ∀ ω K, I ⊆ K → critical P T n b p ω I ≤ critical P T n b p ω K := by
    intro ω K hIK
    unfold critical
    rw [candidateCutoff_eq _ I h.nonempty (fun s => h.bounded b (P.block ω s)) hp1]
    exact oracle_le_candidate _ I K h.nonempty (fun s => h.bounded b (P.block ω s)) hIK hp
  intro ω hw
  change ¬ I ⊆ finalRegion _ _ _ ω at hw
  have hw' : ω ∈ {ω | ∃ j θ, θ ∈ I ∧ θ ∉ stages
      (fun ω θ => (↑(observed P T n ω θ) : WithTop ℝ))
      (critical P T n b p) (fun _ => Set.univ) ω j} := by
    rw [← finalRegion_error_eq]
    exact hw
  obtain ⟨θ, hθ, hgt⟩ := error_subset_univ _ _ I hm hw'
  unfold critical at hgt
  rw [candidateCutoff_eq _ I h.nonempty (fun s => h.bounded b (P.block ω s)) hp1] at hgt
  have hreal := WithTop.coe_lt_coe.mp hgt
  exact hreal.trans_le (le_csSup (h.bounded n (P.data n ω)) (mem_image_of_mem _ hθ))

/-- Pointwise miss control with boundedness required only on the true set. -/
theorem pointwise (P : Sample Ω E) (T : Score E Θ) (I : Set Θ)
    (h : OracleRegular T I) {b : ℕ → ℕ} (hb : BlockRate b)
    (F : ProbabilityMeasure ℝ)
    (hweak : Tendsto (rootLaw P (supremum T I) h.measurable) atTop (𝓝 F))
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      P.μ.real {ω | ¬ I ⊆ region P T n (b n) p ω} ≤ 1 - p + ε := by
  intro ε hε
  filter_upwards [pointwise_calibration P (supremum T I) h.measurable hb F hweak
    hp hp1 hq hcont ε hε] with n hn
  exact (measureReal_mono (miss_subset P T I h (hb.fit n) hp hp1.le)).trans hn

/-- Uniform miss control under the actual true-set oracle CDF comparison. -/
theorem uniform (P : D → Sample Ω E) (T : Score E Θ) (I : D → Set Θ)
    (h : ∀ d, OracleRegular T (I d)) {b : ℕ → ℕ} (hb : BlockRate b)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hdom : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ d x,
      (rootLaw (P d) (supremum T (I d)) (h d).measurable (b n) : Measure ℝ).real (Iic x) ≤
      (rootLaw (P d) (supremum T (I d)) (h d).measurable n : Measure ℝ).real (Iic x) + δ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d,
      (P d).μ.real {ω | ¬ I d ⊆ region (P d) T n (b n) p ω} ≤ 1 - p + ε := by
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := uniform_calibration (Ω := Ω) (E := E) hb hp hp1 ε hε
  filter_upwards [he, hdom δ hδ] with n hn hd d
  exact (measureReal_mono (miss_subset (P d) T (I d) (h d) (hb.fit n) hp hp1.le)).trans
    (hn (P d) (supremum T (I d)) (h d).measurable (hd d))

end MathEconLib.Statistics.RomanoShaikh.Extended
