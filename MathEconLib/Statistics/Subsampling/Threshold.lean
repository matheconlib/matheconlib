/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Tactic.Linarith

/-!
# Population thresholds for one-sided subsampling bounds

For weak convergence, use open and closed half-lines just below the first
quantile crossing. Under one-sided CDF domination a lower quantile of the
block distribution supplies the threshold, including for discrete laws.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace MathEconLib.Statistics.Subsampling

/-- The first CDF crossing exists and the strict lower tail there is at most the target. -/
lemma exists_least_threshold (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ c : ℝ, μ.real (Iio c) ≤ r ∧ IsLeast {x | r ≤ μ.real (Iic x)} c := by
  let f := cdf μ
  let S : Set ℝ := {x | r ≤ f x}
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hr0)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hr1)).exists
  have hne : S.Nonempty := ⟨b, hb.le⟩
  have hbd : BddBelow S := ⟨a, fun x hx => by
    by_contra h
    have := (monotone_cdf μ) (le_of_not_ge h)
    change r ≤ f x at hx
    change f a < r at ha
    change f x ≤ f a at this
    linarith⟩
  let c := sInf S
  have hl : ∀ x < c, f x < r := by
    intro x hx
    by_contra h
    have := csInf_le hbd (show x ∈ S from le_of_not_gt h)
    exact (not_le_of_gt hx) this
  have hu : ∀ x > c, r ≤ f x := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne hx
    exact hy.trans ((monotone_cdf μ) hyx.le)
  have hc : r ≤ f c := ge_of_tendsto
    ((f.right_continuous c).mono Ioi_subset_Ici_self)
    (by filter_upwards [self_mem_nhdsWithin] with x hx using hu x hx)
  have hleft : Function.leftLim f c ≤ r := le_of_tendsto
    ((monotone_cdf μ).tendsto_leftLim c)
    (by filter_upwards [self_mem_nhdsWithin] with x hx using (hl x hx).le)
  have hleast : IsLeast S c := ⟨hc, fun _ hx => csInf_le hbd hx⟩
  refine ⟨c, ?_, by simpa only [S, f, cdf_eq_real] using hleast⟩
  rw [measureReal_def, ← measure_cdf μ, (cdf μ).measure_Iio (tendsto_cdf_atBot μ), sub_zero]
  exact ENNReal.toReal_le_of_le_ofReal hr0.le (ENNReal.ofReal_le_ofReal hleft)

/-- A population quantile brackets a level even when the distribution has atoms. -/
lemma exists_threshold (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ c : ℝ, μ.real (Iio c) ≤ r ∧ r ≤ μ.real (Iic c) := by
  obtain ⟨c, hlt, hle⟩ := exists_least_threshold μ hr0 hr1
  exact ⟨c, hlt, hle.1⟩

/-- One-sided CDF approximation yields a common population threshold. -/
lemma uniform_threshold (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    {ε p : ℝ} (hε : 0 < ε) (hεp : ε < p)
    (hp : p < 1) (hdom : ∀ x, μ.real (Iic x) ≤ ν.real (Iic x) + ε) :
    ∃ c : ℝ, μ.real (Iio c) ≤ p - ε ∧ p - 2 * ε ≤ ν.real (Iic c) := by
  obtain ⟨c, hc, hc'⟩ := exists_threshold μ (by linarith : 0 < p - ε) (by linarith : p - ε < 1)
  exact ⟨c, hc, by have := hdom c; linarith⟩

/-- Separating the two thresholds leaves room for estimation error on the blocks.
Continuity is needed at the first crossing only. -/
lemma separated_thresholds (ν : ℕ → ProbabilityMeasure ℝ) (F : ProbabilityMeasure ℝ)
    (hν : Tendsto ν atTop (𝓝 F)) (B : ℕ → ProbabilityMeasure ℝ)
    (hB : Tendsto B atTop (𝓝 F)) {p q : ℝ} (_hp0 : 0 < p) (_hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Iic x)) q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u c δ : ℝ, u < c ∧ 0 < δ ∧ ∀ᶠ n in atTop,
      (B n : Measure ℝ).real (Iio c) ≤ p - δ ∧
      p - ε ≤ (ν n : Measure ℝ).real (Iic u) := by
  have hnear : ∀ᶠ x in 𝓝[<] q, p - ε < (F : Measure ℝ).real (Iic x) :=
    (hcont.eventually (lt_mem_nhds (by have := hq.1; dsimp at this; linarith))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨a, ha, haq⟩ := (hnear.and self_mem_nhdsWithin).exists
  obtain ⟨c, hac, hcq⟩ := exists_between haq
  obtain ⟨u, hau, huc⟩ := exists_between hac
  have hc : (F : Measure ℝ).real (Iic c) < p := by
    by_contra h
    exact (not_le_of_gt hcq) (hq.2 (le_of_not_gt h))
  let δ := (p - (F : Measure ℝ).real (Iic c)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hupper : (F : Measure ℝ).real (Iic c) < p - δ := by dsimp [δ]; linarith
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hB (isClosed_Iic (a := c))
  have hupper' : (F : Measure ℝ) (Iic c) < ENNReal.ofReal (p - δ) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 hupper
  have hevupper := eventually_lt_of_limsup_lt (hlim.trans_lt hupper')
  have hevu : ∀ᶠ n in atTop, (B n : Measure ℝ).real (Iio c) ≤ p - δ := by
    filter_upwards [hevupper] with n hn
    exact (measureReal_mono Iio_subset_Iic_self).trans
      ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hn).le
  refine ⟨u, c, δ, huc, hδ, ?_⟩
  by_cases he : p - ε ≤ 0
  · filter_upwards [hevu] with n hn
    exact ⟨hn, he.trans measureReal_nonneg⟩
  have he0 : 0 ≤ p - ε := (lt_of_not_ge he).le
  have hlower : p - ε < (F : Measure ℝ).real (Iio u) :=
    ha.trans_le (measureReal_mono (Iic_subset_Iio.mpr hau))
  have hlim' := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν (isOpen_Iio (a := u))
  have hlower' : ENNReal.ofReal (p - ε) < (F : Measure ℝ) (Iio u) :=
    (ENNReal.ofReal_lt_iff_lt_toReal he0 (measure_ne_top _ _)).2 hlower
  have hevlower := eventually_lt_of_lt_liminf (hlower'.trans_le hlim')
  filter_upwards [hevu, hevlower] with n hn hn'
  exact ⟨hn, ((ENNReal.ofReal_lt_iff_lt_toReal he0 (measure_ne_top _ _)).1 hn').le.trans
    (measureReal_mono Iio_subset_Iic_self)⟩

/-- Weak convergence permits thresholds strictly below a continuous smallest crossing. -/
lemma pointwise_threshold (ν : ℕ → ProbabilityMeasure ℝ) (F : ProbabilityMeasure ℝ)
    (hν : Tendsto ν atTop (𝓝 F)) {p q : ℝ} (_hp0 : 0 < p) (_hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Iic x)) q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (ν n : Measure ℝ).real (Iio c) ≤ p - δ ∧
      p - ε ≤ (ν n : Measure ℝ).real (Iic c) := by
  obtain ⟨u, c, δ, huc, hδ, hs⟩ :=
    separated_thresholds ν F hν ν hν _hp0 _hp1 hq hcont hε
  refine ⟨c, δ, hδ, ?_⟩
  filter_upwards [hs] with n hn
  exact ⟨hn.1, hn.2.trans (measureReal_mono (Iic_subset_Iic.mpr huc.le))⟩

/-- Weak convergence of probability measures on the real line supplies the
upper-tail tightness premise. Closed half-lines avoid continuity-point choices. -/
theorem upper_tight_of_tendsto_probabilityMeasure
    (ν : ℕ → ProbabilityMeasure ℝ) (F : ProbabilityMeasure ℝ)
    (hν : Tendsto ν atTop (𝓝 F)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ,
      ∀ᶠ n in atTop, (ν n : Measure ℝ).real {x | M < x} ≤ ε := by
  intro ε hε
  have hempty : (⋂ M : ℝ, Set.Ici M) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨y, hy⟩ := exists_gt x
    exact (not_le_of_gt hy) (Set.mem_iInter.mp hx y)
  have htail : Tendsto (fun M : ℝ => (F : Measure ℝ) (Set.Ici M)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop
      (μ := (F : Measure ℝ)) (s := fun M : ℝ => Set.Ici M)
      (fun M => measurableSet_Ici.nullMeasurableSet) antitone_Ici
      ⟨0, measure_ne_top _ _⟩
    simpa only [hempty, measure_empty, Function.comp_def] using ht
  have hsmall := htail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨M, hM⟩ := hsmall.exists
  have hevent : ∀ᶠ n in atTop, (ν n : Measure ℝ) (Set.Ici M) < ENNReal.ofReal ε :=
    eventually_lt_of_limsup_lt
      ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν isClosed_Ici).trans_lt hM)
  refine ⟨M, hevent.mono fun n hn => ?_⟩
  have hle : (ν n : Measure ℝ) {x | M < x} ≤ ENNReal.ofReal ε :=
    (measure_mono Set.Ioi_subset_Ici_self).trans hn.le
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hle |>.trans
    (le_of_eq (ENNReal.toReal_ofReal hε.le))

end MathEconLib.Statistics.Subsampling
