/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.RomanoShaikh.Coverage
public import MathEconLib.Statistics.RomanoShaikh.Iteration
public import MathEconLib.Statistics.RomanoShaikh.Pilot
import Mathlib.Tactic.Linarith

/-!
# Chernozhukov–Hong–Tamer as a pilot-based calibration

For the all-subsets procedure, this file recovers the coverage conclusion
discussed in Romano and Shaikh (2010), Remarks 2.5–2.7. It also allows the
repeated expansion in Chernozhukov, Hong and Tamer (2007), p. 1258.

The transfer works for any pilot whose probability of missing at least one
true value vanishes. Weak convergence supplies upper tightness, so a diverging
threshold in normalized units suffices. A raw argmin requires its own argument.
These are lower bounds on coverage, with no assertion of exactness or of
consistency of the estimated critical values.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace MathEconLib.Statistics.RomanoShaikh

variable {Ω E Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable (P : Sample Ω E) {T : Score E Θ} {I : Set Θ} {b : ℕ → ℕ} {p : ℝ}

/-- A pilot may be computed using the same data as the subsequent tests. -/
def CoversInitially (I : Set Θ) (pilot : ℕ → Ω → Set Θ) : Prop :=
  Tendsto (fun n => P.μ.real {ω | ¬ I ⊆ pilot n ω}) atTop (𝓝 0)

/-- Asymptotic control of the oracle exceedance probability. -/
def Calibrated (T : Score E Θ) (I : Set Θ) (b : ℕ → ℕ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    P.μ.real (exceedance P (supremum T I) n (b n) p) ≤ 1 - p + ε

/-- Upper tightness of the realized oracle statistic follows from weak convergence. -/
theorem oracle_tight (h : Regular T I) (F : ProbabilityMeasure ℝ)
    (hweak : Tendsto (oracleLaw P T h) atTop (𝓝 F)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ᶠ n in atTop,
      P.μ.real {ω | M < supremum T I n (P.data n ω)} ≤ ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := upper_tight_of_tendsto_probabilityMeasure _ F hweak ε hε
  refine ⟨M, ?_⟩
  filter_upwards [hM] with n hn
  change P.μ.real {ω | supremum T I n (P.data n ω) ∈ Set.Ioi M} ≤ ε
  rw [← rootLaw_apply P (supremum T I) h.measurable n (measurableSet_Ioi (a := M))]
  exact hn

/-- The pilot from equation (19) satisfies (20) when the scaled threshold
diverges. The model supplies the normalization identity for the score. -/
theorem sublevel_covers (h : Regular T I) (F : ProbabilityMeasure ℝ)
    (hweak : Tendsto (oracleLaw P T h) atTop (𝓝 F))
    (Q : ℕ → Ω → Θ → ℝ) (a η : ℕ → ℝ)
    (hscale : ∀ n ω θ, T n (P.data n ω) θ = a n * Q n ω θ)
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hη : Tendsto (fun n => a n * η n) atTop atTop) :
    CoversInitially P I (fun n => sublevelPilot (Q n) (η n)) := by
  apply sublevelPilot_miss_tendsto P.μ Q η a
    (fun n ω => supremum T I n (P.data n ω)) I (oracle_tight P h F hweak) ha hη
  intro n ω θ hθ
  rw [← hscale]
  exact h.le_supremum n _ hθ

/-- Transfer a pathwise reduction to a probability bound. Splitting the
tolerance absorbs the pilot miss without changing the limiting level. -/
theorem control_of_pilot (h : Regular T I) (hb : BlockRate b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hc : Calibrated P T I b p)
    {pilot : ℕ → Ω → Set Θ} (hi : CoversInitially P I pilot)
    (bad : ℕ → Set Ω)
    (hs : ∀ n, (∀ ω K, I ⊆ K → critical P T n (b n) p ω I ≤ critical P T n (b n) p ω K) →
      bad n ⊆ {ω | ¬ I ⊆ pilot n ω} ∪
        {ω | ∃ θ ∈ I, critical P T n (b n) p ω I < observed P T n ω θ}) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, P.μ.real (bad n) ≤ 1 - p + ε := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  filter_upwards [hc _ hhalf, (tendsto_order.1 hi).2 _ hhalf] with n hn hpilot
  have hsub := hs n (fun ω K => critical_mono P h (hb.fit n) hp0 hp1 ω I K h.nonempty)
  rw [oracle_event_eq P h] at hsub
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- The single-update coverage implication of Remarks 2.5–2.6. The set
reported by this procedure ranges over the whole parameter space. -/
theorem oneStep_coverage (h : Regular T I) (hb : BlockRate b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hc : Calibrated P T I b p)
    {pilot : ℕ → Ω → Set Θ} (hi : CoversInitially P I pilot) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      p - ε ≤ P.μ.real {ω | I ⊆ oneStep (observed P T n)
        (critical P T n (b n) p) (pilot n) ω} := by
  let A := fun n => {ω | I ⊆ oneStep (observed P T n)
    (critical P T n (b n) p) (pilot n) ω}
  have he := control_of_pilot P h hb hp0 hp1 hc hi (fun n => (A n)ᶜ) (by
    intro n hm ω hw
    apply error_subset _ _ (pilot n) I hm
    obtain ⟨θ, hθ, hx⟩ := Set.not_subset.mp hw
    exact ⟨1, θ, hθ, hx⟩)
  intro ε hε
  filter_upwards [he ε hε] with n hn
  have hh := coverage_of_miss (μ := P.μ) (A := A n) hn
  change p - ε ≤ P.μ.real (A n)
  linarith

/-- The single-step construction in Remark 2.6, with condition (20) derived
from the scale of the pilot and the weak limit in Theorem 2.2. -/
theorem pointwise_sublevel (h : Regular T I) (hb : BlockRate b)
    (F : ProbabilityMeasure ℝ) (hweak : Tendsto (oracleLaw P T h) atTop (𝓝 F))
    {z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hz : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} z)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) z)
    (Q : ℕ → Ω → Θ → ℝ) (a η : ℕ → ℝ)
    (hscale : ∀ n ω θ, T n (P.data n ω) θ = a n * Q n ω θ)
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hη : Tendsto (fun n => a n * η n) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      p - ε ≤ P.μ.real {ω | I ⊆ oneStep (observed P T n)
        (critical P T n (b n) p) (sublevelPilot (Q n) (η n)) ω} :=
  oneStep_coverage P h hb hp0 hp1.le
    (pointwise_calibration P (supremum T I) h.measurable hb F hweak hp0 hp1 hz hcont)
    (sublevel_covers P h F hweak Q a η hscale ha hη)

namespace CHT

/-- Joint failure of any raw or expanded report after a positive update. -/
def anyMiss (T : Score E Θ) (I : Set Θ) (b : ℕ → ℕ) (p : ℝ)
    (q κ c₀ : ℕ → Ω → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ l, ¬ I ⊆ rawRegion (observed P T n) (critical P T n (b n) p)
      (q n) (κ n) (c₀ n) l ω ∨
    ¬ I ⊆ expandedRegion (observed P T n) (critical P T n (b n) p)
      (q n) (κ n) (c₀ n) (l + 1) ω}

/-- All positive iterations share one bound. This includes a data-dependent
choice of the number of iterations, with no multiple-testing correction. -/
theorem all_updates (h : Regular T I) (hb : BlockRate b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hc : Calibrated P T I b p)
    (q κ c₀ : ℕ → Ω → ℝ) (hκ : ∀ n ω, 0 ≤ κ n ω)
    (hi : CoversInitially P I (fun n => expandedRegion (observed P T n)
      (critical P T n (b n) p) (q n) (κ n) (c₀ n) 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, P.μ.real (anyMiss P T I b p q κ c₀ n) ≤ 1 - p + ε :=
  control_of_pilot P h hb hp0 hp1 hc hi _ (fun n hm =>
    any_iteration_failure_subset _ _ _ _ _ I (hκ n) hm)

/-- Concrete CHT coverage from the distributional premises of Theorem 2.2.
The initial expanded threshold diverges in probability. The starting
cutoff and slack may depend on the data. No critical-value consistency
premise is needed. -/
theorem pointwise_updates (h : Regular T I) (hb : BlockRate b)
    (F : ProbabilityMeasure ℝ) (hweak : Tendsto (oracleLaw P T h) atTop (𝓝 F))
    {z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hz : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} z)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) z)
    (q κ c₀ : ℕ → Ω → ℝ) (hκ : ∀ n ω, 0 ≤ κ n ω)
    (hfloor : ∀ M : ℝ, Tendsto (fun n =>
      P.μ.real {ω | max (c₀ n ω) (q n ω) + κ n ω < M}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, P.μ.real (anyMiss P T I b p q κ c₀ n) ≤ 1 - p + ε := by
  have hc := pointwise_calibration P (supremum T I) h.measurable hb F hweak hp0 hp1 hz hcont
  apply all_updates P h hb hp0 hp1.le hc q κ c₀ hκ
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall (fun _ => ha.trans_le measureReal_nonneg)
  · intro ε hε
    obtain ⟨M, hM⟩ := oracle_tight P h F hweak (ε / 2) (by linarith)
    filter_upwards [hM, (tendsto_order.1 (hfloor M)).2 _ (half_pos hε)] with n hn hf
    have hsub : {ω | ¬ I ⊆ expandedRegion (observed P T n) (critical P T n (b n) p)
        (q n) (κ n) (c₀ n) 0 ω} ⊆
        {ω | M < supremum T I n (P.data n ω)} ∪ {ω | max (c₀ n ω) (q n ω) + κ n ω < M} := by
      intro ω hω
      obtain ⟨θ, hθ, hout⟩ := Set.not_subset.mp hω
      by_cases hc' : max (c₀ n ω) (q n ω) + κ n ω < M
      · exact Or.inr hc'
      left
      change M < supremum T I n (P.data n ω)
      by_contra! hle
      exact hout (((h.le_supremum n _ hθ).trans hle).trans (le_of_not_gt hc'))
    refine lt_of_le_of_lt ((measureReal_mono hsub).trans (measureReal_union_le _ _)) ?_
    linarith

/-- A tight starting cutoff and diverging deterministic slack suffice for
the preceding theorem. Only the lower tail of the starting cutoff matters.
The result applies in particular to positive multiples of log n. -/
theorem diverging_expansion (q c₀ : ℕ → Ω → ℝ) (κ : ℕ → ℝ)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ᶠ n in atTop, P.μ.real {ω | c₀ n ω < L} ≤ ε)
    (hκ : Tendsto κ atTop atTop) (M : ℝ) :
    Tendsto (fun n => P.μ.real {ω | max (c₀ n ω) (q n ω) + κ n < M}) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall (fun _ => ha.trans_le measureReal_nonneg)
  · intro ε hε
    obtain ⟨L, hL⟩ := htight (ε / 2) (half_pos hε)
    filter_upwards [hL, hκ.eventually (eventually_ge_atTop (M - L))] with n hn hk
    refine lt_of_le_of_lt ((measureReal_mono ?_).trans hn) (half_lt_self hε)
    intro ω hω
    change max (c₀ n ω) (q n ω) + κ n < M at hω
    change c₀ n ω < L
    linarith [le_max_left (c₀ n ω) (q n ω)]

end CHT
end MathEconLib.Statistics.RomanoShaikh
