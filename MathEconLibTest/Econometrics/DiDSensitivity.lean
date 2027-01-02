/-
Copyright (c) 2026 Victor H. Aguiar, Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Tetsuya Kaji
-/
module

import MathEconLibExamples.Econometrics.DiDSensitivity
import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityClusters
import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityDispatch
import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityWeights
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# A sensitivity calculation with the county teen employment teaching data

Source: the did package's [mpdta](https://bcallaway11.github.io/did/reference/mpdta.html),
at bcallaway11/did commit 9ead26b9d37c7f2bc202bebc4f5e8220ab7e8c13.
Use 2004 as baseline, 2006 as follow-up and the 2006 adoption cohort as the target.
The entries are sums of county log employment rounded individually to 1e-9 before
aggregation. Each change divides the difference of sums by its cohort size and 1e9.
These tests verify arithmetic conditional on those totals, without a sampling claim.
-/

set_option linter.privateModule false
open MathEconLib.Examples.Econometrics.StaggeredDiD
open MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity

namespace MathEconLibTest.Econometrics.DiDSensitivity

noncomputable section

private def treated : ℝ := (262297382982 - 260715348653) / (40 * 10^9)
private def never : ℝ := (1742418951152 - 1727927999427) / (309 * 10^9)
private def future : ℝ := (762926498297 - 761212589718) / (131 * 10^9)

/-- False selects the never-treated counties. True selects 2007 adopters. -/
private def d (c : Bool) : ℝ := treated - if c then future else never

example : Comparison.notYet 2006 0 (some 2007) = true ∧
    Comparison.notYet 2006 1 (some 2007) = false ∧ Comparison.notYet 2006 1 none = true := by
  decide

private theorem signs : d false < 0 ∧ 0 < d true := by
  norm_num [d, treated, never, future]

private theorem hmin (c : Bool) : d false ≤ d c := by
  cases c
  · exact le_rfl
  · exact (signs.1.trans signs.2).le

private theorem hmax (c : Bool) : d c ≤ d true := by
  cases c
  · exact (signs.1.trans signs.2).le
  · exact le_rfl

example (ρ : ℝ) : (band d (fun _ => ρ)).Nonempty ↔ 171089615633 / 10119750000000 ≤ ρ := by
  rw [commonRadius_nonempty_iff_of_extrema d ρ false true hmin hmax]
  norm_num [d, treated, never, future]

example (ρ : ℝ) : 0 ∈ band d (fun _ => ρ) ↔ 138690153939 / 5240000000000 ≤ ρ := by
  rw [zero_mem_band_iff]
  have h : |d false| ≤ d true := by rw [abs_of_neg signs.1]; norm_num [d, treated, never, future]
  have e : d true = 138690153939 / 5240000000000 := by norm_num [d, treated, future]
  rw [← e]
  constructor
  · intro hk
    exact (le_abs_self _).trans (hk true)
  · intro hk c
    cases c
    · exact h.trans hk
    · rwa [abs_of_pos signs.2]

-- At this illustrative tolerance the two intervals have a positive intersection.
example : (band d (fun _ => 1 / 50)).Nonempty ∧
    ∀ τ ∈ band d (fun _ => 1 / 50), 0 < τ := by
  rw [commonRadius_band_eq_Icc_of_extrema d _ false true hmin hmax]
  refine ⟨Set.nonempty_Icc.mpr ?_, fun τ h => lt_of_lt_of_le ?_ h.1⟩ <;>
    norm_num [d, treated, never, future]

-- A larger tolerance admits zero. No tolerance is endorsed by the data.
example : 0 ∈ band d (fun _ => 3 / 100) := by
  rw [commonRadius_band_eq_Icc_of_extrema d _ false true hmin hmax]
  norm_num [Set.mem_Icc, d, treated, never, future]

-- The one-year anticipation scenario leaves a single control at the same dates.
example : 0 ∈ band (fun _ : Unit => d false) (fun _ => 1 / 50) := by
  rw [zero_mem_band_iff]
  intro i
  rw [abs_of_neg signs.1]
  norm_num [d, treated, never]

-- The projection has a common latent witness for the entire collection of constraints.
example {Ω C : Type*} [Fintype Ω] {D : Panel Ω} (A : Design D C) (δ : C → ℝ)
    (θ : ℝ) (h : ∀ c, |A.contrast c - θ| ≤ δ c) :
    ∃ Y : Schedule Ω, A.Fits δ Y ∧ A.att Y = θ :=
  ⟨_, A.completion_fits h, A.att_completion θ⟩

-- Disagreement under exact trends is incompatibility, even though each
-- comparison alone yields a precise estimate.
example {Ω C : Type*} [Fintype Ω] {D : Panel Ω} (A : Design D C)
    (i j : C) (h : A.contrast i ≠ A.contrast j) :
    ¬ MathEconLib.Identification.IsPointIdentified (A.admissible (fun _ ↦ 0))
      (observedSchedule D) A.att D.observed :=
  fun hp ↦ h ((A.isPointIdentified_zero_iff j).mp hp i)

-- The ATT and the untreated mean are constrained by the same observation.
example {Ω C : Type*} [Fintype Ω] {D : Panel Ω} (A : Design D C) (δ : C → ℝ)
    {θ m : ℝ} (h : (θ, m) ∈ MathEconLib.Identification.identifiedSet (A.admissible δ)
      (observedSchedule D)
      (fun Y ↦ (A.att Y, mean D (some A.g) A.hg (Y none A.t))) D.observed) :
    θ + m = A.post := by
  rw [A.joint_identifiedSet_public_eq] at h
  obtain ⟨x, _, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  linarith

-- The county example's separate donor restrictions also bound every convex mix.
example (w : MathEconLib.Probability.FinDist Bool) {θ : ℝ}
    (h : θ ∈ band d (fun _ ↦ 1 / 50)) : |w.expect d - θ| ≤ 1 / 50 := by
  simpa only [MathEconLib.Probability.FinDist.expect_const] using mem_band_iff_all_weights.mp h w

-- The same identification call returns scalars or linked pairs as requested.
example {Ω C : Type*} [Fintype Ω] {D : Panel Ω} (A : Design D C) (δ : C → ℝ) :
    identify (TrendBounds.mk A δ) Effect.att D.observed = band A.contrast δ :=
  identify_trend_att A δ

example {Ω C : Type*} [Fintype Ω] {D : Panel Ω} (A : Design D C) (δ : C → ℝ)
    {θ m : ℝ} (h : (θ, m) ∈ identify (TrendBounds.mk A δ) Joint.attMean D.observed) :
    θ + m = A.post := by
  rw [identify_joint_eq] at h
  obtain ⟨_, _, he⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact sub_add_cancel _ _

-- The data alone determine the location of the reflected set.
example {Ω C : Type*} [Fintype Ω] {D : Panel Ω} (A : Design D C) (δ : C → ℝ)
    (Y : ℤ → Ω → ℝ) :
    identify (TrendBounds.mk A δ) Effect.att Y =
      (fun m ↦ mean D (some A.g) A.hg (Y A.t) - m) ''
        identify (TrendBounds.mk A δ) Untreated.mean Y :=
  identify_att_eq _ _

-- Even a query on an observation model without a mean can use the union theorem.
example {R S O W V Q T : Type*} [DiDModel R O W] [DiDModel S O V]
    [DiDTarget R Q O W T] [DiDTarget S Q O V T] (r : R) (s : S) (q : Q) (data : O) :
    identify (EitherModel.mk r s) q data = identify r q data ∪ identify s q data :=
  identify_alternative r s q data

-- The observed effect cannot vanish by averaging across two incompatible models.
example {R S O W V : Type*} [MeanModel R O W] [MeanModel S O V]
    [TreatedMean R O] [TreatedMean S O] (r : R) (s : S) (data : O)
    (hr : TreatedMean.post r data ∉ identify r Untreated.mean data)
    (hs : TreatedMean.post s data ∉ identify s Untreated.mean data) :
    0 ∉ identify (EitherModel.mk r s) Effect.att data := by
  rw [identify_alternative, identify_att_eq, identify_att_eq]
  rintro (⟨m, hm, he⟩ | ⟨m, hm, he⟩)
  · exact hr ((sub_eq_zero.mp he).symm ▸ hm)
  · exact hs ((sub_eq_zero.mp he).symm ▸ hm)

end
end MathEconLibTest.Econometrics.DiDSensitivity

/-! ### A constructed three-unit design

The panel, design, and contrasting ATT calculation below are adapted from Jingyuan Li's
[review witness](https://github.com/matheconlib/matheconlib/pull/1327#pullrequestreview-6520288034).
The bounded-outcome and cluster examples exercise the two additional applications requested
in that review. The cluster law is a constructed sampling example, not an empirical claim.
-/

open MathEconLib.Probability MeasureTheory
open scoped BigOperators NNReal

namespace MathEconLibTest.Econometrics.DiDSensitivity.ThreeUnit

private def cohort (i : Fin 3) : Option ℤ :=
  if i = 0 then some 1 else if i = 1 then some 2 else none

/-- At date 1 the target gains 2, the never adopter 1, and the later adopter 0. -/
private def outcome (t : ℤ) (i : Fin 3) : ℝ :=
  if t = 1 then (if i = 0 then 2 else if i = 2 then 1 else 0) else 0

private noncomputable def panel : Panel (Fin 3) where
  law := FinDist.uniform
  cohort := cohort
  observed := outcome
  potential _ := outcome

private theorem mass (i : Fin 3) : 0 < panel.law.probEvent {j | panel.cohort j = cohort i} := by
  fin_cases i <;>
    norm_num [panel, cohort, FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ]

private theorem mean_type (i : Fin 3)
    (h : 0 < panel.law.probEvent {j | panel.cohort j = cohort i}) (f : Fin 3 → ℝ) :
    mean panel (cohort i) h f = f i := by
  apply FinDist.expect_conditionalOn_of_forall_mem
  intro j hj
  have hij : j = i := by
    fin_cases i <;> fin_cases j <;> simp_all [panel, cohort]
  rw [hij]

/-- The never adopter (`false`) and the date-2 adopter (`true`) are both eligible. -/
private noncomputable def design : Design panel Bool where
  g := 1
  b := 0
  t := 1
  a := 0
  control c := if c then some 2 else none
  before := by norm_num
  after := le_rfl
  safe c k h := by
    cases c
    · simp at h
    · simp only [ite_true, Option.some.injEq] at h
      omega
  hg := mass 0
  hc c := by
    cases c
    · exact mass 2
    · exact mass 1

private theorem contrast_eq (c : Bool) : design.contrast c = if c then 2 else 1 := by
  have h (i j : Fin 3) (hi hj) :
      mean panel (cohort i) hi (outcome 1 - outcome 0) -
        mean panel (cohort j) hj (outcome 1 - outcome 0) =
      (outcome 1 i - outcome 0 i) - (outcome 1 j - outcome 0 j) := by
    rw [mean_type, mean_type]
    rfl
  cases c
  · exact (h 0 2 (mass 0) (mass 2)).trans (by norm_num [outcome])
  · exact (h 0 1 (mass 0) (mass 1)).trans (by norm_num [outcome])

/-- Maintain the restriction for one of the two controls only. -/
private noncomputable def only (c : Bool) : Design panel Unit :=
  { design with
    control := fun _ ↦ design.control c
    safe := fun _ ↦ design.safe c
    hc := fun _ ↦ design.hc c }

private theorem only_att (c : Bool) :
    identify (TrendBounds.mk (only c) fun _ ↦ 0) Effect.att panel.observed =
      {if c then 2 else 1} := by
  rw [identify_trend_att]
  ext θ
  have h (u : Unit) : (only c).contrast u = if c then 2 else 1 := contrast_eq c
  constructor
  · intro hθ
    have h₁ := hθ ()
    rw [h, abs_nonpos_iff, sub_eq_zero] at h₁
    exact h₁.symm
  · rintro rfl u
    rw [h, sub_self, abs_zero]

-- Exact trends for both controls together admit no effect.
example : identify (TrendBounds.mk design fun _ ↦ 0) Effect.att panel.observed = ∅ := by
  rw [identify_trend_att, Set.eq_empty_iff_forall_notMem]
  intro θ h
  have h₁ := (mem_band_iff _ _ _).mp h false
  have h₂ := (mem_band_iff _ _ _).mp h true
  norm_num [contrast_eq] at h₁ h₂
  linarith

-- Exact trends for at least one control leave exactly the two DiD estimates.
example : identify (EitherModel.mk (TrendBounds.mk (only false) fun _ ↦ 0)
    (TrendBounds.mk (only true) fun _ ↦ 0)) Effect.att panel.observed = {1, 2} := by
  rw [identify_alternative, only_att, only_att]
  simp only [Bool.false_eq_true, ite_false, ite_true, Set.singleton_union]

-- The controls disagree by one, so the smallest common tolerance is one half.
example (ρ : ℝ) : (design.identifiedSet (fun _ => ρ)).Nonempty ↔ 1 / 2 ≤ ρ := by
  rw [design.compatible_iff]
  have h (c : Bool) :
      mean panel (design.control c) (design.hc c)
        (panel.observed design.t - panel.observed design.b) = if c then 0 else 1 := by
    cases c
    · exact (mean_type 2 (mass 2) _).trans (by norm_num [panel, design, outcome])
    · exact (mean_type 1 (mass 1) _).trans (by norm_num [panel, design, outcome])
  simp only [h, Bool.forall_bool]
  norm_num
  constructor
  · intro hρ
    linarith [hρ.1.2]
  · intro hρ
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

-- With tolerance one the two controls jointly give the sharp ATT interval [1, 2].
example : identify (TrendBounds.mk design fun _ => 1) Effect.att panel.observed =
    Set.Icc 1 2 := by
  rw [identify_trend_att]
  ext θ
  simp only [mem_band_iff, contrast_eq, Bool.forall_bool, Set.mem_Icc]
  norm_num
  constructor
  · rintro ⟨⟨_, h₁⟩, h₂, _⟩
    exact ⟨h₂, h₁⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨by linarith, h₂⟩, h₁, by linarith⟩

/-- A second recorded outcome on the same three units: target gains 5,
the never adopter 2, and the later adopter 1. -/
private def secondOutcome (t : ℤ) (i : Fin 3) : ℝ :=
  if t = 1 then (if i = 0 then 5 else if i = 1 then 1 else 2) else 0

-- Reusing the same design on a second recorded outcome gives contrasts 3 and 4,
-- hence the sharp ATT interval [3, 4] at tolerance one.
example : identify (TrendBounds.mk design fun _ => 1) Effect.att secondOutcome =
    Set.Icc 3 4 := by
  have h (c : Bool) :
      mean panel (some design.g) design.hg (secondOutcome design.t - secondOutcome design.b) -
        mean panel (design.control c) (design.hc c)
          (secondOutcome design.t - secondOutcome design.b) =
      if c then 4 else 3 := by
    cases c
    · change mean panel (cohort 0) (mass 0) _ - mean panel (cohort 2) (mass 2) _ = _
      rw [mean_type, mean_type]
      norm_num [design, secondOutcome]
    · change mean panel (cohort 0) (mass 0) _ - mean panel (cohort 1) (mass 1) _ = _
      rw [mean_type, mean_type]
      norm_num [design, secondOutcome]
  rw [identify_trend_att_data]
  ext θ
  simp only [mem_band_iff, h, Bool.forall_bool, Set.mem_Icc]
  norm_num [abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

-- At tolerance two, the outcome bound clips the unbounded ATT interval [0, 3] to [0, 2].
example : design.boundedSet (fun _ => 2) 0 2 = Set.Icc 0 2 := by
  have hobs : ∀ s i, panel.observed s i ∈ Set.Icc (0 : ℝ) 2 := by
    intro s i
    simp only [panel, outcome]
    split_ifs <;> norm_num
  have hpost : design.post = 2 :=
    (mean_type 0 (mass 0) _).trans (by norm_num [panel, design, outcome])
  rw [design.boundedSet_eq _ hobs, hpost]
  ext θ
  simp only [Set.mem_inter_iff, mem_band_iff, contrast_eq, Bool.forall_bool, Set.mem_Icc]
  norm_num
  intro hl hu
  exact ⟨⟨by linarith, by linarith⟩, hl, by linarith⟩

/-- Each of two independent fair binary clusters contributes half of the contrast
plus a mean-zero shock. Both control estimates reuse the same clusters. -/
private noncomputable def score (c : Bool) (_k : Bool) (s : Bool) : ℝ :=
  (if c then 1 else 1 / 2) + if s then 1 / 2 else -1 / 2

private noncomputable def lo (c : Bool) (_k : Bool) : ℝ := if c then 1 / 2 else 0
private noncomputable def hi (c : Bool) (_k : Bool) : ℝ := if c then 3 / 2 else 1

example :
    (Measure.pi (fun _ : Bool ↦ (FinDist.uniform : FinDist Bool).toMeasure)).real
      {z | ∃ δ : Bool → ℝ, ¬ MathEconLib.Identification.identifiedSet
        (design.admissible δ) (observedSchedule panel) design.att panel.observed ⊆
        band (fun c ↦ ∑ k : Bool, score c k (z k))
          (fun c ↦ δ c + radius (1 / 2) (1 / 20))} ≤ 1 / 10 := by
  have hb : ∀ c k, ∀ᵐ s ∂(FinDist.uniform : FinDist Bool).toMeasure,
      score c k s ∈ Set.Icc (lo c k) (hi c k) := by
    intro c k
    apply Filter.Eventually.of_forall
    intro s
    cases c <;> cases s <;> norm_num [score, lo, hi]
  have hc : ∀ c, (∑ k : Bool, (1 : ℝ) *
      (FinDist.uniform : FinDist Bool).expect (score c k)) = design.contrast c := by
    intro c
    rw [contrast_eq]
    cases c <;> norm_num [score, FinDist.expect_eq_sum, FinDist.pmf_eq_coe,
      FinDist.uniform_apply, Fintype.sum_bool]
  have h := design.public_failure_le_of_bounded_clusters
    (fun _ : Bool ↦ (FinDist.uniform : FinDist Bool)) score (fun _ _ ↦ 1) lo hi hb hc
    (α := fun _ ↦ 1 / 20) (by intro c; norm_num) (by intro c; norm_num)
  have hp (c : Bool) :
      (∑ k : Bool, ‖(1 : ℝ)‖₊ ^ 2 * (‖hi c k - lo c k‖₊ / 2) ^ 2) = 1 / 2 := by
    cases c <;> norm_num [hi, lo, Fintype.sum_bool]
  simpa only [hp, one_mul, Fintype.sum_bool, show (1 / 20 : ℝ) + 1 / 20 = 1 / 10 by norm_num]
    using h

end MathEconLibTest.Econometrics.DiDSensitivity.ThreeUnit
