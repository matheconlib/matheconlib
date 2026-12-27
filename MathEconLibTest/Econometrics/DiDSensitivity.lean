/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.DiDSensitivity
import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityClusters
import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityDispatch
import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityWeights
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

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
