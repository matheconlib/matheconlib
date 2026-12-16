/-
Copyright (c) 2026 Siyang Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siyang Liu
-/
module

public import MathEconLib.Decision.CertaintyEquivalent
public import MathEconLib.Probability.FinDist.OutcomeLaw
public import MathEconLib.ValueDistribution.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Certainty equivalents and risk premia of probability laws

This file extends `MathEconLib/Decision/CertaintyEquivalent.lean` from finite lotteries to a
probability law `μ : ProbabilityMeasure ℝ` over final wealth. For a utility `u` with domain
`I ⊆ ℝ`:

* `c` is a **certainty equivalent** when `c ∈ I`, `u` is integrable and `u c = ∫ u dμ`;
* `π` is a **risk premium** when the mean exists and `∫ w dμ - π` is a certainty equivalent.

The integrability conditions are part of the predicates. Without them the integral of a
non-integrable function, which is `0` by convention, would supply a candidate with no economic
meaning.

Existence holds when the law is carried by a convex wealth domain and the utility is continuous
on the domain and integrable under the law. Risk-premium existence also uses integrability of
wealth. On a compact interval, the support and continuity assumptions give both integrability
conditions. The sign result holds on closed convex wealth domains.

## Main definitions

* `MathEconLib.Decision.IsLawCertaintyEquivalent`:
  `c ∈ I ∧ Integrable u μ ∧ u c = ∫ w, u w ∂μ`.
* `MathEconLib.Decision.IsLawRiskPremium`: the mean exists and `∫ w, w ∂μ - π` is a certainty
  equivalent.

## Main statements

* `MathEconLib.Decision.exists_isLawCertaintyEquivalent`: a utility continuous on `[a, b]` has a
  certainty equivalent for every law carried by `[a, b]`. No monotonicity is assumed.
* `MathEconLib.Decision.exists_isLawCertaintyEquivalent_of_convex` and
  `MathEconLib.Decision.exists_isLawRiskPremium_of_convex`: existence on convex wealth domains
  with explicit integrability assumptions, including intervals with open endpoints.
* `MathEconLib.Decision.IsLawCertaintyEquivalent.eq_of_injOn`: a utility injective on `I` has at
  most one certainty equivalent.
* `MathEconLib.Decision.existsUnique_isLawRiskPremium`: existence and uniqueness of the risk
  premium.
* `MathEconLib.Decision.IsLawCertaintyEquivalent.le_integral`: for a continuous, concave and
  strictly increasing utility on `[a, b]`, a certainty equivalent is at most the mean.
* `MathEconLib.Decision.IsLawRiskPremium.nonneg`: under the same hypotheses, a risk premium is
  nonnegative.
* `MathEconLib.Decision.IsLawCertaintyEquivalent.le_integral_of_isClosed` and
  `MathEconLib.Decision.IsLawRiskPremium.nonneg_of_isClosed`: the sign results on closed convex
  domains, including unbounded wealth domains.
* `MathEconLib.Decision.isLawCertaintyEquivalent_outcomeLaw_iff`,
  `MathEconLib.Decision.isLawRiskPremium_outcomeLaw_iff`: for the law of a finite lottery, both
  predicates agree exactly with the finite ones, for every utility.

## Implementation notes

A risk premium always gives a certainty equivalent (`IsLawRiskPremium.isLawCertaintyEquivalent`).
The converse needs the mean to exist (`IsLawCertaintyEquivalent.isLawRiskPremium`), so the two
directions are stated separately.

The finite results of `MathEconLib/Decision/CertaintyEquivalent.lean` are not special cases of the
results here: they hold on every convex domain and assume `LotteryRiskAverse` in place of
continuity and concavity on a compact interval. The two files are connected through the agreement
statements only, which need no regularity of `u` (`FinDist.integrable_outcomeLaw`). The agreement
covers lotteries with repeated outcomes, and outcomes of zero probability outside `I`
(`isSupportedOnInterval_outcomeLaw_iff`).

## References

* Kerry E. Back, *Asset Pricing and Portfolio Choice Theory*, 2nd ed. (2017), §1.2.

## Tags

certainty equivalent, risk premium, expected utility, probability measure, Jensen's inequality
-/

@[expose] public section

open MeasureTheory Set
open MathEconLib.Probability

namespace MathEconLib

namespace ValueDistribution.IsSupportedOnInterval

variable {μ : ProbabilityMeasure ℝ} {a b : ℝ} {u : ℝ → ℝ}

/-- A function continuous on `[a, b]` is integrable against a law carried by `[a, b]`. Its values
outside the interval are unrestricted. -/
theorem integrable_of_continuousOn (hμ : IsSupportedOnInterval μ a b)
    (hu : ContinuousOn u (Icc a b)) : Integrable u (μ : Measure ℝ) := by
  have hint : IntegrableOn u (Icc a b) (μ : Measure ℝ) := hu.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hint

/-- A law carried by `[a, b]` has a mean. -/
theorem integrable_id (hμ : IsSupportedOnInterval μ a b) :
    Integrable (fun w : ℝ ↦ w) (μ : Measure ℝ) :=
  hμ.integrable_of_continuousOn continuousOn_id

/-- The mean of a law carried by `[a, b]` lies in `[a, b]`. -/
theorem integral_id_mem_Icc (hμ : IsSupportedOnInterval μ a b) :
    ∫ w, w ∂(μ : Measure ℝ) ∈ Icc a b :=
  (convex_Icc a b).integral_mem isClosed_Icc hμ hμ.integrable_id

end ValueDistribution.IsSupportedOnInterval

namespace Decision

variable {u : ℝ → ℝ} {I : Set ℝ} {μ : ProbabilityMeasure ℝ} {a b : ℝ}

/-- `c` is a certainty equivalent of the law `μ` for the utility `u` with domain `I`: it lies in
`I`, the utility is integrable, and the utility of `c` is the expected utility. -/
def IsLawCertaintyEquivalent (u : ℝ → ℝ) (I : Set ℝ) (μ : ProbabilityMeasure ℝ) (c : ℝ) : Prop :=
  c ∈ I ∧ Integrable u (μ : Measure ℝ) ∧ u c = ∫ w, u w ∂(μ : Measure ℝ)

/-- `π` is a risk premium of the law `μ`: the mean exists, and the mean less `π` is a certainty
equivalent. -/
def IsLawRiskPremium (u : ℝ → ℝ) (I : Set ℝ) (μ : ProbabilityMeasure ℝ) (π : ℝ) : Prop :=
  Integrable (fun w : ℝ ↦ w) (μ : Measure ℝ) ∧
    IsLawCertaintyEquivalent u I μ ((∫ w, w ∂(μ : Measure ℝ)) - π)

/-! ### Conversion between the two predicates -/

/-- A risk premium gives the certainty equivalent `∫ w dμ - π`. -/
theorem IsLawRiskPremium.isLawCertaintyEquivalent {π : ℝ} (hπ : IsLawRiskPremium u I μ π) :
    IsLawCertaintyEquivalent u I μ ((∫ w, w ∂(μ : Measure ℝ)) - π) :=
  hπ.2

/-- When the mean exists, a certainty equivalent `c` gives the risk premium `∫ w dμ - c`. -/
theorem IsLawCertaintyEquivalent.isLawRiskPremium {c : ℝ}
    (hμ : Integrable (fun w : ℝ ↦ w) (μ : Measure ℝ)) (hc : IsLawCertaintyEquivalent u I μ c) :
    IsLawRiskPremium u I μ ((∫ w, w ∂(μ : Measure ℝ)) - c) :=
  ⟨hμ, by rwa [sub_sub_cancel]⟩

/-- When the mean exists, `c` is a certainty equivalent exactly when `∫ w dμ - c` is a risk
premium. -/
theorem isLawCertaintyEquivalent_iff_isLawRiskPremium_integral_sub {c : ℝ}
    (hμ : Integrable (fun w : ℝ ↦ w) (μ : Measure ℝ)) :
    IsLawCertaintyEquivalent u I μ c ↔
      IsLawRiskPremium u I μ ((∫ w, w ∂(μ : Measure ℝ)) - c) :=
  ⟨fun hc ↦ hc.isLawRiskPremium hμ, fun hπ ↦ by
    simpa only [sub_sub_cancel] using hπ.isLawCertaintyEquivalent⟩

/-! ### Existence -/

private theorem integral_mem_of_ordConnected {s : Set ℝ} (hs : OrdConnected s)
    (hμ : ∀ᵐ w ∂(μ : Measure ℝ), u w ∈ s) (hint : Integrable u (μ : Measure ℝ)) :
    (∫ w, u w ∂(μ : Measure ℝ)) ∈ s := by
  let m := ∫ w, u w ∂(μ : Measure ℝ)
  change m ∈ s
  by_contra hm
  -- If the mean is outside the interval, the law lies strictly on one side of it.
  by_cases hleft : ∃ x ∈ s, x ≤ m
  · obtain ⟨x, hx, hxm⟩ := hleft
    have hlt : ∀ᵐ w ∂(μ : Measure ℝ), u w < m :=
      hμ.mono fun w hw ↦ lt_of_not_ge fun hmw ↦ hm (hs.out hx hw ⟨hxm, hmw⟩)
    have heq : u =ᵐ[(μ : Measure ℝ)] fun _ ↦ m :=
      (integral_eq_iff_of_ae_le hint (integrable_const m) (hlt.mono fun _ h ↦ h.le)).mp (by simp [m])
    obtain ⟨w, hw, he⟩ := (hlt.and heq).exists
    exact (ne_of_lt hw) he
  · have hlt : ∀ᵐ w ∂(μ : Measure ℝ), m < u w :=
      hμ.mono fun w hw ↦ lt_of_not_ge fun hwm ↦ hleft ⟨u w, hw, hwm⟩
    have heq : (fun _ ↦ m) =ᵐ[(μ : Measure ℝ)] u :=
      (integral_eq_iff_of_ae_le (integrable_const m) hint (hlt.mono fun _ h ↦ h.le)).mp (by simp [m])
    obtain ⟨w, hw, he⟩ := (hlt.and heq).exists
    exact (ne_of_lt hw) he

/-- An integrable utility continuous on a convex wealth domain has a certainty equivalent when the
law is carried by that domain. The expected utility lies in the interval `u '' I`. -/
theorem exists_isLawCertaintyEquivalent_of_convex (hI : Convex ℝ I) (hu : ContinuousOn u I)
    (hμ : ∀ᵐ w ∂(μ : Measure ℝ), w ∈ I) (hint : Integrable u (μ : Measure ℝ)) :
    ∃ c, IsLawCertaintyEquivalent u I μ c := by
  have hconn : OrdConnected (u '' I) := (hI.isPreconnected.image u hu).ordConnected
  obtain ⟨c, hc, hce⟩ := integral_mem_of_ordConnected hconn
    (hμ.mono fun w hw ↦ mem_image_of_mem u hw) hint
  exact ⟨c, hc, hint, hce⟩

/-- An integrable utility continuous on a convex wealth domain has a risk premium when the law is
carried by that domain and wealth is integrable. -/
theorem exists_isLawRiskPremium_of_convex (hI : Convex ℝ I) (hu : ContinuousOn u I)
    (hμ : ∀ᵐ w ∂(μ : Measure ℝ), w ∈ I) (hint : Integrable u (μ : Measure ℝ))
    (hmean : Integrable id (μ : Measure ℝ)) : ∃ π, IsLawRiskPremium u I μ π :=
  let ⟨_, hc⟩ := exists_isLawCertaintyEquivalent_of_convex hI hu hμ hint
  ⟨_, hc.isLawRiskPremium hmean⟩

/-- A utility continuous on `[a, b]` has a certainty equivalent for every law carried by `[a, b]`.
The image `u '' [a, b]` is a compact interval, and it contains the expected utility. -/
theorem exists_isLawCertaintyEquivalent (hu : ContinuousOn u (Icc a b))
    (hμ : ValueDistribution.IsSupportedOnInterval μ a b) :
    ∃ c, IsLawCertaintyEquivalent u (Icc a b) μ c :=
  exists_isLawCertaintyEquivalent_of_convex (convex_Icc a b) hu hμ
    (hμ.integrable_of_continuousOn hu)

/-- A utility continuous on `[a, b]` has a risk premium for every law carried by `[a, b]`. -/
theorem exists_isLawRiskPremium (hu : ContinuousOn u (Icc a b))
    (hμ : ValueDistribution.IsSupportedOnInterval μ a b) :
    ∃ π, IsLawRiskPremium u (Icc a b) μ π :=
  exists_isLawRiskPremium_of_convex (convex_Icc a b) hu hμ
    (hμ.integrable_of_continuousOn hu) hμ.integrable_id

/-! ### Uniqueness -/

/-- A utility injective on its domain has at most one certainty equivalent. -/
theorem IsLawCertaintyEquivalent.eq_of_injOn (hu : InjOn u I) {c₁ c₂ : ℝ}
    (h₁ : IsLawCertaintyEquivalent u I μ c₁) (h₂ : IsLawCertaintyEquivalent u I μ c₂) :
    c₁ = c₂ :=
  hu h₁.1 h₂.1 (h₁.2.2.trans h₂.2.2.symm)

/-- A utility injective on its domain has at most one risk premium. -/
theorem IsLawRiskPremium.eq_of_injOn (hu : InjOn u I) {π₁ π₂ : ℝ}
    (h₁ : IsLawRiskPremium u I μ π₁) (h₂ : IsLawRiskPremium u I μ π₂) : π₁ = π₂ := by
  have h : (∫ w, w ∂(μ : Measure ℝ)) - π₁ = (∫ w, w ∂(μ : Measure ℝ)) - π₂ :=
    h₁.isLawCertaintyEquivalent.eq_of_injOn hu h₂.isLawCertaintyEquivalent
  linarith

/-- A utility continuous and injective on `[a, b]` has exactly one certainty equivalent for every
law carried by `[a, b]`. -/
theorem existsUnique_isLawCertaintyEquivalent (hu : ContinuousOn u (Icc a b))
    (hinj : InjOn u (Icc a b)) (hμ : ValueDistribution.IsSupportedOnInterval μ a b) :
    ∃! c, IsLawCertaintyEquivalent u (Icc a b) μ c :=
  let ⟨c, hc⟩ := exists_isLawCertaintyEquivalent hu hμ
  ⟨c, hc, fun _ hc' ↦ hc'.eq_of_injOn hinj hc⟩

/-- A utility continuous and injective on `[a, b]` has exactly one risk premium for every law
carried by `[a, b]`. -/
theorem existsUnique_isLawRiskPremium (hu : ContinuousOn u (Icc a b))
    (hinj : InjOn u (Icc a b)) (hμ : ValueDistribution.IsSupportedOnInterval μ a b) :
    ∃! π, IsLawRiskPremium u (Icc a b) μ π :=
  let ⟨π, hπ⟩ := exists_isLawRiskPremium hu hμ
  ⟨π, hπ, fun _ hπ' ↦ hπ'.eq_of_injOn hinj hπ⟩

/-! ### Sign under risk aversion -/

/-- On a closed convex wealth domain that carries the law, a certainty equivalent of a continuous,
concave and strictly increasing utility is at most the mean. The law must have integrable wealth,
and the certainty-equivalent predicate supplies integrability of utility. -/
theorem IsLawCertaintyEquivalent.le_integral_of_isClosed (hu : ContinuousOn u I)
    (hconc : ConcaveOn ℝ I u) (hmono : StrictMonoOn u I) (hI : IsClosed I)
    (hμ : ∀ᵐ w ∂(μ : Measure ℝ), w ∈ I) (hint : Integrable id (μ : Measure ℝ)) {c : ℝ}
    (hc : IsLawCertaintyEquivalent u I μ c) : c ≤ ∫ w, w ∂(μ : Measure ℝ) := by
  refine (hmono.le_iff_le hc.1 (hconc.1.integral_mem hI hμ hint)).mp ?_
  rw [hc.2.2]
  exact hconc.le_map_integral hu hI hμ hint hc.2.1

/-- A risk premium on a closed convex wealth domain that carries the law is nonnegative when the
utility is continuous, concave and strictly increasing on that domain. -/
theorem IsLawRiskPremium.nonneg_of_isClosed (hu : ContinuousOn u I) (hconc : ConcaveOn ℝ I u)
    (hmono : StrictMonoOn u I) (hI : IsClosed I) (hμ : ∀ᵐ w ∂(μ : Measure ℝ), w ∈ I) {π : ℝ}
    (hπ : IsLawRiskPremium u I μ π) : 0 ≤ π := by
  have h := hπ.isLawCertaintyEquivalent.le_integral_of_isClosed hu hconc hmono hI hμ hπ.1
  linarith

/-- For a utility that is continuous, concave and strictly increasing on `[a, b]`, a certainty
equivalent of a law carried by `[a, b]` is at most the mean. This is Jensen's inequality for the
integral, read through the strictly increasing utility. -/
theorem IsLawCertaintyEquivalent.le_integral (hu : ContinuousOn u (Icc a b))
    (hconc : ConcaveOn ℝ (Icc a b) u) (hmono : StrictMonoOn u (Icc a b))
    (hμ : ValueDistribution.IsSupportedOnInterval μ a b) {c : ℝ}
    (hc : IsLawCertaintyEquivalent u (Icc a b) μ c) : c ≤ ∫ w, w ∂(μ : Measure ℝ) :=
  hc.le_integral_of_isClosed hu hconc hmono isClosed_Icc hμ hμ.integrable_id

/-- For a utility that is continuous, concave and strictly increasing on `[a, b]`, a risk premium
of a law carried by `[a, b]` is nonnegative. -/
theorem IsLawRiskPremium.nonneg (hu : ContinuousOn u (Icc a b))
    (hconc : ConcaveOn ℝ (Icc a b) u) (hmono : StrictMonoOn u (Icc a b))
    (hμ : ValueDistribution.IsSupportedOnInterval μ a b) {π : ℝ}
    (hπ : IsLawRiskPremium u (Icc a b) μ π) : 0 ≤ π :=
  hπ.nonneg_of_isClosed hu hconc hmono isClosed_Icc hμ

/-! ### Agreement with finite lotteries -/

section Finite

variable {α : Type*} [Fintype α] {d : FinDist α} {x : α → ℝ}

/-- For the law of a finite lottery, the certainty-equivalent predicate is the finite one. No
regularity of the utility is assumed. -/
theorem isLawCertaintyEquivalent_outcomeLaw_iff {c : ℝ} :
    IsLawCertaintyEquivalent u I (d.outcomeLaw x) c ↔ IsCertaintyEquivalent u I d x c := by
  simp only [IsLawCertaintyEquivalent, IsCertaintyEquivalent, FinDist.integrable_outcomeLaw,
    FinDist.integral_outcomeLaw, true_and]

/-- For the law of a finite lottery, the risk-premium predicate is the finite one. No regularity
of the utility is assumed. -/
theorem isLawRiskPremium_outcomeLaw_iff {π : ℝ} :
    IsLawRiskPremium u I (d.outcomeLaw x) π ↔ IsRiskPremium u I d x π := by
  simp only [IsLawRiskPremium, IsRiskPremium, FinDist.integrable_outcomeLaw,
    FinDist.integral_id_outcomeLaw, isLawCertaintyEquivalent_outcomeLaw_iff, true_and]

/-- The law of a finite lottery is carried by `[a, b]` exactly when every outcome of positive
probability lies in `[a, b]`. This is the admissibility hypothesis of the finite results; outcomes
of zero probability are unrestricted. -/
theorem isSupportedOnInterval_outcomeLaw_iff :
    ValueDistribution.IsSupportedOnInterval (d.outcomeLaw x) a b ↔
      ∀ i, 0 < d.pmf i → x i ∈ Icc a b :=
  FinDist.ae_outcomeLaw_iff d x (Icc a b)

end Finite

end Decision

end MathEconLib
