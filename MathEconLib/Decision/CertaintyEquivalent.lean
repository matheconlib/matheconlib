/-
Copyright (c) 2026 Siyang Liu, Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siyang Liu, Bradford Cowgill
-/
module

public import MathEconLib.Decision.RiskAversion
public import MathEconLib.Probability.FinDist.IncreasingConcave
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Certainty equivalents and risk premia of finite lotteries

A lottery over final wealth is a finite distribution `d : FinDist α` together with an assignment
`x : α → ℝ` of outcomes to its atoms. For a utility `u` with domain `I ⊆ ℝ`:

* `c` is a **certainty equivalent** when `c ∈ I` and `u c = E[u(x)]`;
* `π` is a **risk premium** when `E[x] - π` is a certainty equivalent.

Both are predicates. They state the defining equation of a candidate value and do not assert that
the outcomes of the lottery lie in `I`. The existence and sign results therefore carry the
admissibility hypothesis of `LotteryRiskAverse`: every outcome with positive probability lies in
`I`. Regularity of `u`, uniqueness and nonnegativity are hypotheses or conclusions of theorems, and
no certainty-equivalent or premium function is selected.

## Main definitions

* `MathEconLib.Decision.IsCertaintyEquivalent`: `c ∈ I ∧ u c = d.expect (u ∘ x)`.
* `MathEconLib.Decision.IsRiskPremium`: `d.expect x - π` is a certainty equivalent.

## Main statements

* `MathEconLib.Decision.exists_isCertaintyEquivalent`: a utility continuous on a convex domain has
  a certainty equivalent for every admissible lottery. No monotonicity is assumed.
* `MathEconLib.Decision.IsCertaintyEquivalent.eq_of_injOn`: a utility injective on `I` has at most
  one certainty equivalent.
* `MathEconLib.Decision.existsUnique_isRiskPremium`: existence and uniqueness of the risk premium.
* `MathEconLib.Decision.IsCertaintyEquivalent.le_expect`: under risk aversion and strict
  monotonicity, a certainty equivalent is at most the expected outcome.
* `MathEconLib.Decision.IsCertaintyEquivalent.le_of_increasingConcaveLE`: increasing concave
  order lifts to the certainty equivalents for strictly increasing, concave utility.
* `MathEconLib.Decision.IsRiskPremium.nonneg`: under the same hypotheses, a risk premium is
  nonnegative.
* `MathEconLib.Decision.LotteryRiskAverse.expect_const_add_le`: a risk-averse utility rejects every
  zero-mean increment to a sure wealth.
* `MathEconLib.Decision.lotteryRiskAverse_iff_forall_expect_const_add_le`: on a convex domain,
  risk aversion against finite lotteries is equivalent to the wealth form, which rejects zero-mean
  increments at every wealth in the domain.

## Implementation notes

The premium is defined through the certainty-equivalent predicate, and the premium results are
derived from the certainty-equivalent results through
`isCertaintyEquivalent_iff_isRiskPremium_expect_sub`.

For a lottery `x a = w + z a` over an initial wealth `w` and an increment `z`, the expected outcome
is `w + E[z]` (`FinDist.expect_const_add`), so `π` is a risk premium exactly when `w + E[z] - π` is
a certainty equivalent, and when `w - π` is one if `E[z] = 0`.

The wealth form requires `w ∈ I` and every label of the increment to give an outcome in `I`, whereas
`LotteryRiskAverse` requires only the outcomes with positive probability to lie in `I`. The label
difference is immaterial, because outcomes with zero probability enter neither expectation. The
clause `w ∈ I` matters on a non-convex domain: on `{0, 1}` the wealth form never evaluates `u` at
the mean `1 / 2` of the fair coin, while `LotteryRiskAverse` does. The implication from
`LotteryRiskAverse` to the wealth form therefore needs no convexity, and the converse does.

Ported and redesigned from Siyang Liu's `lean_for_finance` library
(`AssetPricing/Preferences/{Basic,ExpectedUtility}.lean`). The source indexes gambles by `Fin n`
through a `Gamble` record over an initial wealth; here a lottery is a `FinDist` on any finite type
with final-wealth outcomes. The source proves existence and uniqueness of the premium for a
continuous, strictly increasing utility; here existence needs continuity only and uniqueness needs
injectivity only. The source proves the sign result for a concave utility; here the hypothesis is
`LotteryRiskAverse`, which is equivalent on a convex domain. The worked examples are in
`MathEconLibExamples/Decision/CertaintyEquivalent.lean`.

## References

Kerry E. Back (2017), *Asset Pricing and Portfolio Choice Theory*, 2nd ed., Oxford University
Press, §1.2, p. 8. <https://doi.org/10.1093/acprof:oso/9780190241148.003.0001>
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Decision

variable {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} {d : FinDist α} {x : α → ℝ}

/-- `c` is a **certainty equivalent** of the lottery `(d, x)` for the utility `u` on `I`: it lies
in `I` and its utility equals the expected utility of the lottery, `u c = E[u(x)]`.

The predicate does not require the outcomes of the lottery to lie in `I`. -/
def IsCertaintyEquivalent (u : ℝ → ℝ) (I : Set ℝ) (d : FinDist α) (x : α → ℝ) (c : ℝ) : Prop :=
  c ∈ I ∧ u c = d.expect (u ∘ x)

/-- `π` is a **risk premium** of the lottery `(d, x)` for the utility `u` on `I`: the expected
outcome less `π` is a certainty equivalent, `u (E[x] - π) = E[u(x)]`. -/
def IsRiskPremium (u : ℝ → ℝ) (I : Set ℝ) (d : FinDist α) (x : α → ℝ) (π : ℝ) : Prop :=
  IsCertaintyEquivalent u I d x (d.expect x - π)

/-! ### Comparison -/

/-- For strictly increasing, concave utility on a convex domain containing both payoff ranges,
the higher lottery in increasing concave order has a greater or equal certainty equivalent. -/
theorem IsCertaintyEquivalent.le_of_increasingConcaveLE {β : Type*} [Fintype β]
    {e : FinDist β} {y : β → ℝ} {cx cy : ℝ} (hcx : IsCertaintyEquivalent u I d x cx)
    (hcy : IsCertaintyEquivalent u I e y cy) (horder : FinDist.IncreasingConcaveLE d x e y)
    (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I) (hm : StrictMonoOn u I) (hc : ConcaveOn ℝ I u) :
    cx ≤ cy := by
  apply (hm.le_iff_le hcx.1 hcy.1).mp
  rw [hcx.2, hcy.2]
  exact (FinDist.increasingConcaveLE_iff_expect_le_on hc.1 hx hy).mp horder u hm.monotoneOn hc

/-! ### Conversion between certainty equivalents and risk premia -/

/-- `π` is a risk premium exactly when the expected outcome less `π` is a certainty equivalent. -/
theorem isRiskPremium_iff_isCertaintyEquivalent_expect_sub {π : ℝ} :
    IsRiskPremium u I d x π ↔ IsCertaintyEquivalent u I d x (d.expect x - π) :=
  Iff.rfl

/-- `c` is a certainty equivalent exactly when the expected outcome less `c` is a risk premium. -/
theorem isCertaintyEquivalent_iff_isRiskPremium_expect_sub {c : ℝ} :
    IsCertaintyEquivalent u I d x c ↔ IsRiskPremium u I d x (d.expect x - c) := by
  rw [IsRiskPremium, sub_sub_cancel]

alias ⟨IsRiskPremium.isCertaintyEquivalent, _⟩ :=
  isRiskPremium_iff_isCertaintyEquivalent_expect_sub

alias ⟨IsCertaintyEquivalent.isRiskPremium, _⟩ :=
  isCertaintyEquivalent_iff_isRiskPremium_expect_sub

/-! ### Existence -/

/-- A utility that is continuous on a convex domain has a certainty equivalent for every lottery
whose outcomes with positive probability lie in the domain. The image of the domain is an interval,
and the expected utility is a mean of points of that interval. No monotonicity is assumed. -/
theorem exists_isCertaintyEquivalent (hI : Convex ℝ I) (hu : ContinuousOn u I) (d : FinDist α)
    {x : α → ℝ} (hx : ∀ a, 0 < d.pmf a → x a ∈ I) : ∃ c, IsCertaintyEquivalent u I d x c := by
  have hconv : Convex ℝ (u '' I) := (hI.isPreconnected.image u hu).ordConnected.convex
  obtain ⟨c, hc, hce⟩ := FinDist.expect_mem_of_convex hconv d (x := u ∘ x)
    fun a ha ↦ Set.mem_image_of_mem u (hx a ha)
  exact ⟨c, hc, hce⟩

/-- A utility that is continuous on a convex domain has a risk premium for every lottery whose
outcomes with positive probability lie in the domain. -/
theorem exists_isRiskPremium (hI : Convex ℝ I) (hu : ContinuousOn u I) (d : FinDist α)
    {x : α → ℝ} (hx : ∀ a, 0 < d.pmf a → x a ∈ I) : ∃ π, IsRiskPremium u I d x π :=
  let ⟨c, hc⟩ := exists_isCertaintyEquivalent hI hu d hx
  ⟨d.expect x - c, hc.isRiskPremium⟩

/-! ### Uniqueness -/

/-- A utility that is injective on its domain has at most one certainty equivalent. -/
theorem IsCertaintyEquivalent.eq_of_injOn (hu : Set.InjOn u I) {c₁ c₂ : ℝ}
    (h₁ : IsCertaintyEquivalent u I d x c₁) (h₂ : IsCertaintyEquivalent u I d x c₂) : c₁ = c₂ :=
  hu h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)

/-- A utility that is injective on its domain has at most one risk premium. -/
theorem IsRiskPremium.eq_of_injOn (hu : Set.InjOn u I) {π₁ π₂ : ℝ}
    (h₁ : IsRiskPremium u I d x π₁) (h₂ : IsRiskPremium u I d x π₂) : π₁ = π₂ := by
  have h : d.expect x - π₁ = d.expect x - π₂ :=
    h₁.isCertaintyEquivalent.eq_of_injOn hu h₂.isCertaintyEquivalent
  linarith

/-- A utility that is continuous and injective on a convex domain has exactly one certainty
equivalent for every lottery whose outcomes with positive probability lie in the domain. -/
theorem existsUnique_isCertaintyEquivalent (hI : Convex ℝ I) (hu : ContinuousOn u I)
    (hinj : Set.InjOn u I) (d : FinDist α) {x : α → ℝ} (hx : ∀ a, 0 < d.pmf a → x a ∈ I) :
    ∃! c, IsCertaintyEquivalent u I d x c :=
  let ⟨c, hc⟩ := exists_isCertaintyEquivalent hI hu d hx
  ⟨c, hc, fun _ h ↦ h.eq_of_injOn hinj hc⟩

/-- A utility that is continuous and injective on a convex domain has exactly one risk premium for
every lottery whose outcomes with positive probability lie in the domain. A strictly increasing
utility is injective (`StrictMonoOn.injOn`). -/
theorem existsUnique_isRiskPremium (hI : Convex ℝ I) (hu : ContinuousOn u I)
    (hinj : Set.InjOn u I) (d : FinDist α) {x : α → ℝ} (hx : ∀ a, 0 < d.pmf a → x a ∈ I) :
    ∃! π, IsRiskPremium u I d x π :=
  let ⟨π, hπ⟩ := exists_isRiskPremium hI hu d hx
  ⟨π, hπ, fun _ h ↦ h.eq_of_injOn hinj hπ⟩

/-! ### Sign of the risk premium -/

/-- For a risk-averse, strictly increasing utility on a convex domain, a certainty equivalent of an
admissible lottery is at most its expected outcome. Weak monotonicity is not enough: for a constant
utility every point of the domain is a certainty equivalent. -/
theorem IsCertaintyEquivalent.le_expect (hI : Convex ℝ I) (hra : LotteryRiskAverse u I)
    (hmono : StrictMonoOn u I) (hx : ∀ a, 0 < d.pmf a → x a ∈ I) {c : ℝ}
    (hc : IsCertaintyEquivalent u I d x c) : c ≤ d.expect x := by
  refine (hmono.le_iff_le hc.1 (FinDist.expect_mem_of_convex hI d hx)).mp ?_
  rw [hc.2]
  exact hra.expect_comp_le d x hx

/-- For a risk-averse, strictly increasing utility on a convex domain, a risk premium of an
admissible lottery is nonnegative. -/
theorem IsRiskPremium.nonneg (hI : Convex ℝ I) (hra : LotteryRiskAverse u I)
    (hmono : StrictMonoOn u I) (hx : ∀ a, 0 < d.pmf a → x a ∈ I) {π : ℝ}
    (hπ : IsRiskPremium u I d x π) : 0 ≤ π := by
  have h : d.expect x - π ≤ d.expect x :=
    hπ.isCertaintyEquivalent.le_expect hI hra hmono hx
  linarith

/-! ### Wealth form -/

/-- For a lottery `w + z` over an initial wealth `w`, `π` is a risk premium exactly when
`w + E[z] - π` is a certainty equivalent. -/
theorem isRiskPremium_const_add_iff {w π : ℝ} {z : α → ℝ} :
    IsRiskPremium u I d (fun a ↦ w + z a) π ↔
      IsCertaintyEquivalent u I d (fun a ↦ w + z a) (w + d.expect z - π) := by
  rw [IsRiskPremium, FinDist.expect_const_add]

/-- For a lottery `w + z` with a zero-mean increment `z`, `π` is a risk premium exactly when
`w - π` is a certainty equivalent. -/
theorem isRiskPremium_const_add_iff_of_expect_eq_zero {w π : ℝ} {z : α → ℝ}
    (hz : d.expect z = 0) :
    IsRiskPremium u I d (fun a ↦ w + z a) π ↔
      IsCertaintyEquivalent u I d (fun a ↦ w + z a) (w - π) := by
  rw [isRiskPremium_const_add_iff, hz, add_zero]

/-- A risk-averse utility rejects every zero-mean increment `z` to a sure wealth `w`:
`E[u(w + z)] ≤ u w`. Only the outcomes with positive probability must lie in `I`, and `I` need not
be convex. -/
theorem LotteryRiskAverse.expect_const_add_le (hu : LotteryRiskAverse u I) (d : FinDist α)
    {z : α → ℝ} (hz : d.expect z = 0) {w : ℝ} (hmem : ∀ a, 0 < d.pmf a → w + z a ∈ I) :
    d.expect (fun a ↦ u (w + z a)) ≤ u w := by
  have h := hu.expect_comp_le d (fun a ↦ w + z a) hmem
  rwa [FinDist.expect_const_add, hz, add_zero] at h

/-- On a convex domain, a utility that rejects every zero-mean increment at every wealth in the
domain is risk averse against finite lotteries. A two-point increment around the mean of two points
of the domain gives the concavity inequality. -/
theorem lotteryRiskAverse_of_forall_expect_const_add_le (hI : Convex ℝ I)
    (hu : ∀ w ∈ I, ∀ (n : ℕ) (d : FinDist (Fin n)) (z : Fin n → ℝ), d.expect z = 0 →
      (∀ i, w + z i ∈ I) → d.expect (fun i ↦ u (w + z i)) ≤ u w) :
    LotteryRiskAverse u I := by
  refine lotteryRiskAverse_of_concaveOn ⟨hI, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := by linarith
  let weight : unitInterval := ⟨a, ha, by linarith⟩
  set m := a • x + (1 - a) • y with hm
  -- At wealth `m`, the increment is `x - m` with probability `a` and `y - m` with probability
  -- `1 - a`. It has mean zero, and its outcomes `x` and `y` lie in `I`.
  have h := hu m (hI hx hy ha hb hab) 2
    (FinDist.mixture weight (FinDist.pure 0) (FinDist.pure 1)) ![x - m, y - m]
    (by simp [FinDist.expect_mixture, FinDist.expect_pure, weight, hm]; ring)
    (by intro i; fin_cases i <;> simp [hx, hy])
  simpa [FinDist.expect_mixture, FinDist.expect_pure, weight] using h

/-- On a convex domain, risk aversion against finite lotteries is equivalent to the wealth form:
at every wealth `w ∈ I`, every zero-mean increment whose outcomes all lie in `I` is rejected. The
forward implication is `LotteryRiskAverse.expect_const_add_le` and needs no convexity. -/
theorem lotteryRiskAverse_iff_forall_expect_const_add_le (hI : Convex ℝ I) :
    LotteryRiskAverse u I ↔
      ∀ w ∈ I, ∀ (n : ℕ) (d : FinDist (Fin n)) (z : Fin n → ℝ), d.expect z = 0 →
        (∀ i, w + z i ∈ I) → d.expect (fun i ↦ u (w + z i)) ≤ u w :=
  ⟨fun hu _ _ _ d _ hz hmem ↦ hu.expect_const_add_le d hz fun i _ ↦ hmem i,
    lotteryRiskAverse_of_forall_expect_const_add_le hI⟩

end MathEconLib.Decision
