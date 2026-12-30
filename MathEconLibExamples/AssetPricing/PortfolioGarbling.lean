/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.InfrastructureBudget
public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Robust portfolio choice under the common Blackwell order

Downstream client for the supportwise Blackwell converse proposed by Victor Xiao
in MathEconLib #476 and #2023. No claim about FinanceLib's private/unavailable API.
Portfolios are divisible long-only shares, with affine terminal wealth and one
fixed ex-ante mean–variance objective per prior. A common garbling can be removed
without randomizing the allocation; the saved variance is exact.
-/

@[expose] public section

namespace MathEconLibExamples.PortfolioGarbling
open MathEconLib.Probability MathEconLibExamples.PortfolioAllocation

variable {Θ Y Z I : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype I]

/-- The common garbling is averaged in the space of feasible shares, not in the
space of report-dependent optimal values. -/
noncomputable def lift (M : Y → FinDist Z) (w : Z → FinDist I) (y : Y) : FinDist I :=
  FinDist.finMixture (M y) w

/-- Wealth from a divisible allocation. -/
noncomputable def wealth {R : Type*} (r : I → Θ → ℝ) (w : R → FinDist I)
    (θ : Θ) (a : R) : ℝ := (w a).expect (fun i ↦ r i θ)

/-- Joint law of the prior state and conditional report. -/
noncomputable def jointLaw {R : Type*} [Fintype R] (π : FinDist Θ)
    (P : Θ → FinDist R) : FinDist (Θ × R) := by
  classical
  exact π.finMixture fun θ ↦ (P θ).map (Prod.mk θ)

private theorem joint_expect {R : Type*} [Fintype R] (π : FinDist Θ)
    (P : Θ → FinDist R) (f : Θ → R → ℝ) :
    (jointLaw π P).expect (fun a ↦ f a.1 a.2) =
      π.expect (fun θ ↦ (P θ).expect (f θ)) := by
  classical
  unfold jointLaw
  rw [FinDist.expect_finMixture]
  simp only [FinDist.expect_map, Function.comp_def]

/-- Existing ex-ante mean–variance score applied to the joint state/report law. -/
noncomputable def reportScore {R : Type*} [Fintype R] (π : FinDist Θ)
    (P : Θ → FinDist R) (r : I → Θ → ℝ) (w : R → FinDist I) (γ : ℝ) : ℝ  :=
  score (jointLaw π P) γ (fun a ↦ wealth r w a.1 a.2)

/-- Ex-ante expectation over the state and its conditional report. -/
noncomputable def moment {R : Type*} [Fintype R] (π : FinDist Θ)
    (P : Θ → FinDist R) (f : Θ → R → ℝ) : ℝ :=
  π.expect (fun θ ↦ (P θ).expect (f θ))

private theorem reportScore_eq {R : Type*} [Fintype R] (π : FinDist Θ)
    (P : Θ → FinDist R) (r : I → Θ → ℝ) (w : R → FinDist I) (γ : ℝ) :
    reportScore π P r w γ = moment π P (wealth r w) -
      γ / 2 * (moment π P (fun θ a ↦ (wealth r w θ a)^2) -
        moment π P (wealth r w)^2) := by
  classical
  let J := jointLaw π P
  let f : Θ × R → ℝ := fun a ↦ wealth r w a.1 a.2
  change J.expect f - γ / 2 * (J.expect (f * f) - J.expect f * J.expect f) = _
  have hs : (f * f) = (fun a ↦ f a ^ 2) := by
    funext a
    exact (pow_two _).symm
  rw [hs]
  simp only [← pow_two]
  change (jointLaw π P).expect
      (fun a ↦ wealth r w a.1 a.2) - γ / 2 *
      ((jointLaw π P).expect
        (fun a ↦ (wealth r w a.1 a.2)^2) -
       ((jointLaw π P).expect
        (fun a ↦ wealth r w a.1 a.2))^2) = _
  rw [joint_expect π P (wealth r w), joint_expect π P (fun θ a ↦ (wealth r w θ a)^2)]
  rfl

omit [Fintype Θ] [Fintype Y] in
/-- Every row's wealth equals the conditional mean of the garbled policy. -/
theorem wealth_lift (M : Y → FinDist Z) (r : I → Θ → ℝ)
    (w : Z → FinDist I) (θ : Θ) (y : Y) :
    wealth r (lift M w) θ y = (M y).expect (wealth r w θ) := by
  exact FinDist.expect_finMixture (M y) w (fun i ↦ r i θ)

private theorem square_gap {R : Type*} [Fintype R] (d : FinDist R) (f : R → ℝ) :
    d.expect (fun a ↦ f a ^ 2) - d.expect f ^ 2 =
      d.expect (fun a ↦ (f a - d.expect f)^2) := by
  let m := d.expect f
  have h : (fun a ↦ (f a - m)^2) =
      (fun a ↦ f a^2 - (2*m)*f a + m^2) := by
    funext a
    ring
  change _ - m^2 = d.expect (fun a ↦ (f a - m)^2)
  rw [h]
  have he : (fun a ↦ f a^2 - (2*m)*f a + m^2) =
      (fun a ↦ f a^2 - (2*m)*f a) + (fun _ ↦ m^2) := rfl
  rw [he, FinDist.expect_add, FinDist.expect_const, FinDist.expect_sub]
  have hs : d.expect (fun a ↦ (2*m)*f a) = (2*m)*m := by
    exact d.expect_smul (2*m) f
  rw [hs]
  ring

/-- Risk removed by taking a divisible allocation instead of randomizing portfolios. -/
noncomputable def conditionalRisk (π : FinDist Θ) (P : Θ → FinDist Y)
    (M : Y → FinDist Z) (r : I → Θ → ℝ) (w : Z → FinDist I) : ℝ :=
  moment π P (fun θ y ↦ (M y).expect
    (fun z ↦ (wealth r w θ z - wealth r (lift M w) θ y)^2))

theorem conditionalRisk_nonneg (π : FinDist Θ) (P : Θ → FinDist Y)
    (M : Y → FinDist Z) (r : I → Θ → ℝ) (w : Z → FinDist I) :
    0 ≤ conditionalRisk π P M r w := by
  exact π.expect_nonneg _ (fun θ ↦ (P θ).expect_nonneg _
    (fun y ↦ (M y).expect_nonneg _ (fun z ↦ sq_nonneg _)))

/-- The first two moments are unaffected by replacing laws outside the prior support. -/
private theorem moment_congr {R : Type*} [Fintype R] (π : FinDist Θ)
    (P Q : Θ → FinDist R) (h : ∀ θ, 0 < π.pmf θ → P θ = Q θ)
    (f : Θ → R → ℝ) : moment π P f = moment π Q f := by
  unfold moment
  rw [FinDist.expect_eq_sum, FinDist.expect_eq_sum]
  apply Finset.sum_congr rfl
  intro θ _
  by_cases hp : 0 < π.pmf θ
  · rw [h θ hp]
  · rw [le_antisymm (le_of_not_gt hp) (π.nonneg θ), zero_smul, zero_smul]

/-- Exact gap, valid for signed risk parameter; monotonicity needs nonnegative risk
aversion. No prior-specific optimizing allocations are used. -/
theorem score_lift_gap (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (M : Y → FinDist Z) (r : I → Θ → ℝ) (w : Z → FinDist I) (γ : ℝ)
    (h : ∀ θ, 0 < π.pmf θ → Q θ = FinDist.finMixture (P θ) M) :
    reportScore π P r (lift M w) γ - reportScore π Q r w γ =
      γ / 2 * conditionalRisk π P M r w := by
  rw [reportScore_eq, reportScore_eq]
  rw [moment_congr π Q (fun θ ↦ FinDist.finMixture (P θ) M) h (wealth r w),
    moment_congr π Q (fun θ ↦ FinDist.finMixture (P θ) M) h
      (fun θ a ↦ (wealth r w θ a)^2)]
  have hm : moment π (fun θ ↦ FinDist.finMixture (P θ) M) (wealth r w) =
      moment π P (wealth r (lift M w)) := by
    unfold moment
    congr 1
    funext θ
    rw [FinDist.expect_finMixture]
    congr 1
    funext y
    exact (wealth_lift M r w θ y).symm
  have hv : moment π (fun θ ↦ FinDist.finMixture (P θ) M)
          (fun θ z ↦ (wealth r w θ z)^2) -
        moment π P (fun θ y ↦ (wealth r (lift M w) θ y)^2) =
        conditionalRisk π P M r w := by
    unfold conditionalRisk moment
    rw [← FinDist.expect_sub]
    congr 1
    funext θ
    rw [FinDist.expect_finMixture, ← FinDist.expect_sub]
    congr 1
    funext y
    change (M y).expect (fun z ↦ (wealth r w θ z)^2) -
      (wealth r (lift M w) θ y)^2 =
      (M y).expect (fun z ↦ (wealth r w θ z - wealth r (lift M w) θ y)^2)
    rw [wealth_lift, square_gap]
  rw [hm]
  rw [sub_eq_iff_eq_add.mp hv]
  ring

/-- Strict risk aversion is not required for weak dominance. The lifted policy
is a single feasible allocation rule independent of the ambiguity-set prior. -/
theorem score_lift_le (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (M : Y → FinDist Z) (r : I → Θ → ℝ) (w : Z → FinDist I) (γ : ℝ)
    (hγ : 0 ≤ γ)
    (h : ∀ θ, 0 < π.pmf θ → Q θ = FinDist.finMixture (P θ) M) :
    reportScore π Q r w γ ≤ reportScore π P r (lift M w) γ := by
  apply sub_nonneg.mp
  rw [score_lift_gap π P Q M r w γ h]
  exact mul_nonneg (div_nonneg hγ (by norm_num))
    (conditionalRisk_nonneg π P M r w)

/-- Uniform floor certificate over arbitrary prior family, without assuming an
optimizer or introducing a convention for the infimum of an empty family. -/
theorem robust_floor (K : Set (FinDist Θ)) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (M : Y → FinDist Z) (r : I → Θ → ℝ) (w : Z → FinDist I) (γ L : ℝ)
    (hγ : 0 ≤ γ)
    (h : ∀ π ∈ K, ∀ θ, 0 < π.pmf θ → Q θ = FinDist.finMixture (P θ) M)
    (hL : ∀ π ∈ K, L ≤ reportScore π Q r w γ) :
    ∀ π ∈ K, L ≤ reportScore π P r (lift M w) γ :=
  fun π hπ ↦ (hL π hπ).trans (score_lift_le π P Q M r w γ hγ (h π hπ))

private theorem expect_zero_iff {A : Type*} [Fintype A] (d : FinDist A) (f : A → ℝ)
    (hf : ∀ a, 0 ≤ f a) : d.expect f = 0 ↔ ∀ a, 0 < d.pmf a → f a = 0 := by
  rw [FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  constructor
  · intro h a ha
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (d.nonneg b) (hf b)).mp h a (Finset.mem_univ a)
    exact (mul_eq_zero.mp hz).resolve_left ha.ne'
  · intro h
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : 0 < d.pmf a
    · rw [h a ha, mul_zero]
    · rw [le_antisymm (le_of_not_gt ha) (d.nonneg a), zero_mul]

/-- Zero lost variance iff every reachable old allocation has the identical payoff
within its garbling row; null states, null first reports and null garbling branches
do not enter the test. -/
theorem conditionalRisk_eq_zero_iff (π : FinDist Θ) (P : Θ → FinDist Y)
    (M : Y → FinDist Z) (r : I → Θ → ℝ) (w : Z → FinDist I) :
    conditionalRisk π P M r w = 0 ↔
      ∀ θ, 0 < π.pmf θ → ∀ y, 0 < (P θ).pmf y →
        ∀ z, 0 < (M y).pmf z →
          wealth r w θ z = wealth r (lift M w) θ y := by
  unfold conditionalRisk moment
  rw [expect_zero_iff π _ (fun θ ↦ (P θ).expect_nonneg _
    (fun y ↦ (M y).expect_nonneg _ (fun z ↦ sq_nonneg _)))]
  simp_rw [expect_zero_iff (P _) _ (fun y ↦ (M y).expect_nonneg _ (fun z ↦ sq_nonneg _)),
    expect_zero_iff (M _) _ (fun z ↦ sq_nonneg _), sq_eq_zero_iff, sub_eq_zero]

/-- At strictly positive risk aversion, equality holds precisely when no
reachable garbling branch changes terminal wealth. -/
theorem score_lift_eq_iff (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (M : Y → FinDist Z) (r : I → Θ → ℝ) (w : Z → FinDist I) (γ : ℝ)
    (hγ : 0 < γ)
    (h : ∀ θ, 0 < π.pmf θ → Q θ = FinDist.finMixture (P θ) M) :
    reportScore π P r (lift M w) γ = reportScore π Q r w γ ↔
      ∀ θ, 0 < π.pmf θ → ∀ y, 0 < (P θ).pmf y →
        ∀ z, 0 < (M y).pmf z → wealth r w θ z = wealth r (lift M w) θ y := by
  rw [← sub_eq_zero, score_lift_gap π P Q M r w γ h, mul_eq_zero]
  simp only [(div_pos hγ (by norm_num : (0 : ℝ) < 2)).ne', false_or]
  exact conditionalRisk_eq_zero_iff π P M r w

end MathEconLibExamples.PortfolioGarbling
