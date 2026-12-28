/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A mean–variance test for capital allocation

The alternatives are state payoffs. Constraints on the portfolios that produce them
enter through the feasible set. No inverse covariance matrix or full support is needed.
The objective is a preference assumption, with risk penalty γ / 2 per unit of variance.

See [Markowitz (1952), Portfolio Selection](https://doi.org/10.1111/j.1540-6261.1952.tb01525.x).
-/

@[expose] public section

namespace MathEconLibExamples.PortfolioAllocation

open MathEconLib MathEconLib.Preferences MathEconLib.Probability

variable {Ω : Type*} [Fintype Ω] (π : FinDist Ω)

/-- Expectation as a linear map on state payoffs. -/
noncomputable def mean : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun := π.expect
  map_add' := π.expect_add
  map_smul' := π.expect_smul

/-- Covariance with a given portfolio, linear in the proposed exposure. -/
noncomputable def cov (x : Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun y := mean π (x * y) - mean π x * mean π y
  map_add' y z := by rw [mul_add, map_add, map_add]; ring
  map_smul' a y := by
    rw [mul_smul_comm, map_smul, map_smul]
    simp only [RingHom.id_apply, smul_eq_mul]
    ring

/-- The two exposures enter symmetrically. -/
theorem cov_comm (x y : Ω → ℝ) : cov π x y = cov π y x := by
  change mean π (x * y) - mean π x * mean π y = mean π (y * x) - mean π y * mean π x
  rw [mul_comm x y, mul_comm (mean π x)]

/-- Diagonal covariance is the expected squared deviation. -/
theorem variance_eq (x : Ω → ℝ) :
    cov π x x = π.expect (fun w ↦ (x w - π.expect x) ^ 2) := by
  have h : (fun w ↦ (x w - π.expect x) ^ 2) =
      x * x - (2 * mean π x) • x + (fun _ ↦ (mean π x) ^ 2) := by
    funext w
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    change (x w - mean π x) ^ 2 = _
    ring
  rw [h]
  change mean π (x * x) - mean π x * mean π x = mean π _
  rw [map_add, map_sub, map_smul, smul_eq_mul]
  have hc (c : ℝ) : mean π (fun _ ↦ c) = c := π.expect_const c
  rw [hc]
  ring

/-- Variance is nonnegative even with null states. -/
theorem variance_nonneg (x : Ω → ℝ) : 0 ≤ cov π x x := by
  rw [variance_eq]
  exact π.expect_nonneg _ fun _ ↦ sq_nonneg _

variable (γ : ℝ)

/-- Mean payoff net of the variance penalty. -/
noncomputable def score (x : Ω → ℝ) : ℝ := mean π x - γ / 2 * cov π x x

/-- First-order gain from an exposure at the current portfolio. -/
noncomputable def marginal (x : Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] ℝ :=
  mean π - γ • cov π x

/-- Exact change for any signed trade size. -/
theorem score_change (x d : Ω → ℝ) (t : ℝ) :
    score π γ (x + t • d) - score π γ x =
      t * marginal π γ x d - t ^ 2 * (γ / 2 * cov π d d) := by
  unfold score
  rw [map_add, map_smul, map_add, map_smul, cov_comm π _ x, cov_comm π _ d,
    map_add, map_add, map_smul, map_smul, cov_comm π d x]
  simp only [marginal, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- A nonpositive marginal on every feasible displacement suffices even for a
nonconvex feasible set. The exact second-order cost can only strengthen the test. -/
theorem optimal_of_marginal {S : Set (Ω → ℝ)} {x : Ω → ℝ} (hγ : 0 ≤ γ) (hx : x ∈ S)
    (h : ∀ y ∈ S, marginal π γ x (y - x) ≤ 0) :
    x ∈ Choice.maximizers (Preference.ofUtility (score π γ)) S := by
  refine (Choice.mem_maximizers_ofUtility _).2 ⟨hx, fun y hy ↦ ?_⟩
  have hd := score_change π γ x (y - x) 1
  rw [one_smul, add_sub_cancel] at hd
  change score π γ y ≤ score π γ x
  linarith only [hd, h y hy, mul_nonneg hγ (variance_nonneg π (y - x))]

/-- Along a feasible segment, a positive first-order gain would pay for a sufficiently
small trade. The step used here also works when the trade has zero variance. -/
theorem marginal_nonpos {S : Set (Ω → ℝ)} {x : Ω → ℝ} (hγ : 0 ≤ γ)
    (hx : x ∈ Choice.maximizers (Preference.ofUtility (score π γ)) S)
    (d : Ω → ℝ) (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x + t • d ∈ S) :
    marginal π γ x d ≤ 0 := by
  by_contra! h
  let a := marginal π γ x d
  let b := γ / 2 * cov π d d
  have ha : 0 < a := h
  have hb : 0 ≤ b := mul_nonneg (div_nonneg hγ (by norm_num : (0 : ℝ) ≤ 2)) (variance_nonneg π d)
  have hd := add_pos_of_pos_of_nonneg ha hb
  let t := a / (a + b)
  have ht : 0 < t := div_pos ha hd
  have ht' : t ≤ 1 := (div_le_one hd).2 (le_add_of_nonneg_right hb)
  have he : t * (a + b) = a := div_mul_cancel₀ _ hd.ne'
  have hs : score π γ (x + t • d) ≤ score π γ x :=
    ((Choice.mem_maximizers_ofUtility _).mp hx).2 (hseg t ht.le ht')
  have hc := score_change π γ x d t
  change _ = t * a - t ^ 2 * b at hc
  have htB : 0 < a - t * b := by linarith only [he, mul_pos ht ha]
  linarith only [hc, hs, mul_pos ht htB]

/-- On a convex payoff set, the test is also necessary. -/
theorem optimal_iff {S : Set (Ω → ℝ)} (hγ : 0 ≤ γ) (hS : Convex ℝ S) (x : Ω → ℝ) :
    x ∈ Choice.maximizers (Preference.ofUtility (score π γ)) S ↔
      x ∈ S ∧ ∀ y ∈ S, marginal π γ x (y - x) ≤ 0 := by
  refine ⟨fun hx ↦ ⟨hx.1, fun y hy ↦ marginal_nonpos π γ hγ hx _ ?_⟩,
    fun h ↦ optimal_of_marginal π γ hγ h.1 h.2⟩
  intro t ht ht'
  have he : x + t • (y - x) = (1 - t) • x + t • y := by
    rw [sub_smul, one_smul, smul_sub, sub_add_eq_add_sub, add_sub_assoc]
  rw [he]
  exact hS hx.1 hy (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)

/-- Two optimal portfolios have identical payoffs in every positive-probability state
when risk aversion is strict. Their weights may differ, for example with duplicate assets. -/
theorem optimal_payoffs_eq {S : Set (Ω → ℝ)} (hγ : 0 < γ) (hS : Convex ℝ S)
    {x y : Ω → ℝ} (hx : x ∈ Choice.maximizers (Preference.ofUtility (score π γ)) S)
    (hy : y ∈ Choice.maximizers (Preference.ofUtility (score π γ)) S)
    {w : Ω} (hw : 0 < π.pmf w) : x w = y w := by
  have step (a b : Ω → ℝ)
      (ha : a ∈ Choice.maximizers (Preference.ofUtility (score π γ)) S)
      (hb : b ∈ Choice.maximizers (Preference.ofUtility (score π γ)) S) :
      cov π (b - a) (b - a) = 0 ∧ marginal π γ a (b - a) = 0 := by
    have hm := ((optimal_iff π γ hγ.le hS a).mp ha).2 b hb.1
    have hv := variance_nonneg π (b - a)
    have hs : score π γ a ≤ score π γ b :=
      ((Choice.mem_maximizers_ofUtility _).mp hb).2 ha.1
    have he := score_change π γ a (b - a) 1
    rw [one_smul, add_sub_cancel] at he
    have hz : γ * cov π (b - a) (b - a) = 0 := by
      linarith only [he, hm, hs, mul_nonneg hγ.le hv]
    exact ⟨(mul_eq_zero.mp hz).resolve_left hγ.ne', by linarith only [he, hm, hs, hz]⟩
  obtain ⟨hv, hm⟩ := step x y hx hy
  let d := y - x
  let sq := fun s ↦ (d s - π.expect d) ^ 2
  have hzero : π.expect sq = 0 := (variance_eq π d).symm.trans hv
  have hpoint (s : Ω) (hs : 0 < π.pmf s) : d s = π.expect d := by
    let negSq := fun i ↦ (0 : ℝ) - sq i
    have hn : π.expect negSq = 0 := by
      unfold negSq
      rw [FinDist.expect_sub, FinDist.expect_const, hzero, sub_zero]
    have hl : ∀ i, negSq i ≤ π.expect negSq := by
      intro i
      rw [hn]
      exact sub_nonpos.mpr (sq_nonneg _)
    have h := FinDist.eq_expect_of_pmf_pos_of_forall_le_expect hl hs
    rw [hn] at h
    have hz : (d s - π.expect d) ^ 2 = 0 := (sub_eq_zero.mp h).symm
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  have hc : cov π x d = 0 := by
    change π.expect (x * d) - π.expect x * π.expect d = 0
    rw [sub_eq_zero, mul_comm (π.expect x)]
    change _ = (π.expect d) • π.expect x
    rw [← π.expect_smul]
    apply le_antisymm <;> apply π.expect_mono_of_support <;> intro i hi <;>
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
        hpoint i (Finset.mem_filter.mp hi).2, mul_comm, le_refl]
  change mean π d - γ * cov π x d = 0 at hm
  rw [hc, mul_zero, sub_zero] at hm
  exact (sub_eq_zero.mp ((hpoint w hw).trans hm)).symm

end MathEconLibExamples.PortfolioAllocation
