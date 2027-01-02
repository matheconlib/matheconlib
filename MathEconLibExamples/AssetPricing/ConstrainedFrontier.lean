/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.PortfolioAllocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Minimum variance with one-sided trading restrictions

On a fixed-mean slice the direction toward another portfolio is available, but
the reverse direction may be barred. Orthogonality becomes an inequality.
This example takes feasible payoffs as given and makes no claim of attainment.
-/

@[expose] public section

namespace MathEconLibExamples.ConstrainedFrontier

open MathEconLib.Probability MathEconLibExamples.PortfolioAllocation

variable {Ω I K : Type*} [Fintype Ω] (π : FinDist Ω)

/-- The covariance term measures the departure from the unconstrained gap formula. -/
theorem gap (x y : Ω → ℝ) :
    cov π y y - cov π x x =
      cov π (y - x) (y - x) + 2 * cov π x (y - x) := by
  rw [map_sub, cov_comm π (y - x) y, cov_comm π (y - x) x,
    map_sub, map_sub, cov_comm π y x]
  ring

/-- A one-sided test for global minimum variance. The mean restriction is built
into S and no differentiability or constraint qualification is needed. -/
theorem minimum_iff {S : Set (Ω → ℝ)} (hs : Convex ℝ S) {x : Ω → ℝ} (hx : x ∈ S)
    (hm : ∀ y ∈ S, mean π y = mean π x) :
    (∀ y ∈ S, cov π x x ≤ cov π y y) ↔ ∀ y ∈ S, 0 ≤ cov π x (y - x) := by
  constructor
  · intro h y hy
    have ho : x ∈ MathEconLib.Choice.maximizers
        (MathEconLib.Preferences.Preference.ofUtility (score π 2)) S := by
      refine (MathEconLib.Choice.mem_maximizers_ofUtility _).2 ⟨hx, fun z hz ↦ ?_⟩
      change score π 2 z ≤ score π 2 x
      unfold score
      linarith only [hm z hz, h z hz]
    have hn := ((optimal_iff π 2 (by norm_num) hs x).mp ho).2 y hy
    change mean π (y - x) - 2 * cov π x (y - x) ≤ 0 at hn
    rw [map_sub, hm y hy] at hn
    linarith
  · intro h y hy
    linarith only [gap π x y, variance_nonneg π (y - x), h y hy]

/-- The residual variance lower bound is exact precisely for an uncorrelated trade. -/
theorem sharp_bound {S : Set (Ω → ℝ)} (hs : Convex ℝ S) {x y : Ω → ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hm : ∀ z ∈ S, mean π z = mean π x)
    (h : ∀ z ∈ S, cov π x x ≤ cov π z z) :
    cov π (y - x) (y - x) ≤ cov π y y - cov π x x ∧
      (cov π y y - cov π x x = cov π (y - x) (y - x) ↔ cov π x (y - x) = 0) := by
  rw [gap]
  have hp := (minimum_iff π hs hx hm).mp h y hy
  exact ⟨by linarith, by constructor <;> intro he <;> linarith⟩

variable [Fintype I] (asset : I → Ω → ℝ) (exposure : K → I → ℝ) (cap : K → ℝ) (r : ℝ)

/-- Long-only unit budgets with target mean r and arbitrary linear limits.
Zero-one rows bound sector weights. Negated rows encode minimum allocations. -/
def attainable : Set (Ω → ℝ) :=
  {x | mean π x = r ∧ ∃ w : FinDist I, w.expect asset = x ∧
    ∀ k, w.expect (exposure k) ≤ cap k}

/-- Mixing two eligible budgets preserves the return target and every limit. -/
theorem convex_attainable : Convex ℝ (attainable π asset exposure cap r) := by
  rintro x ⟨hx, w, hw, h⟩ y ⟨hy, v, hv, g⟩ a b ha hb hab
  have he : 1 - a = b := by linarith
  refine ⟨?_, FinDist.mixture ⟨a, ha, by linarith⟩ w v, ?_, fun k ↦ ?_⟩
  · rw [map_add, map_smul, map_smul, hx, hy, ← add_smul, hab, one_smul]
  · rw [FinDist.expect_mixture, hw, hv]
    change a • x + (1 - a) • y = _
    rw [he]
  · rw [FinDist.expect_mixture]
    change a * _ + (1 - a) * _ ≤ _
    rw [he]
    calc
      _ ≤ a * cap k + b * cap k :=
        add_le_add (mul_le_mul_of_nonneg_left (h k) ha) (mul_le_mul_of_nonneg_left (g k) hb)
      _ = _ := by rw [← add_mul, hab, one_mul]

/-- A complete certificate for the long-only frontier with sector mandates. -/
theorem long_only_iff {x : Ω → ℝ} (hx : x ∈ attainable π asset exposure cap r) :
    (∀ y ∈ attainable π asset exposure cap r, cov π x x ≤ cov π y y) ↔
      ∀ y ∈ attainable π asset exposure cap r, 0 ≤ cov π x (y - x) :=
  minimum_iff π (convex_attainable π asset exposure cap r) hx fun _ hy ↦ hy.1.trans hx.1.symm

end MathEconLibExamples.ConstrainedFrontier
