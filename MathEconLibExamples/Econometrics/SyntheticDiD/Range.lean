/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ranges of linear contrasts under moment constraints

Fixing any family of moments cuts out a closed subset of the finite probability
simplex. An anchor distribution makes that subset nonempty. A linear contrast
attains its endpoints, and mixtures of endpoint distributions attain every
intermediate value. This is a deterministic optimization statement.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

/-- The exact range of a linear contrast on an anchored moment fiber is a closed interval.
The family of moment restrictions need not be finite. -/
theorem moment_range {B J : Type*} [Fintype B] (w : FinDist B)
    (x : B → J → ℝ) (f : B → ℝ) :
    ∃ lo hi : ℝ, lo ≤ hi ∧
      (fun v : FinDist B ↦ v.expect f) ''
        {v : FinDist B | ∀ j, v.expect (fun i ↦ x i j) =
          w.expect (fun i ↦ x i j)} = Set.Icc lo hi := by
  let K : Set (FinDist B) :=
    {v | ∀ j, v.expect (fun i ↦ x i j) = w.expect (fun i ↦ x i j)}
  have hc (g : B → ℝ) : Continuous (fun v : FinDist B ↦ v.expect g) := by
    simp only [FinDist.expect_eq_sum, smul_eq_mul, FinDist.pmf]
    exact continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const
  have hK : IsClosed K := by
    change IsClosed {v : FinDist B | ∀ j, _}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_eq (hc (fun i ↦ x i j)) continuous_const
  have hn : K.Nonempty := ⟨w, fun _ ↦ rfl⟩
  obtain ⟨v₀, hv₀, hlo⟩ := hK.isCompact.exists_isMinOn hn (hc f).continuousOn
  obtain ⟨v₁, hv₁, hhi⟩ := hK.isCompact.exists_isMaxOn hn (hc f).continuousOn
  refine ⟨v₀.expect f, v₁.expect f, hlo hv₁, ?_⟩
  change (fun v : FinDist B ↦ v.expect f) '' K = _
  ext θ
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨hlo hv, hhi hv⟩
  · intro hθ
    by_cases he : v₀.expect f = v₁.expect f
    · refine ⟨v₀, hv₀, ?_⟩
      linarith [hθ.1, hθ.2]
    · have hd : 0 < v₁.expect f - v₀.expect f := sub_pos.mpr (lt_of_le_of_ne (hlo hv₁) he)
      let p : unitInterval := ⟨(v₁.expect f - θ) / (v₁.expect f - v₀.expect f),
        (div_nonneg (sub_nonneg.mpr hθ.2) hd.le),
        (div_le_one hd).mpr (by linarith [hθ.1])⟩
      refine ⟨FinDist.mixture p v₀ v₁, ?_, ?_⟩
      · intro j
        rw [FinDist.expect_mixture, hv₀ j, hv₁ j]
        simp only [smul_eq_mul]
        ring
      · change (FinDist.mixture p v₀ v₁).expect f = θ
        rw [FinDist.expect_mixture]
        simp only [smul_eq_mul, p]
        field_simp [ne_of_gt hd]
        ring

end MathEconLib.Examples.Econometrics.SyntheticDiD
