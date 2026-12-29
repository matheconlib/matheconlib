/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.SharedOutage
import Mathlib.Tactic.Linarith

/-!
# Learning about shared outages before committing capital

A study reveals a report, leaving uncertainty about operating states. For each
report the conditional reduction in joint failures determines a break-even
construction premium. The government can retain the original design or switch.
The study is most valuable at the capital price where the blind decision ties.

The report law and conditional state laws specify the prior by mixing. The study
changes information only. See MathEconLib #1668 and #1653.
-/

@[expose] public noncomputable section

namespace MathEconLib.Optimization.OutageStudy

open Probability SharedOutage

variable {T : Type*} [Fintype T] (π : FinDist T) (g : T → ℝ) (c : ℝ)

/-- Maximum fee when report `t` justifies a premium of `g t` and the actual
incremental construction cost is `c`. -/
def fee : ℝ :=
  π.expect (fun t ↦ max (g t - c) 0) - max (π.expect g - c) 0

/-- Conditioning has nonnegative value even if some reports have zero mass. -/
theorem fee_nonneg : 0 ≤ fee π g c := by
  refine sub_nonneg.mpr (max_le ?_ (π.expect_nonneg _ fun _ ↦ le_max_right _ _))
  have h := π.expect_mono (fun t ↦ g t - c) (fun t ↦ max (g t - c) 0)
    (fun _ ↦ le_max_left _ _)
  rwa [FinDist.expect_sub, FinDist.expect_const] at h

/-- At the blind break-even price the fee weakly dominates every other fee. -/
theorem fee_le_at_mean : fee π g c ≤ fee π g (π.expect g) := by
  unfold fee
  rw [sub_self, max_self, sub_zero]
  have h := π.expect_mono (fun t ↦ max (g t - c) 0 - max (π.expect g - c) 0)
    (fun t ↦ max (g t - π.expect g) 0) (by
      intro t
      simp only [max_def]
      split_ifs <;> linarith)
  rwa [FinDist.expect_sub, FinDist.expect_const] at h

/-- The sharp peak is half the mean absolute deviation of the report thresholds. -/
theorem fee_at_mean :
    fee π g (π.expect g) = π.expect (fun t ↦ |g t - π.expect g|) / 2 := by
  let u := fun t ↦ max (g t - π.expect g) 0
  have h (t : T) : |g t - π.expect g| = (u t + u t) - (g t - π.expect g) := by
    dsimp [u]
    rw [abs_eq_max_neg]
    simp only [max_def]
    split_ifs <;> linarith
  have ha : π.expect (fun t ↦ u t + u t) = π.expect u + π.expect u := π.expect_add u u
  simp_rw [h]
  rw [FinDist.expect_sub, ha, FinDist.expect_sub, FinDist.expect_const]
  unfold fee
  rw [sub_self, max_self, sub_zero]
  dsimp [u]
  linarith

/-- Switch on a favorable report, including ties. This rule attains the
best feasible expected payoff before the fee. -/
theorem optimal_rule (u v : T → ℝ) (h : ∀ t, v t - u t = g t - c) :
    IsGreatest {r | ∃ b : T → Bool, π.expect (fun t ↦ if b t then v t else u t) = r}
      (π.expect fun t ↦ max (v t) (u t)) := by
  constructor
  · refine ⟨fun t ↦ decide (c ≤ g t), ?_⟩
    apply congrArg π.expect
    funext t
    simp only [decide_eq_true_eq]
    split
    · exact (max_eq_left (by linarith [h t])).symm
    · exact (max_eq_right (by linarith [h t])).symm
  · rintro _ ⟨b, rfl⟩
    apply π.expect_mono
    intro t
    split
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- The fee is the gain over the better fixed action. -/
theorem fee_eq_gain (u v : T → ℝ) (h : ∀ t, v t - u t = g t - c) :
    fee π g c = π.expect (fun t ↦ max (v t) (u t)) - max (π.expect v) (π.expect u) := by
  have hv : π.expect v - π.expect u = π.expect g - c := by
    rw [← FinDist.expect_sub]
    simp_rw [h]
    rw [FinDist.expect_sub, FinDist.expect_const]
  have hm (t : T) : max (g t - c) 0 = max (v t) (u t) - u t := by
    rw [← max_sub_sub_right, sub_self, h]
  unfold fee
  simp_rw [hm]
  rw [FinDist.expect_sub, ← hv, ← sub_self (π.expect u), max_sub_sub_right]
  linarith

variable {S : Type*} [Fintype S] (post : T → FinDist S)

/-- Reports cannot be worth more than resolving all uncertainty about
the project premium. Apply again to compare a pooled study with its refinement. -/
theorem fee_le_full (z : S → ℝ) :
    fee π (fun t ↦ (post t).expect z) c ≤ fee (FinDist.finMixture π post) z c := by
  unfold fee
  rw [FinDist.expect_finMixture, FinDist.expect_finMixture]
  apply sub_le_sub _ le_rfl
  exact π.expect_mono _ _ fun t ↦ sub_nonneg.mp (fee_nonneg (post t) z c)

variable (old new : S → FinDist (Bool × Bool)) (d : S → ℝ)
  (x y price periods op₀ op₁ : ℝ)

/-- Justifiable extra construction cost in an operating state. -/
def threshold (s : S) : ℝ :=
  periods * (price * ((joint (old s) - joint (new s)) * overlap (d s) x y) - (op₁ - op₀))

omit [Fintype T] in
/-- At fixed conditional failure rates, the posterior expected threshold
is the capital premium that makes the government indifferent after a report. -/
theorem report_gap (h₁ : ∀ s, firstRate (old s) = firstRate (new s))
    (h₂ : ∀ s, secondRate (old s) = secondRate (new s)) (hd : ∀ s, 0 ≤ d s)
    (build₀ build₁ : ℝ) (t : T) :
    portfolio (post t) d x y price periods new op₁ build₁ -
      portfolio (post t) d x y price periods old op₀ build₀ =
    (post t).expect (threshold old new d x y price periods op₀ op₁) - (build₁ - build₀) := by
  have scale (a : ℝ) (f : S → ℝ) : (post t).expect (fun s ↦ a * f s) = a * (post t).expect f :=
    (post t).expect_smul a f
  rw [portfolio_change _ _ _ _ _ _ _ _ h₁ h₂ hd]
  unfold threshold serviceGain
  rw [scale, FinDist.expect_sub, scale, FinDist.expect_const]

/-- A government can cover the study fee and match its best uninformed design
exactly up to the information value of the conditional capital thresholds.
The same prior prices both fixed designs. The study only reveals the report. -/
theorem study_pays_iff (h₁ : ∀ s, firstRate (old s) = firstRate (new s))
    (h₂ : ∀ s, secondRate (old s) = secondRate (new s)) (hd : ∀ s, 0 ≤ d s)
    (build₀ build₁ cost : ℝ) :
    (∃ b : T → Bool,
      max (portfolio (FinDist.finMixture π post) d x y price periods new op₁ build₁)
        (portfolio (FinDist.finMixture π post) d x y price periods old op₀ build₀) ≤
      π.expect (fun t ↦ if b t then portfolio (post t) d x y price periods new op₁ build₁
        else portfolio (post t) d x y price periods old op₀ build₀) - cost) ↔
    cost ≤ fee π (fun t ↦ (post t).expect (threshold old new d x y price periods op₀ op₁))
      (build₁ - build₀) := by
  let u := fun t ↦ portfolio (post t) d x y price periods old op₀ build₀
  let v := fun t ↦ portfolio (post t) d x y price periods new op₁ build₁
  have h := report_gap post old new d x y price periods op₀ op₁ h₁ h₂ hd build₀ build₁
  have opt := optimal_rule π _ _ u v h
  rw [fee_eq_gain π _ _ u v h]
  have hu : portfolio (FinDist.finMixture π post) d x y price periods old op₀ build₀ =
      π.expect u := FinDist.expect_finMixture π post _
  have hv : portfolio (FinDist.finMixture π post) d x y price periods new op₁ build₁ =
      π.expect v := FinDist.expect_finMixture π post _
  rw [hu, hv]
  constructor
  · rintro ⟨b, hb⟩
    have hm : π.expect (fun t ↦ if b t then v t else u t) ≤
        π.expect (fun t ↦ max (v t) (u t)) := opt.2 ⟨b, rfl⟩
    change max (π.expect v) (π.expect u) ≤
      π.expect (fun t ↦ if b t then v t else u t) - cost at hb
    linarith
  · intro hc
    obtain ⟨b, hb⟩ := opt.1
    refine ⟨b, ?_⟩
    change max (π.expect v) (π.expect u) ≤
      π.expect (fun t ↦ if b t then v t else u t) - cost
    rw [hb]
    linarith

end MathEconLib.Optimization.OutageStudy
