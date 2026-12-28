/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bilateral bargaining with lossy transfers

Two parties have gross quasilinear gains relative to a disagreement outcome. A
transfer in either direction costs its payer the full amount and delivers a fraction
to the recipient. We characterize the individually rational transfer interval,
the least loss from transfer, and the frictionless rights-neutrality of physical
surplus maximizers. The physical choice is separate from the transfer.

This is a finite, complete-information accounting model, not a bargaining
protocol, equilibrium-selection theorem, or assertion of distributional neutrality.

## Reference

Ronald H. Coase (1960), *The Problem of Social Cost*, Journal of Law and
Economics 3, 1–44, <https://doi.org/10.1086/466560>.
-/

@[expose] public section

namespace MathEconLib.Competition.BilateralBargaining

/-- A nonnegative transfer t costs the first party t and delivers ηt to the second.
x and y are their gross gains relative to disagreement. -/
def LeftIR (η x y t : ℝ) : Prop :=
  0 ≤ t ∧ 0 ≤ x - t ∧ 0 ≤ y + η * t

/-- Strictly beneficial to both parties, in the same transfer direction. -/
def LeftStrict (η x y t : ℝ) : Prop :=
  0 ≤ t ∧ 0 < x - t ∧ 0 < y + η * t

/-- Either transfer direction is available, with its own delivery fraction. -/
def Implementable (ηL ηR x y : ℝ) : Prop :=
  (∃ t, LeftIR ηL x y t) ∨ (∃ t, LeftIR ηR y x t)

/-- Either transfer direction makes both parties strictly better off. -/
def StrictlyImplementable (ηL ηR x y : ℝ) : Prop :=
  (∃ t, LeftStrict ηL x y t) ∨ (∃ t, LeftStrict ηR y x t)

/-- Exact individual-rationality feasibility: the payer can cover the recipient's deficit. -/
theorem left_exists_iff {η x y : ℝ} (hη : 0 ≤ η) :
    (∃ t, LeftIR η x y t) ↔ 0 ≤ x ∧ 0 ≤ y + η * x := by
  constructor
  · rintro ⟨t, ht, hx, hy⟩
    have htx : t ≤ x := sub_nonneg.mp hx
    exact ⟨ht.trans htx, hy.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left htx hη) y)⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, hx, by simp, hy⟩

/-- When delivery is positive, the entire feasible transfer interval is explicit. -/
theorem left_interval_iff {η x y t : ℝ} (hη : 0 < η) :
    LeftIR η x y t ↔ max 0 (-y / η) ≤ t ∧ t ≤ x := by
  unfold LeftIR
  rw [max_le_iff]
  constructor
  · rintro ⟨ht, hx, hy⟩
    refine ⟨⟨ht, (div_le_iff₀ hη).2 ?_⟩, sub_nonneg.mp hx⟩
    linarith only [hy]
  · rintro ⟨⟨ht, hty⟩, hx⟩
    exact ⟨ht, sub_nonneg.mpr hx, by linarith only [(div_le_iff₀ hη).mp hty]⟩

/-- Zero delivery cannot compensate any strictly negative gross gain. -/
theorem left_zero_iff (x y : ℝ) :
    (∃ t, LeftIR 0 x y t) ↔ 0 ≤ x ∧ 0 ≤ y := by
  simpa using (left_exists_iff (x := x) (y := y) (η := 0) le_rfl)

/-- The minimum transfer is attained and maximizes net joint gain in this direction.
The lost fraction is counted as a real resource cost. -/
theorem left_minimum_loss {η x y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (h : ∃ t, LeftIR η x y t) :
    LeftIR η x y (max 0 (-y / η)) ∧
      ∀ t, LeftIR η x y t →
        x + y - (1 - η) * t ≤ x + y - (1 - η) * max 0 (-y / η) := by
  obtain ⟨t, ht⟩ := h
  have hm := (left_interval_iff hη).mp ht
  refine ⟨(left_interval_iff hη).mpr ⟨le_rfl, hm.1.trans hm.2⟩, ?_⟩
  intro u hu
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    ((left_interval_iff hη).mp hu).1 (sub_nonneg.mpr hη1)) _

/-- Gross gain covers all compensation strictly exactly when both can gain strictly. -/
theorem left_strict_iff {η x y : ℝ} (hη : 0 ≤ η) :
    (∃ t, LeftStrict η x y t) ↔ 0 < x ∧ 0 < y + η * x := by
  constructor
  · rintro ⟨t, ht, hx, hy⟩
    have htx : t < x := sub_pos.mp hx
    exact ⟨ht.trans_lt htx, hy.trans_le (add_le_add_left
      (mul_le_mul_of_nonneg_left htx.le hη) y)⟩
  · rintro ⟨hx, hy⟩
    rcases hη.eq_or_lt with hz | hp
    · refine ⟨0, le_rfl, by simpa using hx, ?_⟩
      simp only [← hz, zero_mul, add_zero] at hy ⊢
      exact hy
    · have hz : -y / η < x := (div_lt_iff₀ hp).2 (by linarith only [hy])
      have hm : max 0 (-y / η) < x := max_lt_iff.mpr ⟨hx, hz⟩
      let t := (max 0 (-y / η) + x) / 2
      have ht₀ : 0 ≤ t := by
        dsimp [t]
        linarith only [le_max_left 0 (-y / η), hx]
      have ht₁ : t < x := by
        dsimp [t]
        linarith only [hm]
      have ht₂ : -y / η < t := by
        dsimp [t]
        linarith only [hm, le_max_right 0 (-y / η)]
      exact ⟨t, ht₀, sub_pos.mpr ht₁, by linarith only [(div_lt_iff₀ hp).mp ht₂]⟩

/-- Direction-specific delivery rates give an exact bilateral feasibility test. -/
theorem implementable_iff {ηL ηR x y : ℝ} (hL : 0 ≤ ηL) (hR : 0 ≤ ηR) :
    Implementable ηL ηR x y ↔
      (0 ≤ x ∧ 0 ≤ y + ηL * x) ∨ (0 ≤ y ∧ 0 ≤ x + ηR * y) := by
  unfold Implementable
  rw [left_exists_iff hL, left_exists_iff hR]

/-- Positive gross social loss cannot be repaired by a lossy private transfer. -/
theorem gross_gain_nonneg {ηL ηR x y : ℝ} (hL : ηL ≤ 1) (hR : ηR ≤ 1)
    (h : Implementable ηL ηR x y) : 0 ≤ x + y := by
  rcases h with ⟨t, ht, hx, hy⟩ | ⟨t, ht, hy, hx⟩
  · linarith only [hx, hy, mul_le_of_le_one_left ht hL]
  · linarith only [hx, hy, mul_le_of_le_one_left ht hR]

/-- Frictionless bilateral transfers implement exactly the nonnegative total-gain choices. -/
theorem frictionless_iff (x y : ℝ) : Implementable 1 1 x y ↔ 0 ≤ x + y := by
  rw [implementable_iff (by norm_num) (by norm_num)]
  simp only [one_mul]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    all_goals linarith only [h]
  · intro h
    by_cases hx : 0 ≤ x
    · exact Or.inl ⟨hx, by linarith only [h]⟩
    · exact Or.inr ⟨by linarith only [h, lt_of_not_ge hx], h⟩

/-- With frictionless money, strictly positive total gain is necessary and sufficient
to make both parties strictly better off. -/
theorem frictionless_strict_iff (x y : ℝ) :
    StrictlyImplementable 1 1 x y ↔ 0 < x + y := by
  unfold StrictlyImplementable
  rw [left_strict_iff (by norm_num), left_strict_iff (by norm_num)]
  simp only [one_mul]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    all_goals linarith only [h]
  · intro h
    by_cases hx : 0 < x
    · exact Or.inl ⟨hx, by linarith only [h]⟩
    · exact Or.inr ⟨by linarith only [h, le_of_not_gt hx], h⟩

variable {X : Type*}

/-- The physical choice x against disagreement choice d, using the same gross payoff functions. -/
def ImplementableAt (ηL ηR : ℝ) (u v : X → ℝ) (d x : X) : Prop :=
  Implementable ηL ηR (u x - u d) (v x - v d)

/-- The default choice itself is always individually rational at zero transfer. -/
theorem default_implementable (ηL ηR : ℝ) (u v : X → ℝ) (d : X) :
    ImplementableAt ηL ηR u v d d := by
  unfold ImplementableAt Implementable
  left
  exact ⟨0, by simp [LeftIR]⟩

/-- Frictionless physical feasibility is comparison against the default's aggregate surplus. -/
theorem frictionless_at_iff (u v : X → ℝ) (d x : X) :
    ImplementableAt 1 1 u v d x ↔ u d + v d ≤ u x + v x := by
  unfold ImplementableAt
  rw [frictionless_iff]
  constructor <;> intro h <;> linarith only [h]

/-- Among feasible physical choices, frictionless implementable surplus maximizers are
exactly global surplus maximizers. Thus their set is independent of the feasible default.
This does not assert the same transfer or same individual payoff under different defaults. -/
theorem rights_neutral_maximizers (F : Finset X) (u v : X → ℝ) {d x : X} (hd : d ∈ F) :
    (x ∈ F ∧ ImplementableAt 1 1 u v d x ∧
      ∀ y ∈ F, ImplementableAt 1 1 u v d y → u y + v y ≤ u x + v x) ↔
    (x ∈ F ∧ ∀ y ∈ F, u y + v y ≤ u x + v x) := by
  constructor
  · rintro ⟨hmem, hx, hm⟩
    refine ⟨hmem, fun y hy ↦ ?_⟩
    by_cases h : ImplementableAt 1 1 u v d y
    · exact hm y hy h
    · have h' := (not_congr (frictionless_at_iff u v d y)).mp h
      exact (le_of_lt (lt_of_not_ge h')).trans ((frictionless_at_iff u v d x).mp hx)
  · rintro ⟨hmem, h⟩
    exact ⟨hmem, (frictionless_at_iff u v d x).mpr (h d hd), fun y hy _ ↦ h y hy⟩

/-- A finite nonempty feasible menu has an attaining frictionless implementable optimum. -/
theorem exists_rights_neutral_optimum (F : Finset X) (u v : X → ℝ) {d : X} (hd : d ∈ F) :
    ∃ x ∈ F, ImplementableAt 1 1 u v d x ∧ ∀ y ∈ F, u y + v y ≤ u x + v x := by
  classical
  obtain ⟨x, hx, hm⟩ := F.exists_max_image (fun z ↦ u z + v z) ⟨d, hd⟩
  exact ⟨x, hx, (frictionless_at_iff u v d x).mpr (hm d hd), hm⟩

end MathEconLib.Competition.BilateralBargaining
