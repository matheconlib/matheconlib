/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Public climate adaptation signatures, timing decisions and forecast comparisons. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Welfare.ClimateAdaptation

universe u v

example : (S : Type u) → [Fintype S] → Type u := Outlook

noncomputable example : ∀ {S : Type u} [Fintype S], Outlook S → (S → ℝ) → ℕ → S → ℝ :=
  @value

noncomputable example : ∀ {S : Type u} [Fintype S],
    Outlook S → (S → ℝ) → ℕ → (List S → S → Bool) → S → ℝ :=
  @policyCost

noncomputable example : ∀ {S : Type u} [Fintype S],
    Outlook S → (S → ℝ) → ℕ → List S → S → Bool :=
  @optimalPolicy

noncomputable example : ∀ {S : Type u} [Fintype S], Outlook S → (S → ℝ) → ℕ → ℝ :=
  @response

noncomputable example : ∀ {S : Type u} [Fintype S],
    Outlook S → (S → ℝ) → (S → ℝ) → ℕ → ℝ → ℝ → Set ℝ :=
  @bills

example : ∀ {S : Type u} [Fintype S] (m : Outlook S) (price : S → ℝ) (n : ℕ)
    (π : List S → S → Bool) (s : S),
    value m price n s ≤ policyCost m price n π s :=
  @value_le_policyCost

example : ∀ {S : Type u} [Fintype S] (m : Outlook S) (price : S → ℝ) (n : ℕ) (s : S),
    policyCost m price n (optimalPolicy m price n) s = value m price n s :=
  @optimalPolicy_cost

example : ∀ {S : Type u} [Fintype S] (m : Outlook S) (r p : S → ℝ) (n : ℕ) (b f : ℝ),
    let R := response m r n
    let W := response m p n
    let C := bills m r p n b f
    (IsLeast C b ↔ b ≤ min (f + R) W) ∧
    (IsLeast C (f + R) ↔ f ≤ min b W - R) ∧
    (IsLeast C W ↔ W ≤ b ∧ W - R ≤ f) :=
  @initial_iff

example : ∀ {S : Type u} [Fintype S] (m : Outlook S) (r p : S → ℝ) (n : ℕ) {D : ℝ},
    0 ≤ D → (∀ s, r s ≤ p s ∧ p s ≤ D + r s) →
    response m p n - response m r n ∈ Set.Icc 0 D :=
  @premium_bound

example : ∀ {S : Type u} [Fintype S] {Ω : Type v} [Fintype Ω] (d : FinDist S)
    (q : S → FinDist Ω) (L : Ω → ℝ) (a : ℝ),
    d.expect (fun s => min a ((q s).expect L)) ≤ min a ((d.finMixture q).expect L) :=
  @warning_le

example : ∀ {S : Type u} [Fintype S] {Ω : Type v} [Fintype Ω] (d : FinDist S)
    (q : S → FinDist Ω) (L : Ω → ℝ) (a : ℝ),
    d.expect (fun s => min a ((q s).expect L)) < min a ((d.finMixture q).expect L) ↔
      (∃ s, 0 < d.pmf s ∧ (q s).expect L < a) ∧
      (∃ t, 0 < d.pmf t ∧ a < (q t).expect L) :=
  @warning_lt_iff

namespace ClimateAdaptationTest

private noncomputable def outlook : Outlook Bool where
  first := .pure true
  next := fun _ => .pure false
  delay := fun _ => 1
  loss := fun _ => 12

private noncomputable def reserved (s : Bool) : ℝ := if s then 8 else 2

private noncomputable def spot (s : Bool) : ℝ := if s then 10 else 6

/-! Waiting through one update costs one unit of damage. The gross premium is
four, but construction at five caps the acceptable fee at two. -/

private theorem costs : response outlook reserved 1 = 3 ∧ response outlook spot 1 = 7 := by
  norm_num [response, outlook, value, FinDist.expect_pure, reserved, spot]

example (f : ℝ) :
    IsLeast (bills outlook reserved spot 1 5 f) (f + 3) ↔ f ≤ 2 := by
  have h := (initial_iff outlook reserved spot 1 5 f).2.1
  norm_num [costs.1, costs.2] at h
  exact h

example : IsLeast (bills outlook reserved spot 1 5 2) 5 := by
  apply (initial_iff outlook reserved spot 1 5 2).1.mpr
  norm_num [costs.1, costs.2]

example : IsLeast (bills outlook reserved spot 1 8 5) 7 := by
  have h := (initial_iff outlook reserved spot 1 8 5).2.2
  norm_num [costs.1, costs.2] at h
  exact h

/-! A perfect final warning can raise or lower the gross reserve premium.
Both experiments reveal which of two equally likely losses occurred. -/

private noncomputable def coarse (L : Bool → ℝ) (a : ℝ) : ℝ :=
  min a (FinDist.uniform.expect L)

private noncomputable def fine (L : Bool → ℝ) (a : ℝ) : ℝ :=
  FinDist.uniform.expect (fun s => min a (L s))

example :
    let L : Bool → ℝ := fun s => if s then 4 else 0
    coarse L 6 - coarse L 2 = 0 ∧ fine L 6 - fine L 2 = 1 := by
  norm_num [coarse, fine, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool,
    smul_eq_mul]

example :
    let L : Bool → ℝ := fun s => if s then 8 else 4
    coarse L 6 - coarse L 2 = 4 ∧ fine L 6 - fine L 2 = 3 := by
  norm_num [coarse, fine, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool,
    smul_eq_mul]

end ClimateAdaptationTest
