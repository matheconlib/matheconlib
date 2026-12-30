/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Public climate capital signatures and repeated-disaster regressions. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Welfare.ClimateCapital

universe u

example : (S : Type u) → [Fintype S] → Type u := Environment

example : ℝ → ℝ → Action → Prop := Feasible

noncomputable example : Prices → ℝ → ℝ → ℝ := worth

noncomputable example : ℝ → ℝ → ℝ := rent

noncomputable example : ∀ {S : Type u} [Fintype S],
    Environment S → S → (S → Prices) → (Prices → ℝ) → ℝ :=
  @future

noncomputable example : ∀ {S : Type u} [Fintype S], Environment S → ℕ → S → Prices :=
  @prices

noncomputable example : ∀ {S : Type u} [Fintype S],
    Environment S → S → ℝ → Action → (S → ℝ) → ℝ :=
  @payoff

example : ∀ {S : Type u} [Fintype S], Environment S → ℕ → S → ℝ → ℝ → Set ℝ :=
  @returns

noncomputable example : ∀ {S : Type u} [Fintype S],
    Environment S → S → ℝ → ℝ → ℕ → Action → ℝ :=
  @score

example : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Action → Prop := MeetsPrices

example : ∀ {S : Type u} [Fintype S] (m : Environment S) (s : S) (K R : ℝ) (n : ℕ)
    (a : Action),
    let p := future m s (prices m n) Prices.capital
    let q := future m s (prices m n) Prices.reserve
    let h := max (m.relief s) (m.retention s * q)
    let l := rent p q
    worth (prices m (n + 1) s) K R - score m s K R n a =
      (h - m.relief s) * a.release + (h - m.retention s * q) * (R - a.release) +
      l * (m.budget s - (a.build + a.refill)) +
      (l - (p - 1)) * a.build + (l - (q - 1)) * a.refill :=
  @score_gap

example : ∀ {S : Type u} [Fintype S] (m : Environment S) (s : S) (K R : ℝ) (n : ℕ)
    {a : Action}, Feasible R (m.budget s) a →
    let p := future m s (prices m n) Prices.capital
    let q := future m s (prices m n) Prices.reserve
    score m s K R n a = worth (prices m (n + 1) s) K R ↔
      MeetsPrices R (m.budget s) (m.relief s) (m.retention s * q) p q a :=
  @score_eq_iff

example : ∀ {S : Type u} [Fintype S] (m : Environment S) (s : S) (K R : ℝ) (n : ℕ),
    0 ≤ K → 0 ≤ R → IsGreatest (returns m n s K R) (worth (prices m n s) K R) :=
  @isGreatest_returns

namespace ClimateCapitalTest

/-! The first report is mild. The next hazard is equally likely to be mild
or severe. With one period to go, the expected reserve value is four and
durable value is three. The next budget dollar therefore buys inventory. -/

private noncomputable def storms (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : Environment Bool where
  next := fun _ => FinDist.uniform
  discount := 1
  discount_nonneg := zero_le_one
  protection := fun _ => 3
  relief := fun severe => if severe then 6 else 2
  durable := fun _ => 1/2
  durable_mem := by intro; constructor <;> norm_num
  retention := fun _ => r
  retention_mem := fun _ => hr
  budget := fun _ => 1
  budget_nonneg := fun _ => zero_le_one

private noncomputable def full := storms 1 ⟨zero_le_one, le_rfl⟩

private noncomputable def low := storms (1/4) (by constructor <;> norm_num)

example : IsGreatest (returns full 2 false 2 1) 16 := by
  have h := isGreatest_returns full false 2 1 2 (by norm_num) zero_le_one
  norm_num [worth, prices, future, rent, full, storms, FinDist.expect_eq_sum,
    FinDist.uniform_pmf, Fintype.sum_bool, smul_eq_mul] at h
  exact h

example : score full false 2 1 1 ⟨0, 0, 1⟩ = worth (prices full 2 false) 2 1 := by
  apply (score_eq_iff full false 2 1 1 (a := ⟨0, 0, 1⟩)
    (by norm_num [Feasible, full, storms])).mpr
  norm_num [MeetsPrices, future, prices, rent, full, storms, FinDist.expect_eq_sum,
    FinDist.uniform_pmf, Fintype.sum_bool, smul_eq_mul]

example : score low false 2 1 1 ⟨1, 0, 1⟩ = worth (prices low 2 false) 2 1 := by
  apply (score_eq_iff low false 2 1 1 (a := ⟨1, 0, 1⟩)
    (by norm_num [Feasible, low, storms])).mpr
  norm_num [MeetsPrices, future, prices, rent, low, storms, FinDist.expect_eq_sum,
    FinDist.uniform_pmf, Fintype.sum_bool, smul_eq_mul]

example : worth (prices full 2 false) 2 1 - score full false 2 1 1 ⟨1, 1, 0⟩ = 3 := by
  rw [score_gap]
  norm_num [future, prices, rent, full, storms, FinDist.expect_eq_sum,
    FinDist.uniform_pmf, Fintype.sum_bool, smul_eq_mul]

example : Feasible 1 1 ⟨1/2, 1/2, 1/2⟩ ∧ MeetsPrices 1 1 2 2 3 3 ⟨1/2, 1/2, 1/2⟩ := by
  norm_num [Feasible, MeetsPrices, rent]

example : Feasible 0 0 ⟨0, 0, 0⟩ ∧ MeetsPrices 0 0 1 2 4 3 ⟨0, 0, 0⟩ := by
  norm_num [Feasible, MeetsPrices, rent]

example : ∀ {S : Type u} [Fintype S], Environment S → (b : S → ℝ) →
    (∀ t, 0 ≤ b t) → Environment S :=
  @withBudget

noncomputable example : ∀ {S : Type u} [Fintype S],
    Environment S → (S → ℝ) → ℕ → S → ℝ :=
  @fundingGain

example : ∀ {S : Type u} [Fintype S] (m : Environment S) (s : S) (K R : ℝ)
    (b : S → ℝ) (hb : ∀ t, 0 ≤ b t) (n : ℕ),
    worth (prices (withBudget m b hb) n s) K R - worth (prices m n s) K R =
      fundingGain m b n s :=
  @worth_sub_eq_fundingGain

/-! Increasing the budget from one to three buys two more units of reserve
with a net return of three each. Last-period spending has zero value. -/
example : worth (prices (withBudget full (fun _ => 3) (by intro; norm_num)) 2 false) 2 1 -
    worth (prices full 2 false) 2 1 = 6 := by
  rw [worth_sub_eq_fundingGain]
  norm_num [fundingGain, future, prices, rent, full, storms, FinDist.expect_eq_sum,
    FinDist.uniform_pmf, Fintype.sum_bool, smul_eq_mul]

end ClimateCapitalTest
