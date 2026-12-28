/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Climate capacity signatures and a binding storage example with two budgets. -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Welfare.ClimateCapacity

universe u

noncomputable example : Site → ℝ → Move → ℝ := installed
noncomputable example : Site → ℝ → Move → ℝ := stored
noncomputable example : Site → ℝ → Move → ℝ := flow
noncomputable example : Plane → ℝ → ℝ → ℝ := eval
example : Site → ℝ → ℝ → ℝ → Move → Prop := Feasible
example : Site → ℝ → ℝ → ℝ → Move → Plane → Rents → Prop := Priced
noncomputable example : Site → ℝ → ℝ → Move → Plane → Rents → Plane := tangent

noncomputable example : ∀ {S : Type u} [Fintype S], Process S → S → (S → Plane) → Plane :=
  @average
example : ∀ {S : Type u} [Fintype S], Process S → ℕ → S → ℝ → ℝ → ℝ → Set ℝ := @returns
example : ∀ {S : Type u} [Fintype S],
    Process S → ℕ → S → ℝ → ℝ → ℝ → Plane → ℝ → Prop := @Verified

example : ∀ {S : Type u} [Fintype S] {m : Process S} {s : S} {n : ℕ}
    {K R B : ℝ} {v : Plane} {l : ℝ}, Verified m n s K R B v l →
    IsGreatest (returns m n s K R B) (eval v K R) ∧
      ∀ k r b z, z ∈ returns m n s k r b → z ≤ eval v k r + l * (b - B) := by
  intros
  apply verified_optimum
  assumption

example {t : Site} {K R B : ℝ} {x : Move} {v : Plane} {d : Rents}
    (hx : Feasible t K R B x) (h : Priced t K R B x v d) (hj : 0 < t.j) :
    x.release = min R (max 0 ((t.e - t.retention * (v.reserve - d.storage)) / (2 * t.j))) :=
  release_eq hx h hj

example {t : Site} {K R B : ℝ} {x : Move} {v : Plane} {d : Rents}
    (h : Priced t K R B x v d) (room : stored t R x < t.reserveCap)
    (hq : 1 < v.reserve) (hp : v.capital < v.reserve) : x.build = 0 ∧ x.refill = B :=
  redirect_to_reserve h room hq hp

namespace ClimateCapacityTest

/-! A mild report precedes a severe flood. Refill competes with construction.
Both plans fill the store even though neither exhausts construction capacity. -/

private noncomputable def site (severe : Bool) : Site where
  b := 6
  a := 1
  e := if severe then 10 else 6
  j := 1
  durable := 1/2
  retention := 1
  capitalCap := 2
  reserveCap := 2
  capitalConcave := zero_le_one
  reliefConcave := zero_le_one
  durable_mem := by constructor <;> norm_num
  retention_mem := ⟨zero_le_one, le_rfl⟩

private noncomputable def storms : Process Bool where
  site := site
  next := fun _ => FinDist.pure true
  budget := fun _ => 0
  discount := 1
  nonneg := zero_le_one

private theorem last (k : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 2) (s : Bool) :
    Verified storms 1 s k 2 0 ⟨k^2 + 4, 6 - 2*k, (site s).e - 4⟩ 0 := by
  rw [Verified]
  refine ⟨⟨2, 0, 0⟩, ⟨0, 0, 0, (site s).e - 4⟩, fun _ => ⟨0, 0, 0⟩, ?_, ?_, ?_, ?_, rfl⟩
  · have hl := hk.1
    have hu := hk.2
    norm_num [Feasible, installed, stored, storms, site, hl]
    linarith
  · exact fun _ => ⟨0, by rw [Verified]; exact ⟨rfl, rfl⟩⟩
  · cases s <;> constructor <;>
      norm_num [average, storms, site, FinDist.expect_pure, installed, stored]
  · cases s <;> norm_num [average, storms, site, FinDist.expect_pure, tangent]

private theorem small : Verified storms 2 false 0 2 2 ⟨16, 8, 4⟩ 3 := by
  rw [Verified]
  refine ⟨⟨1, 1, 1⟩, ⟨3, 0, 2, 0⟩, fun s => ⟨1^2 + 4, 6 - 2*1, (site s).e - 4⟩,
    ?_, ?_, ?_, ?_, rfl⟩
  · norm_num [Feasible, installed, stored, storms, site]
  · intro s
    refine ⟨0, ?_⟩
    simpa [installed, stored, storms, site] using last 1 (by constructor <;> norm_num) s
  · constructor <;> norm_num [average, storms, site, FinDist.expect_pure, installed, stored]
  · norm_num [average, storms, site, FinDist.expect_pure, tangent]

private theorem large : Verified storms 2 false 0 2 3 ⟨41/2, 15/2, 3⟩ 2 := by
  rw [Verified]
  refine ⟨⟨3/2, 3/2, 3/2⟩, ⟨2, 0, 3, 0⟩,
    fun s => ⟨(3/2)^2 + 4, 6 - 2*(3/2), (site s).e - 4⟩, ?_, ?_, ?_, ?_, rfl⟩
  · norm_num [Feasible, installed, stored, storms, site]
  · intro s
    refine ⟨0, ?_⟩
    have h := last (3/2) (by constructor <;> norm_num) s
    norm_num [installed, stored, storms, site] at h ⊢
    exact h
  · constructor <;> norm_num [average, storms, site, FinDist.expect_pure, installed, stored]
  · norm_num [average, storms, site, FinDist.expect_pure, tangent]

example : IsGreatest (returns storms 2 false 0 2 2) 24 := by
  convert (verified_optimum small).1 using 1
  norm_num [eval]

example : IsGreatest (returns storms 2 false 0 2 3) (53/2) := by
  convert (verified_optimum large).1 using 1
  norm_num [eval]

example : (2 : ℝ) * (3 - 2) < 53/2 - 24 ∧ (53 : ℝ)/2 - 24 < 3 * (3 - 2) := by
  norm_num

example : (2 : ℝ) * (3 - 2) ≤ eval ⟨41/2, 15/2, 3⟩ 0 2 - eval ⟨16, 8, 4⟩ 0 2 ∧
    eval ⟨41/2, 15/2, 3⟩ 0 2 - eval ⟨16, 8, 4⟩ 0 2 ≤ 3 * (3 - 2) :=
  funding_bounds small large

example : (2 : ℝ) ≤ 3 := rent_antitone small large (by norm_num)

end ClimateCapacityTest
