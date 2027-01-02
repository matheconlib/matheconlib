/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.ActionLoss
public import MathEconLib.Identification.Linear
public import MathEconLibExamples.DynamicProgramming.Harvest
public import Mathlib.LinearAlgebra.Prod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Identifying the value of stored water and the electricity price

A full well holds one unit. Waiting when full preserves it and yields a flow
service worth `w`. Pumping earns 8 before buying `k` units of electricity at
price `e`. An empty well cannot pump. It refills with probability 1/3 after
waiting empty or pumping. The discount factor is 3/4.

The observed losses `(x,y)` compare waiting and pumping once at a full well to
the optimal continuation. A choice alone reveals only a zero loss for that action.
The measurements are in payoff units. This is a synthetic identification exercise
with known technology and an unchanged price pair across pumps, without sampling
error. Quantities and prices are economically nonnegative. The linear identification
results allow unrestricted coefficients and the ambiguity example uses positive ones.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman
open MathEconLib.Identification NNReal

namespace MathEconLib.Examples.DynamicProgramming.ActionLoss

/-- State true means full. Action true means pump. Prices are (storage service, power). -/
def well (k : ℝ) (p : ℝ × ℝ) : Model Bool Bool where
  menu s := if s then Finset.univ else {false}
  available s := ⟨false, by cases s <;> simp⟩
  reward s a := if s then (if a then 8 - k * p.2 else p.1) else 0
  row s a := if s && !a then FinDist.pure true
    else Harvest.coin ⟨1/3, by norm_num, by norm_num⟩

/-- Per-period discount. -/
def discount : ℝ≥0 := ⟨3/4, by norm_num⟩

theorem discount_lt : discount < 1 := by
  change (3/4 : ℝ) < 1
  norm_num

/-- Loss from waiting and loss from pumping, each followed by optimal behavior. -/
def data (k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let M := well k p
  let v := valueFunction M discount discount_lt
  (v true - score M discount v true false, v true - score M discount v true true)

/-- The empty well is worth half as much as the full well. Eliminating both
continuation values leaves one equation and the normalization of observed losses. -/
theorem data_iff (k : ℝ) (p : ℝ × ℝ) (x y : ℝ) :
    data k p = (x, y) ↔
      0 ≤ x ∧ 0 ≤ y ∧ (x = 0 ∨ y = 0) ∧ 2 * p.1 + k * p.2 = 8 + y - 2 * x := by
  let M := well k p
  let v := valueFunction M discount discount_lt
  let d := fun s a : Bool ↦ if s then (if a then y else x) else 0
  have dry : v false - score M discount v false false = 0 := by
    obtain ⟨a, ha, he⟩ := attained M discount v false
    have : a = false := by simpa [M, well] using ha
    subst a
    exact sub_eq_zero.mpr ((congrFun (fixed M discount discount_lt) false).symm.trans he)
  have hm : data k p = (x, y) ↔ ∀ s, ∀ a ∈ M.menu s,
      v s - score M discount v s a = d s a := by
    constructor
    · intro h s a _
      have hx : v true - score M discount v true false = x := congrArg Prod.fst h
      have hy : v true - score M discount v true true = y := congrArg Prod.snd h
      cases s <;> cases a <;> first | exact dry | exact hx | exact hy
    · intro h
      exact Prod.ext (h true false (Finset.mem_univ _)) (h true true (Finset.mem_univ _))
  rw [hm, action_loss_eq_iff]
  have hb : (discount : ℝ) = 3/4 := rfl
  constructor
  · rintro ⟨hn, hz, u, hu⟩
    have ht := hu false false (by simp [M, well])
    have hx := hu true false (Finset.mem_univ _)
    have hy := hu true true (Finset.mem_univ _)
    refine ⟨hn true false (Finset.mem_univ _), hn true true (Finset.mem_univ _), ?_, ?_⟩
    · obtain ⟨a, _, ha⟩ := hz true
      cases a
      · exact Or.inl ha
      · exact Or.inr ha
    · norm_num [M, well, d, hb, FinDist.expect_pure, Harvest.coin,
        FinDist.expect_eq_sum, FinDist.pmf] at ht hx hy
      linarith
  · rintro ⟨hx, hy, hz, he⟩
    refine ⟨?_, ?_, fun s ↦ if s then 4 * (p.1 + x) else 2 * (p.1 + x), ?_⟩
    · intro s a _
      cases s <;> cases a <;> simp [d, hx, hy]
    · rintro (_ | _)
      · exact ⟨false, by simp [M, well], rfl⟩
      · rcases hz with h | h
        · exact ⟨false, Finset.mem_univ _, h⟩
        · exact ⟨true, Finset.mem_univ _, h⟩
    · intro s a ha
      cases s <;> cases a <;> simp [M, well] at ha <;>
        norm_num [M, well, d, hb, FinDist.expect_pure, Harvest.coin,
          FinDist.expect_eq_sum, FinDist.pmf] <;> linarith

/-- Observing pumping is consistent with an entire half-space, including the tie. -/
theorem pump_iff (k : ℝ) (p : ℝ × ℝ) :
    (data k p).2 = 0 ↔ 2 * p.1 + k * p.2 ≤ 8 := by
  obtain ⟨hx, hy, hz, he⟩ :=
    (data_iff k p (data k p).1 (data k p).2).mp rfl
  constructor
  · intro h
    linarith
  · intro h
    rcases hz with h' | h'
    · linarith
    · exact h'

/-- The identified linear combination at one energy intensity. -/
def combined (k : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun p := 2 * p.1 + k * p.2
  map_add' a b := by simp; ring
  map_smul' r a := by simp; ring

/-- Equality of full numerical loss observations reduces to one linear equation. -/
theorem data_eq_iff (k : ℝ) (p q : ℝ × ℝ) :
    data k q = data k p ↔ combined k q = combined k p := by
  obtain ⟨hx, hy, hz, he⟩ := (data_iff k p (data k p).1 (data k p).2).mp rfl
  change data k q = ((data k p).1, (data k p).2) ↔
    2 * q.1 + k * q.2 = 2 * p.1 + k * p.2
  rw [data_iff, he]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hx, hy, hz, h⟩⟩

/-- A linear target is identified precisely when it ignores the direction
`(-k, 2)`. Apply the library's kernel criterion to the reduced observation. -/
theorem one_pump_iff (k : ℝ) (p : ℝ × ℝ) (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) :
    IsPointIdentified Set.univ (data k) L (data k p) ↔ L (-k, 2) = 0 := by
  have h : IsPointIdentified Set.univ (data k) L (data k p) ↔
      IsPointIdentified Set.univ (combined k) L (combined k p) := by
    simp only [isPointIdentified_iff, data_eq_iff]
  rw [h, isPointIdentified_linear_iff _ _ _ ⟨p, rfl⟩]
  constructor
  · intro hn
    exact LinearMap.mem_ker.mp (hn (show (-k, (2 : ℝ)) ∈ (combined k).ker by
      rw [LinearMap.mem_ker]
      change 2 * -k + k * 2 = 0
      ring))
  · intro hL q hq
    have he : 2 * q.1 + k * q.2 = 0 := LinearMap.mem_ker.mp hq
    have hq' : q = (q.2 / 2) • (-k, (2 : ℝ)) := by
      ext <;> simp
      linarith
    rw [LinearMap.mem_ker, hq', map_smul, hL, smul_zero]

/-- Two otherwise identical studies identify both prices exactly when the
electricity requirements differ. The conclusion is for compatible reports. -/
theorem two_pumps_iff (k j : ℝ) (p : ℝ × ℝ) :
    IsPointIdentified Set.univ (fun q ↦ (data k q, data j q)) id
      (data k p, data j p) ↔ k ≠ j := by
  rw [isPointIdentified_iff]
  constructor
  · rintro ⟨q, _, _, hu⟩ rfl
    let z := (p.1 - k, p.2 + 2)
    have hz : data k z = data k p := by
      rw [data_eq_iff]
      change 2 * (p.1 - k) + k * (p.2 + 2) = 2 * p.1 + k * p.2
      ring
    have h : z = p := (hu z (Set.mem_univ _) (Prod.ext hz hz)).trans
      (hu p (Set.mem_univ _) rfl).symm
    have : p.2 + 2 = p.2 := congrArg Prod.snd h
    linarith
  · intro h
    refine ⟨p, Set.mem_univ _, rfl, fun q _ hq ↦ ?_⟩
    have h₁ : 2 * q.1 + k * q.2 = 2 * p.1 + k * p.2 :=
      (data_eq_iff k p q).mp (congrArg Prod.fst hq)
    have h₂ : 2 * q.1 + j * q.2 = 2 * p.1 + j * p.2 :=
      (data_eq_iff j p q).mp (congrArg Prod.snd hq)
    have he : (k - j) * (q.2 - p.2) = 0 := by linarith
    have hs := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h))
    rw [hs] at h₁
    change q = p
    exact Prod.ext (by linarith only [h₁]) hs

/-- With one power unit per extraction two positive price vectors agree. With two
power units the second observation separates them and both farmers stop pumping. -/
theorem positive_prices :
    data 1 (1, 5) = (1/2, 0) ∧ data 1 (2, 3) = (1/2, 0) ∧
    data 2 (1, 5) = (0, 4) ∧ data 2 (2, 3) = (0, 2) := by
  norm_num [data_iff]

private theorem power_bound {k j ε : ℝ} {p q : ℝ × ℝ} (h : k < j) (hq : 0 ≤ q.2)
    (hk : (data k p).1 - (data k q).1 ≤ ε ∧ (data k q).2 - (data k p).2 ≤ ε)
    (hj : (data j q).1 - (data j p).1 ≤ ε ∧ (data j p).2 - (data j q).2 ≤ ε) :
    (j - k) * (p.2 - q.2) ≤ 5 * ε := by
  have eqn (i : ℝ) (r : ℝ × ℝ) := (data_iff i r (data i r).1 (data i r).2).mp rfl
  obtain ⟨_, hpky, _, hpk⟩ := eqn k p
  obtain ⟨hpjx, _, _, hpj⟩ := eqn j p
  obtain ⟨_, _, hzk, hqk⟩ := eqn k q
  obtain ⟨_, _, hzj, hqj⟩ := eqn j q
  -- If q has positive pumping loss at k, it must also prefer waiting at j.
  by_cases hy : (data k q).2 = 0
  · linarith only [hk.1, hj.1, hj.2, hpky, hpk, hpj, hqk, hqj, hy]
  have hx : (data j q).1 = 0 := by
    rcases hzj with hx | hz
    · exact hx
    have hpos := lt_of_le_of_ne (eqn k q).2.1 (Ne.symm hy)
    linarith only [hqk, hqj, hpos, hzk.resolve_right hy, hz, (eqn j q).1,
      mul_nonneg (sub_nonneg.mpr h.le) hq]
  linarith only [hk.1, hk.2, hj.2, hpjx, hpk, hpj, hqk, hqj, hx,
    (eqn k p).1, hzk.resolve_right hy]

/-- If each of the four losses differs by at most ε between two price pairs,
their electricity prices differ by at most `5ε / (j - k)`. Nonnegative electricity
prices rule out two opposing changes of action across increasing energy use. -/
theorem power_error {k j ε : ℝ} {p q : ℝ × ℝ} (h : k < j)
    (hp : 0 ≤ p.2) (hq : 0 ≤ q.2)
    (hd : ∀ i, i = k ∨ i = j →
      |(data i p).1 - (data i q).1| ≤ ε ∧ |(data i p).2 - (data i q).2| ≤ ε) :
    |p.2 - q.2| ≤ 5 * ε / (j - k) := by
  obtain ⟨hkx, hky⟩ := hd k (.inl rfl)
  obtain ⟨hjx, hjy⟩ := hd j (.inr rfl)
  rw [abs_le] at hkx hky hjx hjy
  rw [le_div_iff₀ (sub_pos.mpr h), mul_comm, ← abs_of_pos (sub_pos.mpr h),
    ← abs_mul, abs_le]
  have lo := power_bound (p := q) (q := p) h hp (ε := ε)
    ⟨by linarith, hky.2⟩ ⟨hjx.2, by linarith⟩
  exact ⟨by linarith only [lo], power_bound h hq ⟨hkx.2, by linarith⟩ ⟨by linarith, hjy.2⟩⟩

/-- The factor five is attained with positive prices. Every measurement differs
by at most one half, while the two power prices differ by five halves. -/
theorem power_error_sharp :
    let p : ℝ × ℝ := (5/4, 3)
    let q : ℝ × ℝ := (3, 1/2)
    (∀ i : ℝ, i = 1 ∨ i = 2 →
      |(data i p).1 - (data i q).1| ≤ 1/2 ∧ |(data i p).2 - (data i q).2| ≤ 1/2) ∧
    |p.2 - q.2| = 5 * (1/2) / (2 - 1) := by
  intro p q
  have h₁ : data 1 p = (5/4, 0) := by norm_num [data_iff, p]
  have h₂ : data 1 q = (3/4, 0) := by norm_num [data_iff, q]
  have h₃ : data 2 p = (0, 1/2) := by norm_num [data_iff, p]
  have h₄ : data 2 q = (1/2, 0) := by norm_num [data_iff, q]
  refine ⟨?_, by norm_num [p, q]⟩
  rintro _ (rfl | rfl) <;> norm_num [h₁, h₂, h₃, h₄]

end MathEconLib.Examples.DynamicProgramming.ActionLoss
