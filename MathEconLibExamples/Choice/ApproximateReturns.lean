/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Sharp stability of returns to scale

Adapted and strengthened from the exact zero-defect mechanism in
constantterm/gln, `ForMathlib/Analysis/RealVariable/Superadditive.lean`,
revision 9924a353b78b2920c20fdf585ae0e302d6206451, Apache-2.0.
A nonnegative superadditive return function on the nonnegative ray,
whose scale-`r` upper bound has a fixed error, is uniformly within a
sharp additive constant of a unique linear return function.
-/

@[expose] public section

namespace MathEconLib.Examples.ApproximateScale

variable {f : ℝ → ℝ} {r K : ℝ}
variable (hn : ∀ x, 0 ≤ x → 0 ≤ f x)
variable (hs : ∀ x y, 0 ≤ x → 0 ≤ y → f x + f y ≤ f (x + y))
variable (hr : 1 < r) (hK : 0 ≤ K)
variable (hc : ∀ x, 0 ≤ x → f (r*x) ≤ r*f x + (r-1)*K)

include hn hs in
private theorem zero_value : f 0 = 0 := by
  have h := hs 0 0 le_rfl le_rfl
  simp only [add_zero] at h
  linarith [hn 0 le_rfl]

include hn hs in
private theorem mono_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    f x ≤ f y := by
  have h := hs x (y-x) hx (sub_nonneg.mpr hxy)
  have he : x+(y-x)=y := by ring
  rw [he] at h
  exact (le_add_of_nonneg_right (hn _ (sub_nonneg.mpr hxy))).trans h

include hn hs in
private theorem multiples (d : ℝ) (hd : 0 ≤ d) (n : ℕ) :
    (n : ℝ)*f d ≤ f ((n : ℝ)*d) := by
  induction n with
  | zero => simpa using hn 0 le_rfl
  | succ n ih =>
    have h := hs ((n : ℝ)*d) d (by positivity) hd
    simp only [Nat.cast_succ, add_mul, one_mul]
    linarith

include hr hc in
private theorem scale_powers (d : ℝ) (hd : 0 ≤ d) (k : ℕ) :
    f (r^k*d) + K ≤ r^k*(f d+K) := by
  have hr0 : 0 ≤ r := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hc (r^k*d) (by positivity)
    simp only [pow_succ', mul_assoc]
    have hi := mul_le_mul_of_nonneg_left ih hr0
    nlinarith only [h, hi]

include hn hs hr hK hc in
/-- A fixed error at one scale controls every proportional comparison. -/
theorem proportional_compare (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    a*f d ≤ f (a*d)+K := by
  have hr0 : 0 < r := by linarith
  by_contra! h
  let δ := a*f d - f (a*d) - K
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (f d / δ) hr
  let n : ℕ := ⌊a*r^k⌋₊
  have hnle : (n : ℝ) ≤ a*r^k := Nat.floor_le (by positivity)
  have hngt : a*r^k < (n : ℝ)+1 := Nat.lt_floor_add_one _
  have hnd : (n : ℝ)*d ≤ r^k*(a*d) := by
    calc
      (n : ℝ)*d ≤ (a*r^k)*d := mul_le_mul_of_nonneg_right hnle hd
      _ = r^k*(a*d) := by ring
  have h1 := (multiples hn hs d hd n).trans
    (mono_nonneg hn hs (by positivity) hnd)
  have h2 := scale_powers hr hc (a*d) (mul_nonneg ha hd) k
  have h3 := mul_le_mul_of_nonneg_right hngt.le (hn d hd)
  have h4 : f d < r^k*δ := (div_lt_iff₀ hδ).mp hk
  have h5 : r^k*δ ≤ f d := by
    dsimp [δ]
    nlinarith [h1, h2, h3, hK]
  exact (not_lt_of_ge h5) h4

include hn hs hr hK hc in
/-- The limiting linear rate exists and lies within the exact fixed defect. -/
theorem exists_rate :
    ∃ α : ℝ, 0 ≤ α ∧ ∀ x, 0 ≤ x → f x ≤ α*x ∧ α*x ≤ f x+K := by
  let S : Set ℝ := {z | ∃ d : ℝ, 0 < d ∧ z = f d / d}
  have hS : S.Nonempty := ⟨f 1, 1, by norm_num, by simp⟩
  have hb : BddAbove S := by
    refine ⟨f 1+K, ?_⟩
    rintro z ⟨d, hd, rfl⟩
    have h := proportional_compare hn hs hr hK hc (1/d) d (by positivity) hd.le
    have he : 1/d*d = 1 := by field_simp [hd.ne']
    rw [he] at h
    simpa [div_eq_mul_inv, mul_comm] using h
  let α := sSup S
  refine ⟨α, ?_, ?_⟩
  · exact (hn 1 (by norm_num)).trans (le_csSup hb ⟨1, by norm_num, by simp⟩)
  · intro x hx
    rcases hx.eq_or_lt with h0 | hx
    · subst x
      simp [zero_value hn hs, hK]
    have hlo : f x/x ≤ α := le_csSup hb ⟨x, hx, rfl⟩
    refine ⟨(div_le_iff₀ hx).mp hlo, ?_⟩
    apply (le_div_iff₀ hx).mp
    apply csSup_le hS
    rintro z ⟨d, hd, rfl⟩
    apply (le_div_iff₀ hx).mpr
    have h := proportional_compare hn hs hr hK hc (x/d) d
      (div_nonneg hx.le hd.le) hd.le
    have he : x/d*d = x := by field_simp [hd.ne']
    rw [he] at h
    calc
      f d/d*x = (x/d)*f d := by ring
      _ ≤ f x+K := h

include hK in
/-- The linear rate is uniquely determined by a bounded absolute gap. -/
theorem rate_unique {α β : ℝ}
    (ha : ∀ x, 0 ≤ x → f x ≤ α*x ∧ α*x ≤ f x+K)
    (hb : ∀ x, 0 ≤ x → f x ≤ β*x ∧ β*x ≤ f x+K) : α = β := by
  have compare (a b : ℝ)
      (h1 : ∀ x, 0 ≤ x → f x ≤ a*x ∧ a*x ≤ f x+K)
      (h2 : ∀ x, 0 ≤ x → f x ≤ b*x ∧ b*x ≤ f x+K) : a ≤ b := by
    by_contra! h
    let x := (K+1)/(a-b)
    have hx : 0 ≤ x := by
      dsimp [x]
      exact div_nonneg (by linarith) (sub_pos.mpr h).le
    have hmul : x*(a-b) = K+1 := by
      dsimp [x]
      field_simp [ne_of_gt (sub_pos.mpr h)]
    linarith [(h1 x hx).2, (h2 x hx).1, hmul]
  exact le_antisymm (compare α β ha hb) (compare β α hb ha)

include hn hs hr in
/-- In the ordinary error parameter, the sharp asymptotic linear rate is unique. -/
theorem existsUnique_rate_of_scale_error {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ x, 0 ≤ x → f (r*x) ≤ r*f x+ε) :
    ∃! α : ℝ, 0 ≤ α ∧ ∀ x, 0 ≤ x →
      f x ≤ α*x ∧ α*x ≤ f x+ε/(r-1) := by
  let K := ε/(r-1)
  have hK : 0 ≤ K := div_nonneg hε (sub_nonneg.mpr hr.le)
  have hkr : (r-1)*K = ε := by
    dsimp [K]
    field_simp [ne_of_gt (sub_pos.mpr hr)]
  have hscaled : ∀ x, 0 ≤ x → f (r*x) ≤ r*f x+(r-1)*K := by
    intro x hx
    rw [hkr]
    exact he x hx
  obtain ⟨a, ha, hbound⟩ := exists_rate hn hs hr hK hscaled
  refine ⟨a, ⟨ha, hbound⟩, ?_⟩
  intro b hb
  exact rate_unique hK hb.2 hbound

/-- A fixed setup-cost technology realizes the sharp uniform defect. -/
noncomputable def setupReturn (a cost x : ℝ) : ℝ := max 0 (a*x-cost)

theorem setup_nonneg (a cost x : ℝ) : 0 ≤ setupReturn a cost x := le_max_left _ _

theorem setup_superadditive {a cost x y : ℝ}
    (ha : 0 ≤ a) (hcost : 0 ≤ cost) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    setupReturn a cost x + setupReturn a cost y ≤ setupReturn a cost (x+y) := by
  unfold setupReturn
  rcases le_total 0 (a*x-cost) with h1 | h1 <;>
    rcases le_total 0 (a*y-cost) with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]
    have hh := le_max_right (0:ℝ) (a*(x+y)-cost)
    nlinarith
  · rw [max_eq_right h1, max_eq_left h2, add_zero]
    have hh := le_max_right (0:ℝ) (a*(x+y)-cost)
    nlinarith [mul_nonneg ha hy]
  · rw [max_eq_left h1, max_eq_right h2, zero_add]
    have hh := le_max_right (0:ℝ) (a*(x+y)-cost)
    nlinarith [mul_nonneg ha hx]
  · rw [max_eq_left h1, max_eq_left h2, add_zero]
    exact le_max_left _ _

theorem setup_scale {a cost x r : ℝ} (hr : 1 < r) (hcost : 0 ≤ cost) :
    setupReturn a cost (r*x) ≤ r*setupReturn a cost x+(r-1)*cost := by
  unfold setupReturn
  have hr0 : 0 ≤ r := by linarith
  apply max_le
  · exact add_nonneg (mul_nonneg hr0 (le_max_left _ _))
      (mul_nonneg (by linarith) hcost)
  · have h := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (a*x-cost)) hr0
    nlinarith

theorem setup_gap_attained {a cost x : ℝ} (h : cost ≤ a*x) :
    a*x - setupReturn a cost x = cost := by
  rw [setupReturn, max_eq_right (sub_nonneg.mpr h)]
  ring

/-- The setup example obeys the raw scale error and attains the claimed
constant whenever the investment covers its setup cost. -/
theorem setup_sharp {a ε r x : ℝ} (hr : 1 < r) (hε : 0 ≤ ε)
    (hcost : ε/(r-1) ≤ a*x) :
    let K := ε/(r-1)
    setupReturn a K (r*x) ≤ r*setupReturn a K x+ε ∧
      a*x - setupReturn a K x = K := by
  intro K
  have hK : 0 ≤ K := div_nonneg hε (sub_nonneg.mpr hr.le)
  have hkr : (r-1)*K = ε := by
    dsimp [K]
    field_simp [ne_of_gt (sub_pos.mpr hr)]
  constructor
  · rw [← hkr]
    exact setup_scale hr hK
  · exact setup_gap_attained hcost

/-- A positive linear setup technology realizes its entire uniform gap
at an explicitly feasible nonnegative scale. -/
theorem setup_attaining_scale {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) :
    ∃ x : ℝ, 0 ≤ x ∧ a*x-setupReturn a K x = K := by
  refine ⟨K/a, div_nonneg hK ha.le, setup_gap_attained ?_⟩
  have h : a*(K/a)=K := by field_simp [ha.ne']
  rw [h]

/-- Example: doubling can incur four units of fixed overhead, and the
linear envelope is exactly four units above realizable return at scale two. -/
example : setupReturn 3 4 (2*2) ≤ 2*setupReturn 3 4 2+4 ∧
    3*2-setupReturn 3 4 2 = 4 := by
  norm_num [setupReturn]

end MathEconLib.Examples.ApproximateScale
