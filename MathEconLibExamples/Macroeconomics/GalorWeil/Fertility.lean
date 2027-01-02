/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How many children can a household afford?

The parent has one unit of time and full-time earnings `z`. Each child costs `k` units
of time and earns `b` in adulthood. Take schooling as given, so both `k` and `b` are
fixed. The parent chooses a real quantity of children subject to a consumption floor
`c`. The floor enters feasibility. Utility depends on own consumption and the combined
earnings of the children.

`Fertility.isChoice_iff` assumes `0 < γ < 1`, a positive subsistence floor `c`,
a positive time cost `k`, positive potential parental earnings `z`, and positive
earnings per child `b`. Under these assumptions it characterizes every optimum.
Below subsistence no feasible choice exists. At the floor only zero is feasible. Above it
the unique optimum spends the smaller of the preferred time share and the share permitted
by subsistence. The log argument compares positive choices. Zero is handled separately.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828, Section I, equations (4)–(10).
[DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
This example isolates the quantity decision conditional on child quality.
-/

@[expose] public section

namespace MathEconLib.Examples.Macroeconomics.GalorWeil

namespace Parent

/-- Candidate time spent raising children, as a share of available time. -/
noncomputable def childTime (γ cMin z : ℝ) : ℝ := min γ (1 - cMin / z)

lemma childTime_pos {γ cMin z : ℝ} (hγ : 0 < γ) (hc : 0 < cMin) (hz : cMin < z) :
    0 < childTime γ cMin z := by
  unfold childTime
  exact lt_min hγ (sub_pos.mpr ((div_lt_one (hc.trans hz)).mpr hz))

lemma childTime_lt_one {γ cMin z : ℝ} (hγ : γ < 1) : childTime γ cMin z < 1 :=
  lt_of_le_of_lt (min_le_left _ _) hγ

private lemma log_support {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hh
  convert hh using 1; field_simp

private lemma log_time_strict {γ cMin z t : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 0 < cMin) (hz : cMin < z)
    (ht : 0 < t) (htcap : t ≤ 1 - cMin / z) (hne : t ≠ childTime γ cMin z) :
    (1 - γ) * Real.log (1 - t) + γ * Real.log t <
      (1 - γ) * Real.log (1 - childTime γ cMin z) +
        γ * Real.log (childTime γ cMin z) := by
  let s := childTime γ cMin z
  have hs : 0 < s := childTime_pos hγ0 hc hz
  have hs1 : s < 1 := childTime_lt_one hγ1
  have ht1 : t < 1 := lt_of_le_of_lt htcap (by have := div_pos hc (hc.trans hz); linarith)
  have h1 := mul_le_mul_of_nonneg_left (log_support (by linarith : 0 < 1 - t)
    (by linarith : 0 < 1 - s)) (by linarith : 0 ≤ 1 - γ)
  have hl := Real.log_lt_sub_one_of_pos (div_pos ht hs)
    (by intro h; exact hne ((div_eq_one_iff_eq hs.ne').mp h))
  rw [Real.log_div ht.ne' hs.ne'] at hl
  have hstrict : Real.log t - Real.log s < (t - s) / s := by
    convert hl using 1; field_simp
  have h2 := mul_lt_mul_of_pos_left hstrict hγ0
  rw [← mul_div_assoc] at h1 h2
  have halg : (1 - γ) * ((1 - t) - (1 - s)) / (1 - s) + γ * (t - s) / s =
      (t - s) * (γ - s) / (s * (1 - s)) := by field_simp; ring
  have hsign : (t - s) * (γ - s) ≤ 0 := by
    by_cases hh : γ ≤ 1 - cMin / z
    · have heq : s = γ := min_eq_left hh
      rw [heq]; simp
    · have heq : s = 1 - cMin / z := min_eq_right (le_of_not_ge hh)
      exact mul_nonpos_of_nonpos_of_nonneg (by rw [heq]; linarith)
        (by rw [heq]; linarith)
  have hbound : (1 - γ) * ((1 - t) - (1 - s)) / (1 - s) + γ * (t - s) / s ≤ 0 := by
    rw [halg]
    exact div_nonpos_of_nonpos_of_nonneg hsign (by positivity)
  change (1 - γ) * Real.log (1 - t) + γ * Real.log t < (1 - γ) * Real.log (1 - s) + γ * Real.log s
  nlinarith

private lemma cobb_time_strict {γ cMin z K t : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 0 < cMin) (hz : cMin < z)
    (hK : 0 < K) (ht : 0 ≤ t) (htcap : t ≤ 1 - cMin / z)
    (hne : t ≠ childTime γ cMin z) :
    (z * (1 - t)) ^ (1 - γ) * (K * t) ^ γ <
      (z * (1 - childTime γ cMin z)) ^ (1 - γ) * (K * childTime γ cMin z) ^ γ := by
  have hs := childTime_pos hγ0 hc hz
  have hs1 := childTime_lt_one (cMin := cMin) (z := z) hγ1
  have hz0 := hc.trans hz
  rcases ht.eq_or_lt with ht | ht
  · subst t
    simp only [mul_zero, Real.zero_rpow hγ0.ne']
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)
  have ht1 : t < 1 := lt_of_le_of_lt htcap (by have := div_pos hc hz0; linarith)
  have hc1 : 0 < z * (1 - t) := mul_pos hz0 (by linarith)
  have hc2 : 0 < z * (1 - childTime γ cMin z) := mul_pos hz0 (by linarith)
  have hb1 := mul_pos hK ht
  have hb2 := mul_pos hK hs
  apply (Real.log_lt_log_iff (mul_pos (Real.rpow_pos_of_pos hc1 _) (Real.rpow_pos_of_pos hb1 _))
    (mul_pos (Real.rpow_pos_of_pos hc2 _) (Real.rpow_pos_of_pos hb2 _))).mp
  rw [Real.log_mul (Real.rpow_pos_of_pos hc1 _).ne' (Real.rpow_pos_of_pos hb1 _).ne',
    Real.log_mul (Real.rpow_pos_of_pos hc2 _).ne' (Real.rpow_pos_of_pos hb2 _).ne',
    Real.log_rpow hc1, Real.log_rpow hb1, Real.log_rpow hc2, Real.log_rpow hb2,
    Real.log_mul hz0.ne' (by linarith : 1 - t ≠ 0),
    Real.log_mul hz0.ne' (by linarith : 1 - childTime γ cMin z ≠ 0),
    Real.log_mul hK.ne' ht.ne', Real.log_mul hK.ne' hs.ne']
  have := log_time_strict hγ0 hγ1 hc hz ht htcap hne
  nlinarith

end Parent

/-- Preference weight, subsistence consumption, and fixed time cost per child. -/
structure Fertility where
  γ : ℝ
  c : ℝ
  k : ℝ

namespace Fertility

/-- Interior preference weight, positive subsistence and positive time cost. -/
def Regular (F : Fertility) : Prop :=
  0 < F.γ ∧ F.γ < 1 ∧ 0 < F.c ∧ 0 < F.k

/-- Candidate fertility. It is a feasible choice only when income covers subsistence. -/
noncomputable def quantity (F : Fertility) (z : ℝ) : ℝ :=
  Parent.childTime F.γ F.c z / F.k

/-- A nonnegative quantity satisfying the subsistence budget inequality.
With positive potential income, subsistence floor and time cost, this also ensures
that child-rearing time is below the unit endowment. Without these restrictions,
the raw predicate need not describe a feasible time allocation. -/
def Feasible (F : Fertility) (z n : ℝ) : Prop :=
  0 ≤ n ∧ F.c ≤ z * (1 - n * F.k)

/-- Cobb–Douglas utility from own consumption and total child earnings. -/
noncomputable def utility (F : Fertility) (z b n : ℝ) : ℝ :=
  (z * (1 - n * F.k)) ^ (1 - F.γ) * (b * n) ^ F.γ

/-- Feasible global maximization over all divisible quantities of children. -/
def IsChoice (F : Fertility) (z b n : ℝ) : Prop :=
  F.Feasible z n ∧ ∀ m, F.Feasible z m → F.utility z b m ≤ F.utility z b n

/-- At positive potential income, feasibility is nonnegativity and the normalized time bound. -/
theorem feasible_iff_time_le {F : Fertility} {z n : ℝ} (hz : 0 < z) :
    F.Feasible z n ↔ 0 ≤ n ∧ n * F.k ≤ 1 - F.c / z := by
  unfold Feasible
  refine and_congr_right fun _ ↦ ?_
  rw [le_sub_comm, div_le_iff₀ hz, mul_comm]

lemma feasible_time_le {F : Fertility} {z n : ℝ} (hz : 0 < z)
    (hf : F.Feasible z n) : n * F.k ≤ 1 - F.c / z :=
  ((feasible_iff_time_le hz).mp hf).2

/-- With positive potential income and nonnegative time cost per child, feasibility implies
that income covers subsistence. -/
lemma feasible_income {F : Fertility} {z n : ℝ} (hk : 0 ≤ F.k)
    (hz : 0 < z) (hf : F.Feasible z n) : F.c ≤ z := by
  have ht := mul_nonneg hf.1 hk
  have hh := hf.2
  nlinarith [mul_nonneg hz.le ht]

lemma quantity_feasible {F : Fertility} {z : ℝ} (h : F.Regular)
    (hz : F.c ≤ z) : F.Feasible z (F.quantity z) := by
  have hz0 := h.2.2.1.trans_le hz
  have hs : 0 ≤ Parent.childTime F.γ F.c z :=
    le_min h.1.le (sub_nonneg.mpr ((div_le_one hz0).mpr hz))
  apply (feasible_iff_time_le hz0).mpr
  refine ⟨div_nonneg hs h.2.2.2.le, ?_⟩
  unfold quantity
  rw [div_mul_cancel₀ _ h.2.2.2.ne']
  exact min_le_right _ _

lemma boundary_quantity {F : Fertility} (h : F.Regular) : F.quantity F.c = 0 := by
  simp [quantity, Parent.childTime, div_self h.2.2.1.ne', min_eq_right h.1.le]

/-- Positive subsistence and child-rearing cost force zero fertility at the floor. -/
lemma boundary_feasible_zero {F : Fertility} {n : ℝ}
    (hc : 0 < F.c) (hk : 0 < F.k) (hf : F.Feasible F.c n) : n = 0 := by
  have ht := feasible_time_le hc hf
  rw [div_self hc.ne'] at ht
  have hn : n ≤ 0 := by nlinarith [hk]
  exact le_antisymm hn hf.1

/-- Every distinct feasible fertility has strictly smaller utility above subsistence. -/
theorem strict_optimal {F : Fertility} {z b n : ℝ} (h : F.Regular)
    (hz : F.c < z) (hb : 0 < b) (hf : F.Feasible z n)
    (hne : n ≠ F.quantity z) : F.utility z b n < F.utility z b (F.quantity z) := by
  have hk := h.2.2.2
  have ht : n * F.k ≠ Parent.childTime F.γ F.c z := by
    intro heq
    exact hne ((eq_div_iff hk.ne').mpr heq)
  have hlt := Parent.cobb_time_strict h.1 h.2.1 h.2.2.1 hz (div_pos hb hk)
    (mul_nonneg hf.1 hk.le) (feasible_time_le (h.2.2.1.trans hz) hf) ht
  have hleft : b / F.k * (n * F.k) = b * n := by field_simp
  have hright : b / F.k * Parent.childTime F.γ F.c z = b * F.quantity z := by
    unfold quantity
    ring
  rw [hleft, hright] at hlt
  unfold utility quantity
  rw [div_mul_cancel₀ _ hk.ne']
  exact hlt

/-- A feasible optimizer exists exactly at or above subsistence and is unique. -/
theorem isChoice_iff {F : Fertility} {z b n : ℝ} (h : F.Regular)
    (hz : 0 < z) (hb : 0 < b) :
    F.IsChoice z b n ↔ F.c ≤ z ∧ n = F.quantity z := by
  constructor
  · intro hn
    have hcz := feasible_income h.2.2.2.le hz hn.1
    refine ⟨hcz, ?_⟩
    rcases hcz.eq_or_lt with heq | hlt
    · subst z
      rw [boundary_feasible_zero h.2.2.1 h.2.2.2 hn.1, boundary_quantity h]
    · by_contra hne
      exact (not_lt_of_ge (hn.2 _ (quantity_feasible h hcz)))
        (strict_optimal h hlt hb hn.1 hne)
  · rintro ⟨hcz, rfl⟩
    refine ⟨quantity_feasible h hcz, ?_⟩
    intro m hm
    rcases hcz.eq_or_lt with heq | hlt
    · subst z
      rw [boundary_feasible_zero h.2.2.1 h.2.2.2 hm, boundary_quantity h]
    · by_cases heq : m = F.quantity z
      · rw [heq]
      · exact (strict_optimal h hlt hb hm heq).le

end Fertility
end MathEconLib.Examples.Macroeconomics.GalorWeil
