/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Choice.Value
public import MathEconLib.Taxation.Schedule
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Convex.Extrema
public import Mathlib.Topology.Order.Compact

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paying a business owner by wages or by dividends

An owner-manager splits a pre-tax profit `p` between two channels. Wages `w` are deductible
from profit, bear a payroll rate `c` on top, so that they cost the firm `(1 + c) * w`, and are
taxed by the personal tax `T`. What remains, `remainingProfit p c w = p - (1 + c) * w`, bears the
corporate tax `C` and is paid out as dividends taxed at the flat rate `δ`. The owner's net income
is

`ownerNetIncome T C p c δ w = (w - T w) + (1 - δ) * (y - C y)`, with `y = remainingProfit p c w`.

Both tax bases are nonnegative on the funded wages `fundedWages p c` (`0 ≤ w` and `0 ≤ y`), which
form the interval `[0, p / (1 + c)]` when `1 + c > 0` (`fundedWages_eq_Icc`); `T` and `C` are only
ever evaluated on `Set.Ici 0`. The owner's choice `ownerChoice T C p c δ` is
`ChoiceFunction.ofValue` of the net income on the funded wages: every funded wage with the
greatest net income, ties retained. Membership records feasibility as well as maximization
(`mem_ownerChoice_iff`).

* **Concavity and local-to-global.** For `T` and `C` convex on `Set.Ici 0` and `δ ≤ 1`, net income
  is concave on the funded wages (`concaveOn_ownerNetIncome`), so a local maximizer on them is
  chosen (`mem_ownerChoice_of_isLocalMaxOn`, from Mathlib's
  `IsMaxOn.of_isLocalMaxOn_of_concaveOn`).
* **Existence.** For `T` and `C` continuous on `Set.Ici 0`, `p ≥ 0` and `1 + c > 0`, the choice is
  nonempty (`ownerChoice_nonempty`, from Mathlib's `IsCompact.exists_isMaxOn`). No optimizer is
  selected here.
* **One-sided first-order conditions.** Taxes may have kinks, so the conditions use one-sided
  derivatives: `tL`, `tR` of `T` within `Set.Iic w`, `Set.Ici w`, and `cL`, `cR` of `C` within
  `Set.Iic y`, `Set.Ici y`. Wages and remaining profit move in opposite directions, so the left
  derivative of net income uses the right derivative of `C`, and conversely
  (`hasDerivWithinAt_ownerNetIncome_Iic`, `hasDerivWithinAt_ownerNetIncome_Ici`). At a chosen
  wage, net income has a nonnegative left derivative when `0 < w` and a nonpositive right
  derivative when `0 < y`. With `A = 1 + c` these read
  `A * (1 - δ) * (1 - cR) ≤ 1 - tL` (`marginal_left_of_mem_ownerChoice`) and
  `1 - tR ≤ A * (1 - δ) * (1 - cL)` (`marginal_right_of_mem_ownerChoice`): the marginal net wage
  and the marginal net dividend per unit of profit. When both taxes are differentiable at an
  interior choice they become an equality (`marginal_eq_of_mem_ownerChoice`).
* **Flat rates.** With `T w = t * w` and `C y = κ * y`, net income is affine in `w`
  (`ownerNetIncome_flat`), and comparing `1 - t` with `(1 + c) * (1 - δ) * (1 - κ)` decides the
  choice: all wages when the first is larger (`ownerChoice_flat_of_lt`), all dividends when it is
  smaller (`ownerChoice_flat_of_gt`), and every funded wage at equality
  (`ownerChoice_flat_of_eq`).

A search over the finitely many kinks of bracket schedules is not formalized here.

## References

Merton H. Miller (1977), *Debt and Taxes*, *Journal of Finance* **32**(2), 261–275, §III.
[DOI: 10.1111/j.1540-6261.1977.tb03267.x](https://doi.org/10.1111/j.1540-6261.1977.tb03267.x).
The flat-rate comparison adapts Miller's tax-factor comparison, in which one unit paid through a
deductible channel bears the personal rate once and the other channel bears the corporate and the
personal rates in turn. Miller studies debt and equity with corporate and personal taxes; the
payroll rate `c` is additional modeling here, and this module does not formalize Miller's
financing or market-equilibrium results.
-/

@[expose] public noncomputable section

namespace MathEconLib.Taxation

open Set Filter Topology MathEconLib.Choice

/-- Profit left after paying wages `w` with payroll rate `c` out of the pre-tax profit `p`. -/
def remainingProfit (p c w : ℝ) : ℝ := p - (1 + c) * w

/-- Funded wages: nonnegative wages leaving a nonnegative profit, so that both tax bases are
nonnegative. -/
def fundedWages (p c : ℝ) : Set ℝ := {w | 0 ≤ w ∧ 0 ≤ remainingProfit p c w}

/-- The owner's net income from wages `w`: net wages plus net dividends out of the taxed
remaining profit. -/
def ownerNetIncome (T C : ℝ → ℝ) (p c δ w : ℝ) : ℝ :=
  netIncome T w + (1 - δ) * netIncome C (remainingProfit p c w)

/-- The owner's choice: every funded wage with the greatest net income, ties retained. -/
def ownerChoice (T C : ℝ → ℝ) (p c δ : ℝ) : Set ℝ :=
  ChoiceFunction.ofValue (ownerNetIncome T C p c δ) (fundedWages p c)

variable {T C : ℝ → ℝ} {p c δ w : ℝ}

theorem mem_fundedWages : w ∈ fundedWages p c ↔ 0 ≤ w ∧ 0 ≤ remainingProfit p c w :=
  Iff.rfl

/-- Choice requires feasibility as well as maximization. -/
theorem mem_ownerChoice_iff :
    w ∈ ownerChoice T C p c δ ↔
      w ∈ fundedWages p c ∧ IsMaxOn (ownerNetIncome T C p c δ) (fundedWages p c) w :=
  ChoiceFunction.mem_ofValue _

theorem ownerChoice_subset : ownerChoice T C p c δ ⊆ fundedWages p c :=
  fun _ h ↦ (mem_ownerChoice_iff.1 h).1

/-- Wages are taxed on a nonnegative base. -/
theorem fundedWages_subset_Ici : fundedWages p c ⊆ Ici 0 :=
  fun _ h ↦ mem_Ici.2 (mem_fundedWages.1 h).1

/-- Remaining profit is taxed on a nonnegative base. -/
theorem mapsTo_remainingProfit : MapsTo (remainingProfit p c) (fundedWages p c) (Ici 0) :=
  fun _ h ↦ mem_Ici.2 (mem_fundedWages.1 h).2

/-- Remaining profit falls as wages rise when `1 + c ≥ 0`. -/
theorem antitone_remainingProfit (hA : 0 ≤ 1 + c) : Antitone (remainingProfit p c) := by
  intro x y hxy
  simp only [remainingProfit]
  linarith [mul_le_mul_of_nonneg_left hxy hA]

theorem continuous_remainingProfit : Continuous (remainingProfit p c) :=
  continuous_const.sub (continuous_const.mul continuous_id)

theorem hasDerivAt_remainingProfit (p c w : ℝ) :
    HasDerivAt (remainingProfit p c) (-(1 + c)) w :=
  (((hasDerivAt_id w).const_mul (1 + c)).const_sub p).congr_deriv (by ring)

theorem fundedWages_eq_Icc (hA : 0 < 1 + c) : fundedWages p c = Icc 0 (p / (1 + c)) := by
  ext w
  simp only [mem_fundedWages, mem_Icc, remainingProfit, le_div_iff₀ hA]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

theorem zero_mem_fundedWages (hp : 0 ≤ p) : 0 ∈ fundedWages p c :=
  mem_fundedWages.2 ⟨le_rfl, by simpa [remainingProfit] using hp⟩

theorem convex_fundedWages : Convex ℝ (fundedWages p c) := by
  intro x hx y hy a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  rw [mem_fundedWages] at hx hy ⊢
  simp only [remainingProfit, smul_eq_mul] at hx hy ⊢
  exact ⟨by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1],
    by nlinarith [mul_nonneg ha hx.2, mul_nonneg hb hy.2]⟩

theorem isCompact_fundedWages (hA : 0 < 1 + c) : IsCompact (fundedWages p c) := by
  rw [fundedWages_eq_Icc hA]
  exact isCompact_Icc

/-! ### Concavity, local-to-global, existence -/

/-- With convex taxes and `δ ≤ 1`, net income is concave on the funded wages. -/
theorem concaveOn_ownerNetIncome (hT : ConvexOn ℝ (Ici 0) T) (hC : ConvexOn ℝ (Ici 0) C)
    (hδ : δ ≤ 1) : ConcaveOn ℝ (fundedWages p c) (ownerNetIncome T C p c δ) := by
  refine ⟨convex_fundedWages, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [mem_fundedWages] at hx hy
  have hr : remainingProfit p c (a * x + b * y) =
      a * remainingProfit p c x + b * remainingProfit p c y := by
    simp only [remainingProfit]
    linear_combination (-p) * hab
  have h1 := hT.2 (mem_Ici.2 hx.1) (mem_Ici.2 hy.1) ha hb hab
  have h2 := hC.2 (mem_Ici.2 hx.2) (mem_Ici.2 hy.2) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  simp only [ownerNetIncome, netIncome, hr]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hδ)]

/-- With convex taxes and `δ ≤ 1`, a funded local maximizer of net income is chosen. -/
theorem mem_ownerChoice_of_isLocalMaxOn (hT : ConvexOn ℝ (Ici 0) T) (hC : ConvexOn ℝ (Ici 0) C)
    (hδ : δ ≤ 1) (hw : w ∈ fundedWages p c)
    (h : IsLocalMaxOn (ownerNetIncome T C p c δ) (fundedWages p c) w) :
    w ∈ ownerChoice T C p c δ :=
  mem_ownerChoice_iff.2
    ⟨hw, IsMaxOn.of_isLocalMaxOn_of_concaveOn hw h (concaveOn_ownerNetIncome hT hC hδ)⟩

theorem continuousOn_ownerNetIncome (hT : ContinuousOn T (Ici 0)) (hC : ContinuousOn C (Ici 0)) :
    ContinuousOn (ownerNetIncome T C p c δ) (fundedWages p c) := by
  have hr : ContinuousOn (remainingProfit p c) (fundedWages p c) :=
    continuous_remainingProfit.continuousOn
  exact ((continuousOn_id.sub hT).mono fundedWages_subset_Ici).add
    (continuousOn_const.mul (hr.sub (hC.comp hr mapsTo_remainingProfit)))

/-- **Existence.** With continuous taxes, `p ≥ 0` and `1 + c > 0`, some funded wage is chosen. -/
theorem ownerChoice_nonempty (hT : ContinuousOn T (Ici 0)) (hC : ContinuousOn C (Ici 0))
    (hp : 0 ≤ p) (hA : 0 < 1 + c) : (ownerChoice T C p c δ).Nonempty := by
  obtain ⟨w, hw, hmax⟩ := (isCompact_fundedWages hA).exists_isMaxOn ⟨0, zero_mem_fundedWages hp⟩
    (continuousOn_ownerNetIncome (δ := δ) hT hC)
  exact ⟨w, mem_ownerChoice_iff.2 ⟨hw, hmax⟩⟩

/-! ### One-sided first-order conditions -/

private theorem nonneg_of_isMaxOn_of_hasDerivWithinAt_Iic {f : ℝ → ℝ} {s : Set ℝ} {a f' : ℝ}
    (hmax : IsMaxOn f s a) (hs : ∀ᶠ x in 𝓝[<] a, x ∈ s) (hf : HasDerivWithinAt f f' (Iic a) a) :
    0 ≤ f' := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right] at hf
  refine ge_of_tendsto hf ?_
  filter_upwards [hs, self_mem_nhdsWithin] with x hx hxa
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.2 (isMaxOn_iff.1 hmax x hx))
    (sub_nonpos.2 (mem_Iio.1 hxa).le)

private theorem nonpos_of_isMaxOn_of_hasDerivWithinAt_Ici {f : ℝ → ℝ} {s : Set ℝ} {a f' : ℝ}
    (hmax : IsMaxOn f s a) (hs : ∀ᶠ x in 𝓝[>] a, x ∈ s) (hf : HasDerivWithinAt f f' (Ici a) a) :
    f' ≤ 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hf
  refine le_of_tendsto hf ?_
  filter_upwards [hs, self_mem_nhdsWithin] with x hx hxa
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (isMaxOn_iff.1 hmax x hx))
    (sub_nonneg.2 (mem_Ioi.1 hxa).le)

/-- Left derivative of net income: raising wages from the left lowers remaining profit from the
right, so the corporate tax enters through its right derivative `cR`. -/
theorem hasDerivWithinAt_ownerNetIncome_Iic (hA : 0 ≤ 1 + c) {tL cR : ℝ}
    (hT : HasDerivWithinAt T tL (Iic w) w)
    (hC : HasDerivWithinAt C cR (Ici (remainingProfit p c w)) (remainingProfit p c w)) :
    HasDerivWithinAt (ownerNetIncome T C p c δ) ((1 - tL) - (1 + c) * (1 - δ) * (1 - cR))
      (Iic w) w := by
  have hy := ((hasDerivWithinAt_id _ _).sub hC).comp w
    (hasDerivAt_remainingProfit p c w).hasDerivWithinAt
    fun x (hx : x ∈ Iic w) ↦ mem_Ici.2 (antitone_remainingProfit hA (mem_Iic.1 hx))
  exact (((hasDerivWithinAt_id _ _).sub hT).add (hy.const_mul (1 - δ))).congr_deriv (by ring)

/-- Right derivative of net income: the corporate tax enters through its left derivative `cL`. -/
theorem hasDerivWithinAt_ownerNetIncome_Ici (hA : 0 ≤ 1 + c) {tR cL : ℝ}
    (hT : HasDerivWithinAt T tR (Ici w) w)
    (hC : HasDerivWithinAt C cL (Iic (remainingProfit p c w)) (remainingProfit p c w)) :
    HasDerivWithinAt (ownerNetIncome T C p c δ) ((1 - tR) - (1 + c) * (1 - δ) * (1 - cL))
      (Ici w) w := by
  have hy := ((hasDerivWithinAt_id _ _).sub hC).comp w
    (hasDerivAt_remainingProfit p c w).hasDerivWithinAt
    fun x (hx : x ∈ Ici w) ↦ mem_Iic.2 (antitone_remainingProfit hA (mem_Ici.1 hx))
  exact (((hasDerivWithinAt_id _ _).sub hT).add (hy.const_mul (1 - δ))).congr_deriv (by ring)

/-- **Left condition.** At a chosen positive wage, the marginal net wage from the left is at least
the marginal net dividend: `(1 + c) * (1 - δ) * (1 - cR) ≤ 1 - tL`. -/
theorem marginal_left_of_mem_ownerChoice (hA : 0 ≤ 1 + c) (h : w ∈ ownerChoice T C p c δ)
    (hw : 0 < w) {tL cR : ℝ} (hT : HasDerivWithinAt T tL (Iic w) w)
    (hC : HasDerivWithinAt C cR (Ici (remainingProfit p c w)) (remainingProfit p c w)) :
    (1 + c) * (1 - δ) * (1 - cR) ≤ 1 - tL := by
  obtain ⟨hmem, hmax⟩ := mem_ownerChoice_iff.1 h
  have hs : ∀ᶠ x in 𝓝[<] w, x ∈ fundedWages p c := by
    filter_upwards [Ioo_mem_nhdsLT hw] with x hx
    exact mem_fundedWages.2
      ⟨hx.1.le, (mem_fundedWages.1 hmem).2.trans (antitone_remainingProfit hA hx.2.le)⟩
  have := nonneg_of_isMaxOn_of_hasDerivWithinAt_Iic hmax hs
    (hasDerivWithinAt_ownerNetIncome_Iic hA hT hC)
  linarith

/-- **Right condition.** At a chosen wage leaving a positive profit, the marginal net wage from
the right is at most the marginal net dividend: `1 - tR ≤ (1 + c) * (1 - δ) * (1 - cL)`. -/
theorem marginal_right_of_mem_ownerChoice (hA : 0 ≤ 1 + c) (h : w ∈ ownerChoice T C p c δ)
    (hy : 0 < remainingProfit p c w) {tR cL : ℝ} (hT : HasDerivWithinAt T tR (Ici w) w)
    (hC : HasDerivWithinAt C cL (Iic (remainingProfit p c w)) (remainingProfit p c w)) :
    1 - tR ≤ (1 + c) * (1 - δ) * (1 - cL) := by
  obtain ⟨hmem, hmax⟩ := mem_ownerChoice_iff.1 h
  have hpos : ∀ᶠ x in 𝓝 w, 0 < remainingProfit p c x :=
    (continuous_remainingProfit.tendsto w).eventually_const_lt hy
  have hs : ∀ᶠ x in 𝓝[>] w, x ∈ fundedWages p c := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hpos, self_mem_nhdsWithin] with x hx hxw
    exact mem_fundedWages.2 ⟨(mem_fundedWages.1 hmem).1.trans (mem_Ioi.1 hxw).le, hx.le⟩
  have := nonpos_of_isMaxOn_of_hasDerivWithinAt_Ici hmax hs
    (hasDerivWithinAt_ownerNetIncome_Ici hA hT hC)
  linarith

/-- **Differentiable case.** At a chosen interior wage where both taxes are differentiable, the
marginal net wage equals the marginal net dividend. -/
theorem marginal_eq_of_mem_ownerChoice (hA : 0 ≤ 1 + c) (h : w ∈ ownerChoice T C p c δ)
    (hw : 0 < w) (hy : 0 < remainingProfit p c w) {t' κ' : ℝ} (hT : HasDerivAt T t' w)
    (hC : HasDerivAt C κ' (remainingProfit p c w)) :
    1 - t' = (1 + c) * (1 - δ) * (1 - κ') :=
  le_antisymm
    (marginal_right_of_mem_ownerChoice hA h hy hT.hasDerivWithinAt hC.hasDerivWithinAt)
    (marginal_left_of_mem_ownerChoice hA h hw hT.hasDerivWithinAt hC.hasDerivWithinAt)

/-! ### Flat rates -/

/-- With flat rates, net income is affine in wages. -/
theorem ownerNetIncome_flat (t κ p c δ w : ℝ) :
    ownerNetIncome (fun x ↦ t * x) (fun y ↦ κ * y) p c δ w =
      (1 - δ) * (1 - κ) * p + ((1 - t) - (1 + c) * (1 - δ) * (1 - κ)) * w := by
  simp only [ownerNetIncome, netIncome, remainingProfit]
  ring

variable {t κ : ℝ}

/-- **All wages.** When the net wage rate exceeds the net dividend rate per unit of profit, the
only choice pays the whole profit as wages. -/
theorem ownerChoice_flat_of_lt (hp : 0 ≤ p) (hA : 0 < 1 + c)
    (h : (1 + c) * (1 - δ) * (1 - κ) < 1 - t) :
    ownerChoice (fun x ↦ t * x) (fun y ↦ κ * y) p c δ = {p / (1 + c)} := by
  have hk : 0 < (1 - t) - (1 + c) * (1 - δ) * (1 - κ) := sub_pos.2 h
  have hM : 0 ≤ p / (1 + c) := div_nonneg hp hA.le
  ext w
  rw [mem_ownerChoice_iff, fundedWages_eq_Icc hA, isMaxOn_iff, mem_singleton_iff]
  simp only [ownerNetIncome_flat]
  constructor
  · rintro ⟨hw, hmax⟩
    have := hmax _ (right_mem_Icc.2 hM)
    refine le_antisymm hw.2 (not_lt.1 fun hlt ↦ ?_)
    linarith [mul_lt_mul_of_pos_left hlt hk]
  · rintro rfl
    exact ⟨right_mem_Icc.2 hM, fun x hx ↦ by linarith [mul_le_mul_of_nonneg_left hx.2 hk.le]⟩

/-- **All dividends.** When the net wage rate is below the net dividend rate per unit of profit,
the only choice pays no wages. -/
theorem ownerChoice_flat_of_gt (hp : 0 ≤ p) (hA : 0 < 1 + c)
    (h : 1 - t < (1 + c) * (1 - δ) * (1 - κ)) :
    ownerChoice (fun x ↦ t * x) (fun y ↦ κ * y) p c δ = {0} := by
  have hk : (1 - t) - (1 + c) * (1 - δ) * (1 - κ) < 0 := sub_neg.2 h
  have hM : 0 ≤ p / (1 + c) := div_nonneg hp hA.le
  ext w
  rw [mem_ownerChoice_iff, fundedWages_eq_Icc hA, isMaxOn_iff, mem_singleton_iff]
  simp only [ownerNetIncome_flat]
  constructor
  · rintro ⟨hw, hmax⟩
    have := hmax _ (left_mem_Icc.2 hM)
    refine le_antisymm (not_lt.1 fun hlt ↦ ?_) hw.1
    linarith [mul_lt_mul_of_neg_left hlt hk]
  · rintro rfl
    exact ⟨left_mem_Icc.2 hM, fun x hx ↦ by linarith [mul_le_mul_of_nonpos_left hx.1 hk.le]⟩

/-- **Indifference.** When the two rates are equal, every funded wage is chosen. -/
theorem ownerChoice_flat_of_eq (h : (1 + c) * (1 - δ) * (1 - κ) = 1 - t) :
    ownerChoice (fun x ↦ t * x) (fun y ↦ κ * y) p c δ = fundedWages p c := by
  have hk : (1 - t) - (1 + c) * (1 - δ) * (1 - κ) = 0 := sub_eq_zero.2 h.symm
  ext w
  rw [mem_ownerChoice_iff, isMaxOn_iff]
  refine ⟨And.left, fun hw ↦ ⟨hw, fun x _ ↦ ?_⟩⟩
  rw [ownerNetIncome_flat, ownerNetIncome_flat, hk]
  simp

end MathEconLib.Taxation
