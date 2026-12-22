/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Full annuitization without a bequest motive

A household lives for one period for sure and for a second period with probability `p ∈ (0, 1]`.
It has wealth `W`, consumes `c₁ ≤ W` in the first period and carries `W - c₁` into the second at
gross interest factor `R > 0`. Expected utility is
`u c₁ + β * (p * v c₂ + (1 - p) * b B)`, where `c₂` is consumption if alive and `B` is the bequest
if dead.

* A **bond** pays `R * (W - c₁)` whether or not the household is alive: `c₂ = B = R * (W - c₁)`.
* An actuarially fair **annuity** pays `R / p` per unit to survivors and nothing to the estates of
  the dead: `c₂ = (R / p) * (W - c₁)` and `B = 0`. The issuer breaks even,
  `p * (R / p) = R` (`annuity_zero_profit`).

Yaari's result: when bequests give no utility (`b` constant) and `v` is monotone, the annuity
weakly beats the bond at every saving choice, and strictly when `v` is strictly monotone, `β > 0`,
survival is uncertain (`p < 1`) and the household saves (`c₁ < W`). Hence the household's best
utility with annuities is at least its best utility with bonds, strictly so if its best bond plan
saves. A bequest motive reverses the comparison: if `v` is constant and `b` strictly monotone, the
bond strictly beats the annuity whenever the household saves and survival is uncertain.

The statements compare the two assets one at a time; mixing annuities and bonds, loads on annuity
prices and many-period lives are not treated.

## References

Menahem E. Yaari (1965), *Uncertain Lifetime, Life Insurance, and the Theory of the Consumer*,
*Review of Economic Studies* **32**(2), 137–150.
[DOI: 10.2307/2296058](https://doi.org/10.2307/2296058).

Thomas Davidoff, Jeffrey R. Brown and Peter A. Diamond (2005), *Annuities and Individual Welfare*,
*American Economic Review* **95**(5), 1573–1590, Section I.
[DOI: 10.1257/000282805775014281](https://doi.org/10.1257/000282805775014281).

The insurer's zero-profit return also appears in Robert Kirkby's Lean formalization of Obstfeld
and Rogoff, Exercise 3.3 (`blanchard_annuity_zero_profit` in LeanEconomics/InternationalEconomics,
`LifeCycleFiscalPolicy/PerpetualYouth.lean` at `8dd8e672`).
-/

@[expose] public section

namespace MathEconLib.Decision.Annuity

open Set

/-- The actuarially fair gross return on an annuity: `R / p` per unit to survivors. -/
noncomputable def annuityPayout (R p : ℝ) : ℝ := R / p

/-- An issuer who pays `R / p` to the fraction `p` of survivors breaks even. -/
theorem annuity_zero_profit (R : ℝ) {p : ℝ} (hp : p ≠ 0) : p * annuityPayout R p = R := by
  unfold annuityPayout
  field_simp

theorem le_annuityPayout {R p : ℝ} (hR : 0 ≤ R) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    R ≤ annuityPayout R p :=
  le_div_self hR hp0 hp1

theorem lt_annuityPayout {R p : ℝ} (hR : 0 < R) (hp0 : 0 < p) (hp1 : p < 1) :
    R < annuityPayout R p := by
  unfold annuityPayout
  rw [lt_div_iff₀ hp0]
  nlinarith

/-- Expected lifetime utility with first-period consumption `c₁`, consumption `c₂` if alive in
the second period and bequest `B` if not. -/
noncomputable def expectedUtility (u v b : ℝ → ℝ) (β p c₁ c₂ B : ℝ) : ℝ :=
  u c₁ + β * (p * v c₂ + (1 - p) * b B)

/-- Expected utility when savings `W - c₁` are held in bonds. -/
noncomputable def bondUtility (u v b : ℝ → ℝ) (β p R W c₁ : ℝ) : ℝ :=
  expectedUtility u v b β p c₁ (R * (W - c₁)) (R * (W - c₁))

/-- Expected utility when savings `W - c₁` are held in actuarially fair annuities. -/
noncomputable def annuityUtility (u v b : ℝ → ℝ) (β p R W c₁ : ℝ) : ℝ :=
  expectedUtility u v b β p c₁ (annuityPayout R p * (W - c₁)) 0

/-- **Yaari, pointwise.** Without a bequest motive, a fair annuity weakly beats a bond at every
saving choice. -/
theorem bondUtility_le_annuityUtility (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W c₁ : ℝ}
    (hv : Monotone v) (hβ : 0 ≤ β) (hp0 : 0 < p) (hp1 : p ≤ 1) (hR : 0 ≤ R) (hc : c₁ ≤ W) :
    bondUtility u v (fun _ => b₀) β p R W c₁ ≤ annuityUtility u v (fun _ => b₀) β p R W c₁ := by
  unfold bondUtility annuityUtility expectedUtility
  have hcons : R * (W - c₁) ≤ annuityPayout R p * (W - c₁) :=
    mul_le_mul_of_nonneg_right (le_annuityPayout hR hp0 hp1) (sub_nonneg.mpr hc)
  have := hv hcons
  gcongr

/-- **Yaari, strict.** If `v` is strictly monotone, `β > 0`, survival is uncertain and the
household saves, the fair annuity strictly beats the bond. -/
theorem bondUtility_lt_annuityUtility (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W c₁ : ℝ}
    (hv : StrictMono v) (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R) (hc : c₁ < W) :
    bondUtility u v (fun _ => b₀) β p R W c₁ < annuityUtility u v (fun _ => b₀) β p R W c₁ := by
  unfold bondUtility annuityUtility expectedUtility
  have hcons : R * (W - c₁) < annuityPayout R p * (W - c₁) :=
    mul_lt_mul_of_pos_right (lt_annuityPayout hR hp0 hp1) (sub_pos.mpr hc)
  have := hv hcons
  gcongr

/-- **Yaari, value.** Without a bequest motive, the best utility with annuities on `[0, W]` is at
least the utility of any bond plan on `[0, W]`. -/
theorem bondUtility_le_of_isMaxOn (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W a c₁ : ℝ}
    (hv : Monotone v) (hβ : 0 ≤ β) (hp0 : 0 < p) (hp1 : p ≤ 1) (hR : 0 ≤ R)
    (ha : IsMaxOn (annuityUtility u v (fun _ => b₀) β p R W) (Icc 0 W) a) (hc : c₁ ∈ Icc 0 W) :
    bondUtility u v (fun _ => b₀) β p R W c₁ ≤ annuityUtility u v (fun _ => b₀) β p R W a :=
  (bondUtility_le_annuityUtility u v b₀ hv hβ hp0 hp1 hR hc.2).trans (ha hc)

/-- **Yaari, strict value.** If the household's bond plan saves, the best annuity plan does
strictly better. -/
theorem bondUtility_lt_of_isMaxOn (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W a c₁ : ℝ}
    (hv : StrictMono v) (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R)
    (ha : IsMaxOn (annuityUtility u v (fun _ => b₀) β p R W) (Icc 0 W) a) (hc : c₁ ∈ Icc 0 W)
    (hsave : c₁ < W) :
    bondUtility u v (fun _ => b₀) β p R W c₁ < annuityUtility u v (fun _ => b₀) β p R W a :=
  (bondUtility_lt_annuityUtility u v b₀ hv hβ hp0 hp1 hR hsave).trans_le (ha hc)

/-- **A bequest motive breaks the result.** If second-period consumption gives no extra utility
and bequests are strictly valued, the bond strictly beats the annuity whenever the household saves
and survival is uncertain. -/
theorem annuityUtility_lt_bondUtility_of_bequest (u b : ℝ → ℝ) (v₀ : ℝ) {β p R W c₁ : ℝ}
    (hb : StrictMono b) (hβ : 0 < β) (hp1 : p < 1) (hR : 0 < R) (hc : c₁ < W) :
    annuityUtility u (fun _ => v₀) b β p R W c₁ < bondUtility u (fun _ => v₀) b β p R W c₁ := by
  unfold bondUtility annuityUtility expectedUtility
  have hB : b 0 < b (R * (W - c₁)) := hb (mul_pos hR (sub_pos.mpr hc))
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  gcongr

end MathEconLib.Decision.Annuity
