/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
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

Yaari's result: when bequests give no utility (`b` constant) and `v` is monotone on positive
consumption (so log utility is covered), the annuity weakly beats the bond at every saving choice,
and strictly when `v` is strictly monotone on positive consumption, `β > 0`, survival is uncertain
(`p < 1`) and the household saves (`c₁ < W`). The same holds against any mixed portfolio that puts
only a fraction `θ < 1` of savings in annuities, so full annuitization is optimal. Hence the
household's best utility with annuities is at least its best utility with bonds, strictly so if its
best bond plan saves. A best annuity plan exists whenever `u` is continuous on `[0, W]` and `v` is
continuous (`exists_isMaxOn_annuityUtility`). Without these continuity assumptions, the value
theorems apply whenever an annuity maximizer is given.
A bequest motive can reverse the comparison when second-period consumption gives no extra utility:
if `v` is constant and `b` strictly monotone on nonnegative bequests, the bond strictly beats the
annuity whenever the household saves and survival is uncertain.

Loads on annuity prices and many-period lives are not treated.

## References

Menahem E. Yaari (1965), *Uncertain Lifetime, Life Insurance, and the Theory of the Consumer*,
*Review of Economic Studies* **32**(2), 137–150.
[DOI: 10.2307/2296058](https://doi.org/10.2307/2296058).

Thomas Davidoff, Jeffrey R. Brown and Peter A. Diamond (2005), *Annuities and Individual Welfare*,
*American Economic Review* **95**(5), 1573–1590, Section I.
[DOI: 10.1257/000282805775014281](https://doi.org/10.1257/000282805775014281).

The insurer's zero-profit return also appears in Robert Kirkby's Lean formalization of Obstfeld
and Rogoff, Exercise 3.3 (`blanchard_annuity_zero_profit` in LeanEconomics/InternationalEconomics,
`LifeCycleFiscalPolicy/LifeCycleFiscalPolicy/PerpetualYouth.lean` at `8dd8e672`,
Exercise 3(b) of Chapter 3).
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

/-- A fair annuity pays survivors at least the bond return. -/
theorem le_annuityPayout {R p : ℝ} (hR : 0 ≤ R) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    R ≤ annuityPayout R p :=
  le_div_self hR hp0 hp1

/-- With uncertain survival, a fair annuity pays survivors strictly more than the bond. -/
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

/-- Expected utility when a fraction `θ` of savings `W - c₁` is held in actuarially fair
annuities and the rest in bonds: survivors get `(θ * annuityPayout R p + (1 - θ) * R) * (W - c₁)`
and the estate gets `(1 - θ) * R * (W - c₁)`. The bond is `θ = 0` and full annuitization is
`θ = 1`. -/
noncomputable def mixedUtility (u v b : ℝ → ℝ) (β p R W c₁ θ : ℝ) : ℝ :=
  expectedUtility u v b β p c₁
    ((θ * annuityPayout R p + (1 - θ) * R) * (W - c₁)) ((1 - θ) * R * (W - c₁))

/-- The bond is the mixed portfolio with annuity share `θ = 0`. -/
theorem bondUtility_eq_mixedUtility_zero (u v b : ℝ → ℝ) (β p R W c₁ : ℝ) :
    bondUtility u v b β p R W c₁ = mixedUtility u v b β p R W c₁ 0 := by
  unfold bondUtility mixedUtility
  simp

/-- Full annuitization is the mixed portfolio with annuity share `θ = 1`. -/
theorem annuityUtility_eq_mixedUtility_one (u v b : ℝ → ℝ) (β p R W c₁ : ℝ) :
    annuityUtility u v b β p R W c₁ = mixedUtility u v b β p R W c₁ 1 := by
  unfold annuityUtility mixedUtility
  simp

/-- **Yaari, pointwise.** Without a bequest motive, a fair annuity weakly beats a bond at every
saving choice. -/
theorem bondUtility_le_annuityUtility (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W c₁ : ℝ}
    (hv : MonotoneOn v (Ioi 0)) (hβ : 0 ≤ β) (hp0 : 0 < p) (hp1 : p ≤ 1) (hR : 0 < R)
    (hc : c₁ ≤ W) :
    bondUtility u v (fun _ => b₀) β p R W c₁ ≤ annuityUtility u v (fun _ => b₀) β p R W c₁ := by
  rcases eq_or_lt_of_le hc with heq | hlt
  · rw [heq]
    simp [bondUtility, annuityUtility]
  · unfold bondUtility annuityUtility expectedUtility
    have hcons : R * (W - c₁) ≤ annuityPayout R p * (W - c₁) :=
      mul_le_mul_of_nonneg_right (le_annuityPayout hR.le hp0 hp1) (sub_nonneg.mpr hlt.le)
    have hpos : R * (W - c₁) ∈ Ioi (0 : ℝ) := mul_pos hR (sub_pos.mpr hlt)
    have := hv hpos (hpos.trans_le hcons) hcons
    gcongr

/-- **Yaari, strict.** If `v` is strictly monotone on positive consumption, `β > 0`, survival is
uncertain and the household saves, the fair annuity strictly beats the bond. -/
theorem bondUtility_lt_annuityUtility (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W c₁ : ℝ}
    (hv : StrictMonoOn v (Ioi 0)) (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R)
    (hc : c₁ < W) :
    bondUtility u v (fun _ => b₀) β p R W c₁ < annuityUtility u v (fun _ => b₀) β p R W c₁ := by
  unfold bondUtility annuityUtility expectedUtility
  have hcons : R * (W - c₁) < annuityPayout R p * (W - c₁) :=
    mul_lt_mul_of_pos_right (lt_annuityPayout hR hp0 hp1) (sub_pos.mpr hc)
  have hpos : R * (W - c₁) ∈ Ioi (0 : ℝ) := mul_pos hR (sub_pos.mpr hc)
  have := hv hpos (hpos.trans hcons) hcons
  gcongr

/-- **Full annuitization, weak.** Without a bequest motive, putting all savings in fair annuities
weakly beats any mixed portfolio with annuity share `θ ∈ [0, 1]`. -/
theorem mixedUtility_le_annuityUtility (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W c₁ θ : ℝ}
    (hv : MonotoneOn v (Ioi 0)) (hβ : 0 ≤ β) (hp0 : 0 < p) (hp1 : p ≤ 1) (hR : 0 < R)
    (hc : c₁ ≤ W) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    mixedUtility u v (fun _ => b₀) β p R W c₁ θ ≤
      annuityUtility u v (fun _ => b₀) β p R W c₁ := by
  rcases eq_or_lt_of_le hc with heq | hlt
  · rw [heq]
    simp [mixedUtility, annuityUtility]
  · unfold mixedUtility annuityUtility expectedUtility
    have hcoeff : θ * annuityPayout R p + (1 - θ) * R ≤ annuityPayout R p := by
      have h := mul_le_mul_of_nonneg_left (le_annuityPayout hR.le hp0 hp1) (sub_nonneg.mpr hθ1)
      linarith
    have hcons : (θ * annuityPayout R p + (1 - θ) * R) * (W - c₁) ≤
        annuityPayout R p * (W - c₁) :=
      mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr hlt.le)
    have hpos : (θ * annuityPayout R p + (1 - θ) * R) * (W - c₁) ∈ Ioi (0 : ℝ) := by
      apply mul_pos _ (sub_pos.mpr hlt)
      have hpay : 0 < annuityPayout R p := div_pos hR hp0
      rcases eq_or_lt_of_le hθ1 with rfl | hθlt
      · simpa using hpay
      · have h1 : 0 ≤ θ * annuityPayout R p := mul_nonneg hθ0 hpay.le
        have h2 : 0 < (1 - θ) * R := mul_pos (sub_pos.mpr hθlt) hR
        linarith
    have := hv hpos (hpos.trans_le hcons) hcons
    gcongr

/-- **Full annuitization, strict.** If `v` is strictly monotone on positive consumption, `β > 0`,
survival is uncertain, the household saves and the annuity share is `θ < 1`, full annuitization
strictly beats the mixed portfolio. -/
theorem mixedUtility_lt_annuityUtility (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W c₁ θ : ℝ}
    (hv : StrictMonoOn v (Ioi 0)) (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R)
    (hc : c₁ < W) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    mixedUtility u v (fun _ => b₀) β p R W c₁ θ <
      annuityUtility u v (fun _ => b₀) β p R W c₁ := by
  unfold mixedUtility annuityUtility expectedUtility
  have hcoeff : θ * annuityPayout R p + (1 - θ) * R < annuityPayout R p := by
    have h := mul_lt_mul_of_pos_left (lt_annuityPayout hR hp0 hp1) (sub_pos.mpr hθ1)
    linarith
  have hcons : (θ * annuityPayout R p + (1 - θ) * R) * (W - c₁) <
      annuityPayout R p * (W - c₁) :=
    mul_lt_mul_of_pos_right hcoeff (sub_pos.mpr hc)
  have hpos : (θ * annuityPayout R p + (1 - θ) * R) * (W - c₁) ∈ Ioi (0 : ℝ) := by
    apply mul_pos _ (sub_pos.mpr hc)
    have hpay : 0 < annuityPayout R p := div_pos hR hp0
    positivity
  have := hv hpos (hpos.trans hcons) hcons
  gcongr

/-- A best annuity plan exists: if `u` is continuous on `[0, W]` and `v` is continuous, then
annuity utility attains its maximum on `[0, W]`. This supplies the maximizer `a` that the value
theorems below take as a hypothesis. No condition on `b` is needed, since the annuity leaves no
bequest. -/
theorem exists_isMaxOn_annuityUtility (u v b : ℝ → ℝ) (β p R : ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hu : ContinuousOn u (Icc 0 W)) (hv : Continuous v) :
    ∃ a ∈ Icc 0 W, IsMaxOn (annuityUtility u v b β p R W) (Icc 0 W) a := by
  have hg : Continuous fun c₁ : ℝ =>
      β * (p * v (annuityPayout R p * (W - c₁)) + (1 - p) * b 0) := by
    fun_prop
  have hcont : ContinuousOn (annuityUtility u v b β p R W) (Icc 0 W) :=
    hu.add hg.continuousOn
  exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hW) hcont

/-- **Yaari, value.** Without a bequest motive, the best utility with annuities on `[0, W]` is at
least the utility of any bond plan on `[0, W]`. -/
theorem bondUtility_le_of_isMaxOn (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W a c₁ : ℝ}
    (hv : MonotoneOn v (Ioi 0)) (hβ : 0 ≤ β) (hp0 : 0 < p) (hp1 : p ≤ 1) (hR : 0 < R)
    (ha : IsMaxOn (annuityUtility u v (fun _ => b₀) β p R W) (Icc 0 W) a) (hc : c₁ ∈ Icc 0 W) :
    bondUtility u v (fun _ => b₀) β p R W c₁ ≤ annuityUtility u v (fun _ => b₀) β p R W a := by
  exact (bondUtility_le_annuityUtility u v b₀ hv hβ hp0 hp1 hR hc.2).trans (ha hc)

/-- **Yaari, strict value.** If the household's bond plan saves, the best annuity plan does
strictly better. -/
theorem bondUtility_lt_of_isMaxOn (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W a c₁ : ℝ}
    (hv : StrictMonoOn v (Ioi 0)) (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R)
    (ha : IsMaxOn (annuityUtility u v (fun _ => b₀) β p R W) (Icc 0 W) a) (hc : c₁ ∈ Icc 0 W)
    (hsave : c₁ < W) :
    bondUtility u v (fun _ => b₀) β p R W c₁ < annuityUtility u v (fun _ => b₀) β p R W a :=
  (bondUtility_lt_annuityUtility u v b₀ hv hβ hp0 hp1 hR hsave).trans_le (ha hc)

/-- **A bequest motive breaks the result.** If second-period consumption gives no extra utility
and bequests are strictly valued, the bond strictly beats the annuity whenever the household saves
and survival is uncertain. -/
theorem annuityUtility_lt_bondUtility_of_bequest (u b : ℝ → ℝ) (v₀ : ℝ) {β p R W c₁ : ℝ}
    (hb : StrictMonoOn b (Ici 0)) (hβ : 0 < β) (hp1 : p < 1) (hR : 0 < R) (hc : c₁ < W) :
    annuityUtility u (fun _ => v₀) b β p R W c₁ < bondUtility u (fun _ => v₀) b β p R W c₁ := by
  unfold bondUtility annuityUtility expectedUtility
  have hB : b 0 < b (R * (W - c₁)) :=
    hb (le_refl 0) (mul_pos hR (sub_pos.mpr hc)).le (mul_pos hR (sub_pos.mpr hc))
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  gcongr

end MathEconLib.Decision.Annuity
