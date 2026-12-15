/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedMoav
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Conditional loss of the quality type and vanishing technological growth

This sensitivity analysis changes the growth assumptions in Appendix 1.
Uniform relative fertility disadvantage gives a geometric odds bound. If
lower-type innovation contracts and the composition increment is bounded by
C q, technological growth also has a geometric upper bound. These restrictions
are alternatives to the positive A5 barrier. No return to subsistence, decline
of technology levels, or regression of output per worker is asserted.

## References

Oded Galor and Omer Moav (2002), *Natural Selection and the Origin of Economic
Growth*, *Quarterly Journal of Economics* **117**(4), 1133–1191.
[Paper](https://warwick.ac.uk/fac/soc/economics/staff/omoav/qjec_117_04_1133_0.pdf).
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedMoav
open Filter

def odds (q : ℝ) : ℝ := q / (1 - q)

theorem nextShare_lt_one {q a b : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 < a) (hb : 0 < b) : nextShare q a b < 1 := by
  apply (div_lt_one (mean_pos hq hq1.le ha hb)).mpr
  unfold mean
  have := mul_pos (sub_pos.mpr hq1) hb
  linarith

theorem odds_nextShare {q a b : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 < a) (hb : 0 < b) :
    odds (nextShare q a b) = odds q * (a / b) := by
  have hm := (mean_pos hq hq1.le ha hb).ne'
  have hq' := (sub_pos.mpr hq1).ne'
  have hb' := hb.ne'
  have hd : 1 - nextShare q a b = (1 - q) * b / mean q a b := by
    unfold nextShare
    field_simp
    unfold mean
    ring
  unfold odds
  rw [hd]
  unfold nextShare
  field_simp

theorem share_le_odds {q : ℝ} (_hq : 0 ≤ q) (hq1 : q < 1) : q ≤ odds q := by
  apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
  nlinarith [sq_nonneg q]

/-- A uniform schooling-cost ratio gives the required relative fertility
bound when both consumption constraints are slack. -/
theorem affluent_fertility_ratio {γ c δ za zb ea eb κ : ℝ}
    (hγ : 0 ≤ γ) (ha : γ ≤ 1 - c / za) (hb : γ ≤ 1 - c / zb)
    (hka : 0 < δ + ea) (hkb : 0 < δ + eb)
    (hcost : δ + eb ≤ κ * (δ + ea)) :
    fertility γ c δ za ea ≤ κ * fertility γ c δ zb eb := by
  simp only [fertility, childTime, min_eq_left ha, min_eq_left hb]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hka hkb).mpr
  have := mul_le_mul_of_nonneg_left hcost hγ
  nlinarith

namespace Model

theorem path_odds_bound (P : Model) {s : ℕ → State} {κ : ℝ}
    (hs : P.IsPath s) (hv : ∀ t, P.Viable (s t))
    (hq0 : 0 ≤ (s 0).q) (hq1 : (s 0).q < 1) (hκ : 0 ≤ κ)
    (hdis : ∀ t, P.birthsA (s t) ≤ κ * P.birthsB (s t)) :
    ∀ t, 0 ≤ (s t).q ∧ (s t).q < 1 ∧
      odds (s t).q ≤ κ ^ t * odds (s 0).q := by
  intro t
  induction t with
  | zero => exact ⟨hq0, hq1, by simp⟩
  | succ t ih =>
    obtain ⟨ha, hb⟩ := P.viable_births_pos (hv t)
    have hratio : P.birthsA (s t) / P.birthsB (s t) ≤ κ :=
      (div_le_iff₀ hb).mpr (hdis t)
    have ho : 0 ≤ odds (s t).q := div_nonneg ih.1 (sub_pos.mpr ih.2.1).le
    rw [hs.1 t]
    refine ⟨(nextShare_mem ih.1 ih.2.1.le ha hb).1,
      nextShare_lt_one ih.1 ih.2.1 ha hb, ?_⟩
    change odds (nextShare (s t).q (P.birthsA (s t)) (P.birthsB (s t))) ≤ _
    rw [odds_nextShare ih.1 ih.2.1 ha hb]
    calc
      _ ≤ odds (s t).q * κ := mul_le_mul_of_nonneg_left hratio ho
      _ ≤ (κ ^ t * odds (s 0).q) * κ := mul_le_mul_of_nonneg_right ih.2.2 hκ
      _ = κ ^ (t + 1) * odds (s 0).q := by rw [pow_succ]; ring

theorem path_share_geometric (P : Model) {s : ℕ → State} {κ : ℝ}
    (hs : P.IsPath s) (hv : ∀ t, P.Viable (s t))
    (hq0 : 0 ≤ (s 0).q) (hq1 : (s 0).q < 1) (hκ : 0 ≤ κ)
    (hdis : ∀ t, P.birthsA (s t) ≤ κ * P.birthsB (s t)) (t : ℕ) :
    0 ≤ (s t).q ∧ (s t).q ≤ κ ^ t * odds (s 0).q := by
  obtain ⟨h0, h1, ho⟩ := P.path_odds_bound hs hv hq0 hq1 hκ hdis t
  exact ⟨h0, (share_le_odds h0 h1).trans ho⟩

theorem quality_share_tendsTo_zero (P : Model) {s : ℕ → State} {κ : ℝ}
    (hs : P.IsPath s) (hv : ∀ t, P.Viable (s t))
    (hq0 : 0 ≤ (s 0).q) (hq1 : (s 0).q < 1) (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (hdis : ∀ t, P.birthsA (s t) ≤ κ * P.birthsB (s t)) :
    Tendsto (fun t => (s t).q) atTop (nhds 0) := by
  have hb := P.path_share_geometric hs hv hq0 hq1 hκ hdis
  apply squeeze_zero (fun t => (hb t).1) (fun t => (hb t).2)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ hκ1).mul_const (odds (s 0).q)

/-- The extra rate r can always be selected between max(κ,ρ) and one.
The conclusion is an explicit bound, not merely a convergence assertion. -/
theorem growth_geometric_bound (P : Model) {s : ℕ → State} {κ ρ C r : ℝ}
    (hs : P.IsPath s) (hv : ∀ t, P.Viable (s t))
    (hq0 : 0 ≤ (s 0).q) (hq1 : (s 0).q < 1)
    (hκ : 0 ≤ κ) (hκr : κ ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ < r) (hC : 0 ≤ C)
    (hdis : ∀ t, P.birthsA (s t) ≤ κ * P.birthsB (s t))
    (hg0 : 0 ≤ (s 0).g)
    (hlower : ∀ t, P.φ (P.eB (s t).g) ≤ ρ * (s t).g)
    (hincrement : ∀ t, P.growth (s t).g (s t).q ≤
      P.φ (P.eB (s t).g) + C * (s t).q) :
    ∀ t, (s t).g ≤ r ^ t * ((s 0).g + C * odds (s 0).q / (r - ρ)) := by
  let B := (s 0).g + C * odds (s 0).q / (r - ρ)
  have ho : 0 ≤ odds (s 0).q := div_nonneg hq0 (sub_pos.mpr hq1).le
  have hr : 0 ≤ r := hκ.trans hκr
  have hd : 0 < r - ρ := sub_pos.mpr hρr
  have hcancel : (C * odds (s 0).q / (r - ρ)) * (r - ρ) =
      C * odds (s 0).q := div_mul_cancel₀ _ hd.ne'
  have hcoef : ρ * B + C * odds (s 0).q ≤ r * B := by
    dsimp [B]
    nlinarith [mul_nonneg hd.le hg0]
  have hbase : (s 0).g ≤ B := by
    dsimp [B]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hC ho) hd.le)
  intro t
  change (s t).g ≤ r ^ t * B
  induction t with
  | zero => simpa using hbase
  | succ t ih =>
    have hq := (P.path_share_geometric hs hv hq0 hq1 hκ hdis t).2
    have hqr : (s t).q ≤ r ^ t * odds (s 0).q :=
      hq.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ hκr t) ho)
    have hrec : (s (t + 1)).g ≤ ρ * (s t).g + C * (s t).q := by
      rw [hs.1 t]
      change P.growth (s t).g (s t).q ≤ _
      linarith [hincrement t, hlower t]
    have hg := mul_le_mul_of_nonneg_left ih hρ
    have hqc := mul_le_mul_of_nonneg_left hqr hC
    have hb := mul_le_mul_of_nonneg_left hcoef (pow_nonneg hr t)
    rw [pow_succ]
    nlinarith

theorem growth_tendsTo_zero (P : Model) {s : ℕ → State} {κ ρ C r : ℝ}
    (hs : P.IsPath s) (hv : ∀ t, P.Viable (s t))
    (hq0 : 0 ≤ (s 0).q) (hq1 : (s 0).q < 1)
    (hκ : 0 ≤ κ) (hκr : κ ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ < r)
    (hr1 : r < 1) (hC : 0 ≤ C)
    (hdis : ∀ t, P.birthsA (s t) ≤ κ * P.birthsB (s t))
    (hg : ∀ t, 0 ≤ (s t).g)
    (hlower : ∀ t, P.φ (P.eB (s t).g) ≤ ρ * (s t).g)
    (hincrement : ∀ t, P.growth (s t).g (s t).q ≤
      P.φ (P.eB (s t).g) + C * (s t).q) :
    Tendsto (fun t => (s t).g) atTop (nhds 0) := by
  apply squeeze_zero hg (P.growth_geometric_bound hs hv hq0 hq1 hκ hκr hρ hρr
    hC hdis (hg 0) hlower hincrement)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hκ.trans hκr) hr1).mul_const
    ((s 0).g + C * odds (s 0).q / (r - ρ))

/-- The affluent schooling-cost condition supplies the fertility restriction
on the actual endogenous path. A strict gap at each date alone would not give
the uniform contraction factor required by the limit theorem. -/
theorem affluent_path_disadvantage (P : Model) {s : ℕ → State} {κ : ℝ}
    (hv : ∀ t, P.Viable (s t))
    (hslack : ∀ t, P.γ ≤ 1 - P.c / P.incomeA (s t) ∧
      P.γ ≤ 1 - P.c / P.incomeB (s t))
    (hcost : ∀ t, P.δ + P.eB (P.growth (s t).g (s t).q) ≤
      κ * (P.δ + P.eA (P.growth (s t).g (s t).q))) :
    ∀ t, P.birthsA (s t) ≤ κ * P.birthsB (s t) := by
  intro t
  obtain ⟨hγ, _, _, _, hka, hkb⟩ := hv t
  exact affluent_fertility_ratio hγ.le (hslack t).1 (hslack t).2 hka hkb (hcost t)

/-- With both contraction factors below one, a common geometric comparison
rate exists. No separate rate-selection premise is needed by the consumer. -/
theorem alternative_regime_limits (P : Model) {s : ℕ → State} {κ ρ C : ℝ}
    (hs : P.IsPath s) (hv : ∀ t, P.Viable (s t))
    (hq0 : 0 ≤ (s 0).q) (hq1 : (s 0).q < 1)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hdis : ∀ t, P.birthsA (s t) ≤ κ * P.birthsB (s t))
    (hg : ∀ t, 0 ≤ (s t).g)
    (hlower : ∀ t, P.φ (P.eB (s t).g) ≤ ρ * (s t).g)
    (hincrement : ∀ t, P.growth (s t).g (s t).q ≤
      P.φ (P.eB (s t).g) + C * (s t).q) :
    Tendsto (fun t => (s t).q) atTop (nhds 0) ∧
      Tendsto (fun t => (s t).g) atTop (nhds 0) := by
  obtain ⟨r, hr, hr1⟩ := exists_between (max_lt hκ1 hρ1)
  exact ⟨P.quality_share_tendsTo_zero hs hv hq0 hq1 hκ hκ1 hdis,
    P.growth_tendsTo_zero hs hv hq0 hq1 hκ ((le_max_left _ _).trans hr.le)
      hρ ((le_max_right _ _).trans_lt hr) hr1 hC hdis hg hlower hincrement⟩

/-- A bounded education gap and an upper Lipschitz slope on innovation
supply the composition-increment premise with C = K D. -/
theorem growth_increment_of_bounded_gap (P : Model) {g q K D : ℝ}
    (hq : 0 ≤ q) (hK : 0 ≤ K)
    (he : P.eB g ≤ P.eA g) (hgap : P.eA g - P.eB g ≤ D)
    (hφ : ∀ u v, u ≤ v → P.φ v ≤ P.φ u + K * (v - u)) :
    P.growth g q ≤ P.φ (P.eB g) + (K * D) * q := by
  have hmix : P.eB g ≤ P.education g q := by
    unfold education mean
    nlinarith [mul_nonneg hq (sub_nonneg.mpr he)]
  have hbound := hφ _ _ hmix
  have hgapq := mul_le_mul_of_nonneg_left hgap hq
  have hscaled := mul_le_mul_of_nonneg_left hgapq hK
  unfold growth education mean at *
  nlinarith

/-- A positive A5 witness is incompatible with uniform strict contraction
of the lower type at that witness. -/
theorem contraction_excludes_A5 (P : Model) {gstar ρ : ℝ}
    (hg : 0 < gstar) (hρ : ρ < 1)
    (hcontract : P.φ (P.eB gstar) ≤ ρ * gstar) :
    ¬ gstar ≤ P.φ (P.eB gstar) := by
  intro hA5
  nlinarith

end Model
end MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedMoav
