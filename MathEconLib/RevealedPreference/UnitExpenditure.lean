/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.RevealedPreference.Basic
public import MathEconLib.Choice.Maximizers
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Unit expenditure and commodity demand

The lower envelope of price-normalized costs defines a utility on finite commodity bundles.
A nonnegative supporting bundle at the queried price attains unit expenditure. Scaling all
such bundles gives the full set of utility maximizers at positive income. A price derivative
at an interior price identifies a unique supporting bundle.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.RevealedPreference

open Set
open scoped BigOperators

variable {L : ℕ}

/-- A bundle's continuous linear cost functional on prices. -/
def bundleCost : Bundle L →L[ℝ] (Bundle L →L[ℝ] ℝ) :=
  ∑ i : Fin L, (ContinuousLinearMap.proj i).smulRight (ContinuousLinearMap.proj i)

@[simp]
theorem bundleCost_apply (y p : Bundle L) : bundleCost y p = dot p y := by
  simp [bundleCost, dot, dotProduct, mul_comm]

theorem bundleCost_injective : Function.Injective (bundleCost (L := L)) := by
  intro x y h
  refine dotProduct_eq x y fun p ↦ ?_
  have hp := congrArg (fun f : Bundle L →L[ℝ] ℝ ↦ f p) h
  simpa only [bundleCost_apply, dot, dotProduct_comm p] using hp

/-- Utility as the lower envelope of expenditure-normalized commodity costs.
Only its values on nonnegative bundles are used in the choice theorem. -/
def unitExpenditureUtility (P : Set (Bundle L)) (e : Bundle L → ℝ) : Utility L :=
  fun y ↦ sInf ((fun q ↦ dot q y / e q) '' P)

/-- Nonnegative bundles whose cost dominates unit expenditure at every price in `P` and
equals it at `p`. -/
def unitExpenditureSupports (P : Set (Bundle L)) (e : Bundle L → ℝ) (p : Bundle L) :
    Set (Bundle L) :=
  {y | Nonnegative y ∧ (∀ q ∈ P, e q ≤ dot q y) ∧ dot p y = e p}

private theorem normalizedCosts_bddBelow {P : Set (Bundle L)} {e : Bundle L → ℝ}
    (hprice : ∀ p ∈ P, Nonnegative p) (hepos : ∀ p ∈ P, 0 < e p)
    {y : Bundle L} (hy : Nonnegative y) :
    BddBelow ((fun q ↦ dot q y / e q) '' P) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact div_nonneg (dotProduct_nonneg_of_nonneg (hprice q hq) hy) (hepos q hq).le

/-- At nonnegative admissible prices, normalized expenditure bounds constructed utility. -/
theorem unitExpenditureUtility_le_of_nonneg_prices {P : Set (Bundle L)} {e : Bundle L → ℝ}
    (hprice : ∀ p ∈ P, Nonnegative p) (hepos : ∀ p ∈ P, 0 < e p)
    {p y : Bundle L} (hp : p ∈ P) (hy : Nonnegative y) :
    unitExpenditureUtility P e y ≤ dot p y / e p :=
  csInf_le (normalizedCosts_bddBelow hprice hepos hy) ⟨p, hp, rfl⟩

/-- Normalized expenditure at any admissible price bounds constructed utility. -/
theorem unitExpenditureUtility_le {P : Set (Bundle L)} {e : Bundle L → ℝ}
    (hprice : ∀ p ∈ P, ∀ i, 0 < p i) (hepos : ∀ p ∈ P, 0 < e p)
    {p y : Bundle L} (hp : p ∈ P) (hy : Nonnegative y) :
    unitExpenditureUtility P e y ≤ dot p y / e p :=
  unitExpenditureUtility_le_of_nonneg_prices (fun q hq i ↦ (hprice q hq i).le) hepos hp hy

/-- A nonnegative bundle reaches utility level `t` exactly when its cost covers `t * e q`
at every admissible price `q`. -/
theorem le_unitExpenditureUtility_iff {P : Set (Bundle L)} {e : Bundle L → ℝ}
    (hprice : ∀ q ∈ P, Nonnegative q) (hepos : ∀ q ∈ P, 0 < e q) (hP : P.Nonempty)
    {y : Bundle L} (hy : Nonnegative y) {t : ℝ} :
    t ≤ unitExpenditureUtility P e y ↔ ∀ q ∈ P, t * e q ≤ dot q y := by
  constructor
  · intro ht q hq
    exact (le_div_iff₀ (hepos q hq)).mp
      (ht.trans (unitExpenditureUtility_le_of_nonneg_prices hprice hepos hq hy))
  · intro ht
    apply le_csInf (hP.image _)
    rintro _ ⟨q, hq, rfl⟩
    exact (le_div_iff₀ (hepos q hq)).mpr (ht q hq)

/-- Unit expenditure is the attained least cost of a nonnegative bundle with utility
at least one, provided there is a supporting bundle at the queried price. -/
theorem isLeast_unitExpenditureUtility {P : Set (Bundle L)} {e : Bundle L → ℝ}
    (hprice : ∀ q ∈ P, Nonnegative q) (hepos : ∀ q ∈ P, 0 < e q)
    {p : Bundle L} (hp : p ∈ P) (hs : (unitExpenditureSupports P e p).Nonempty) :
    IsLeast (dot p '' {y | Nonnegative y ∧ 1 ≤ unitExpenditureUtility P e y}) (e p) := by
  constructor
  · obtain ⟨y, hy⟩ := hs
    have hyval : 1 ≤ unitExpenditureUtility P e y :=
      (le_unitExpenditureUtility_iff hprice hepos ⟨p, hp⟩ hy.1).mpr
        (by simpa only [one_mul] using hy.2.1)
    exact ⟨y, ⟨hy.1, hyval⟩, hy.2.2⟩
  · rintro _ ⟨y, ⟨hy, hyval⟩, rfl⟩
    simpa only [one_mul] using
      (le_unitExpenditureUtility_iff hprice hepos ⟨p, hp⟩ hy).mp hyval p hp

/-- At positive income, the utility maximizers are exactly the supporting bundles at `p`
scaled by income divided by unit expenditure. -/
theorem maximizers_unitExpenditureUtility_eq_image_supports
    {P : Set (Bundle L)} {e : Bundle L → ℝ}
    (hprice : ∀ q ∈ P, Nonnegative q) (hepos : ∀ q ∈ P, 0 < e q)
    {p : Bundle L} (hp : p ∈ P) (hs : (unitExpenditureSupports P e p).Nonempty)
    {m : ℝ} (hm : 0 < m) :
    Choice.maximizers (Preferences.Preference.ofUtility (unitExpenditureUtility P e))
      (nonnegativeBudget p m) = (fun y ↦ (m / e p) • y) '' unitExpenditureSupports P e p := by
  let t := m / e p
  have ht : 0 < t := div_pos hm (hepos p hp)
  have hte : t * e p = m := div_mul_cancel₀ m (hepos p hp).ne'
  have hupper {y : Bundle L} (hy : y ∈ nonnegativeBudget p m) :
      unitExpenditureUtility P e y ≤ t :=
    (unitExpenditureUtility_le_of_nonneg_prices hprice hepos hp hy.1).trans
      (div_le_div_of_nonneg_right hy.2 (hepos p hp).le)
  have hscaled {z : Bundle L} (hz : z ∈ unitExpenditureSupports P e p) :
      t • z ∈ nonnegativeBudget p m ∧ t ≤ unitExpenditureUtility P e (t • z) := by
    have hnonneg : Nonnegative (t • z) := fun i ↦ mul_nonneg ht.le (hz.1 i)
    have hcost : dot p (t • z) = m := by
      simp only [dot, dotProduct_smul, smul_eq_mul]
      change t * dot p z = m
      rw [hz.2.2, hte]
    refine ⟨⟨hnonneg, hcost.le⟩,
      (le_unitExpenditureUtility_iff hprice hepos ⟨p, hp⟩ hnonneg).mpr ?_⟩
    intro q hq
    simpa only [dot, dotProduct_smul, smul_eq_mul] using
      mul_le_mul_of_nonneg_left (hz.2.1 q hq) ht.le
  obtain ⟨x, hx⟩ := hs
  ext y
  rw [Choice.mem_maximizers]
  constructor
  · rintro ⟨hy, hymax⟩
    have hyval : t ≤ unitExpenditureUtility P e y :=
      (hscaled hx).2.trans (hymax (t • x) (hscaled hx).1)
    have hsupport := (le_unitExpenditureUtility_iff hprice hepos ⟨p, hp⟩ hy.1).mp hyval
    let z : Bundle L := t⁻¹ • y
    have hzscale : t • z = y := by
      simp only [z, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    have hycost (q : Bundle L) : t * dot q z = dot q y := by
      calc
        t * dot q z = dot q (t • z) := by simp only [dot, dotProduct_smul, smul_eq_mul]
        _ = dot q y := by rw [hzscale]
    have hzsupport : ∀ q ∈ P, e q ≤ dot q z := by
      intro q hq
      exact (mul_le_mul_iff_of_pos_left ht).mp ((hsupport q hq).trans_eq (hycost q).symm)
    have hzbudget : dot p z ≤ e p :=
      (mul_le_mul_iff_of_pos_left ht).mp ((hycost p).trans_le (hy.2.trans_eq hte.symm))
    exact ⟨z, ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr ht.le) (hy.1 i), hzsupport,
      le_antisymm hzbudget (hzsupport p hp)⟩, hzscale⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(hscaled hz).1, fun y hy ↦ (hupper hy).trans (hscaled hz).2⟩

/-- A differentiable cost support at an interior price identifies the bundle. -/
theorem eq_of_unitExpenditure_gradient {P : Set (Bundle L)} (ho : IsOpen P)
    {p : Bundle L} (hp : p ∈ P) {e : Bundle L → ℝ} {x y : Bundle L}
    (he : HasFDerivAt e (bundleCost x) p)
    (hs : ∀ q ∈ P, e q ≤ dot q y) (hw : dot p y = e p) : y = x := by
  have hmin : IsLocalMin (fun q ↦ bundleCost y q - e q) p := by
    filter_upwards [ho.mem_nhds hp] with q hq
    simp only [bundleCost_apply]
    rw [hw, sub_self]
    exact sub_nonneg.mpr (hs q hq)
  apply bundleCost_injective
  exact sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero ((bundleCost y).hasFDerivAt.sub he))

/-- At an interior price, a supporting Hicksian bundle that represents the price derivative
identifies the unique positive-income utility maximizer. -/
theorem maximizers_unitExpenditureUtility_of_hicksian_at
    {P : Set (Bundle L)} {e : Bundle L → ℝ} (ho : IsOpen P)
    (hprice : ∀ q ∈ P, Nonnegative q) (hepos : ∀ q ∈ P, 0 < e q)
    {p h : Bundle L} (hp : p ∈ P) (he : HasFDerivAt e (bundleCost h) p)
    (hs : h ∈ unitExpenditureSupports P e p) {m : ℝ} (hm : 0 < m) :
    Choice.maximizers (Preferences.Preference.ofUtility (unitExpenditureUtility P e))
      (nonnegativeBudget p m) = {(m / e p) • h} := by
  have hsingleton : unitExpenditureSupports P e p = {h} := by
    ext y
    constructor
    · intro hy
      exact Set.mem_singleton_iff.mpr (eq_of_unitExpenditure_gradient ho hp he hy.2.1 hy.2.2)
    · rintro rfl
      exact hs
  rw [maximizers_unitExpenditureUtility_eq_image_supports hprice hepos hp ⟨h, hs⟩ hm,
    hsingleton, Set.image_singleton]

/-- A supplied unit-expenditure function and its supporting gradient construct a
utility with exactly the prescribed positive-income demand on nonnegative budgets.
The gradient and support premises concern expenditure, not derivatives of demand. -/
theorem maximizers_unitExpenditureUtility
    {P : Set (Bundle L)} {e : Bundle L → ℝ} {b : Bundle L → Bundle L}
    (ho : IsOpen P) (hprice : ∀ p ∈ P, ∀ i, 0 < p i)
    (hepos : ∀ p ∈ P, 0 < e p)
    (he : ∀ p ∈ P, HasFDerivAt e (bundleCost (e p • b p)) p)
    (hs : ∀ p ∈ P, ∀ q ∈ P, e q ≤ e p * dot q (b p))
    (hw : ∀ p ∈ P, dot p (b p) = 1)
    (hn : ∀ p ∈ P, Nonnegative (b p)) (p : P) (m : ℝ) (hm : 0 < m) :
    Choice.maximizers (Preferences.Preference.ofUtility (unitExpenditureUtility P e))
      {y | Nonnegative y ∧ dot p y ≤ m} = {m • b p} := by
  have hep := hepos p p.property
  have hsupport : e p • b p ∈ unitExpenditureSupports P e p := by
    refine ⟨fun i ↦ mul_nonneg hep.le (hn p p.property i), ?_, ?_⟩
    · intro q hq
      simpa only [dot, dotProduct_smul, smul_eq_mul] using hs p p.property q hq
    · simp only [dot, dotProduct_smul, smul_eq_mul]
      change e p * dot p (b p) = e p
      rw [hw p p.property, mul_one]
  simpa only [nonnegativeBudget, smul_smul, div_mul_cancel₀ m hep.ne'] using
    maximizers_unitExpenditureUtility_of_hicksian_at ho (fun q hq i ↦ (hprice q hq i).le)
      hepos p.property (he p p.property) hsupport hm

/-- Existential form of the canonical unit-expenditure utility theorem. -/
theorem exists_utility_unique_bundle_demand_of_unitExpenditure
    {P : Set (Bundle L)} {e : Bundle L → ℝ} {b : Bundle L → Bundle L}
    (ho : IsOpen P) (hprice : ∀ p ∈ P, ∀ i, 0 < p i)
    (hepos : ∀ p ∈ P, 0 < e p)
    (he : ∀ p ∈ P, HasFDerivAt e (bundleCost (e p • b p)) p)
    (hs : ∀ p ∈ P, ∀ q ∈ P, e q ≤ e p * dot q (b p))
    (hw : ∀ p ∈ P, dot p (b p) = 1)
    (hn : ∀ p ∈ P, Nonnegative (b p)) :
    ∃ U : Utility L, ∀ (p : P) (m : ℝ), 0 < m →
      Choice.maximizers (Preferences.Preference.ofUtility U)
        {y | Nonnegative y ∧ dot p y ≤ m} = {m • b p} :=
  ⟨unitExpenditureUtility P e, maximizers_unitExpenditureUtility ho hprice hepos he hs hw hn⟩

/-- Supplied Hicksian unit demand gives the same canonical choice theorem after
normalization by unit expenditure. Only expenditure is differentiated. -/
theorem maximizers_unitExpenditureUtility_of_hicksian
    {P : Set (Bundle L)} {e : Bundle L → ℝ} {h : Bundle L → Bundle L}
    (ho : IsOpen P) (hprice : ∀ p ∈ P, ∀ i, 0 < p i)
    (hepos : ∀ p ∈ P, 0 < e p)
    (he : ∀ p ∈ P, HasFDerivAt e (bundleCost (h p)) p)
    (hs : ∀ p ∈ P, ∀ q ∈ P, e q ≤ dot q (h p))
    (hw : ∀ p ∈ P, dot p (h p) = e p)
    (hn : ∀ p ∈ P, Nonnegative (h p)) (p : P) (m : ℝ) (hm : 0 < m) :
    Choice.maximizers (Preferences.Preference.ofUtility (unitExpenditureUtility P e))
      {y | Nonnegative y ∧ dot p y ≤ m} = {(m / e p) • h p} :=
  maximizers_unitExpenditureUtility_of_hicksian_at ho (fun q hq i ↦ (hprice q hq i).le)
    hepos p.property (he p p.property) ⟨hn p p.property, hs p p.property, hw p p.property⟩ hm

end MathEconLib.RevealedPreference
