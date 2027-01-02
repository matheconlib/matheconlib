/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.RevealedPreference.Basic
public import MathEconLib.Choice.Maximizers
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Unit expenditure and unique commodity demand

The lower envelope of price-normalized costs constructs one utility on ordinary
finite commodity bundles. Positive unit expenditure, Euler's identity, global
support, and its price gradient imply unique choice on every positive-income
nonnegative budget. No derivative of the supplied demand is required.

On `normalizedPriceDomain`, prices are strictly positive and sum to one.
`eq_of_unitExpenditure_normalized` identifies two supporting bundles from contact
and differentiability along `uᵢ - p`. The normalized choice theorem applies this
lemma to obtain singleton Marshallian demand without an ambient-open price domain.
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
  ext i
  have hi := congrArg (fun f : Bundle L →L[ℝ] ℝ ↦ f (Pi.single i 1)) h
  simpa only [bundleCost_apply, dot, single_dotProduct, one_mul] using hi

/-- Utility as the lower envelope of expenditure-normalized commodity costs.
Only its values on nonnegative bundles are used in the choice theorem. -/
def unitExpenditureUtility (P : Set (Bundle L)) (e : Bundle L → ℝ) : Utility L :=
  fun y ↦ sInf ((fun q ↦ dot q y / e q) '' P)

private theorem normalizedCosts_bddBelow {P : Set (Bundle L)} {e : Bundle L → ℝ}
    (hprice : ∀ p ∈ P, ∀ i, 0 < p i) (hepos : ∀ p ∈ P, 0 < e p)
    {y : Bundle L} (hy : Nonnegative y) :
    BddBelow ((fun q ↦ dot q y / e q) '' P) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  apply div_nonneg _ (hepos q hq).le
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hprice q hq i).le (hy i)

/-- Normalized expenditure at any admissible price bounds constructed utility. -/
theorem unitExpenditureUtility_le {P : Set (Bundle L)} {e : Bundle L → ℝ}
    (hprice : ∀ p ∈ P, ∀ i, 0 < p i) (hepos : ∀ p ∈ P, 0 < e p)
    {p y : Bundle L} (hp : p ∈ P) (hy : Nonnegative y) :
    unitExpenditureUtility P e y ≤ dot p y / e p :=
  csInf_le (normalizedCosts_bddBelow hprice hepos hy) ⟨p, hp, rfl⟩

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

/-- Strictly positive prices normalized to sum to one. -/
def normalizedPriceDomain (L : ℕ) : Set (Bundle L) :=
  {p | (∀ i, 0 < p i) ∧ ∑ i, p i = 1}

/-- Each coordinate direction corrected by the current price stays in the
normalized domain for all sufficiently small positive and negative steps. -/
theorem eventually_mem_normalizedPriceDomain {p : Bundle L}
    (hp : p ∈ normalizedPriceDomain L) (i : Fin L) :
    ∀ᶠ t : ℝ in nhds 0, p + t • (Pi.single i 1 - p) ∈ normalizedPriceDomain L := by
  have hc : Continuous (fun t : ℝ ↦ p + t • (Pi.single i 1 - p)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ho : IsOpen {q : Bundle L | ∀ j, 0 < q j} := by
    simpa only [Set.ofPred_forall] using
      isOpen_iInter_of_finite (fun j : Fin L ↦ isOpen_lt continuous_const (continuous_apply j))
  have hpos := (hc.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
    (ho.mem_nhds (by simpa using hp.1))
  filter_upwards [hpos] with t ht
  refine ⟨ht, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [hp.2]

/-- Two unit cost supports at a normalized positive price coincide if expenditure
is differentiable along each simplex direction `uᵢ - p`. Only these one-dimensional
derivatives are required; the normalized price domain is not ambient-open. -/
theorem eq_of_unitExpenditure_normalized {p : Bundle L}
    (hp : p ∈ normalizedPriceDomain L) {e : Bundle L → ℝ} {x y : Bundle L}
    (he : ∀ i : Fin L, DifferentiableAt ℝ
      (fun t : ℝ ↦ e (p + t • (Pi.single i 1 - p))) 0)
    (hsx : ∀ q ∈ normalizedPriceDomain L, e q ≤ dot q x) (hwx : dot p x = e p)
    (hsy : ∀ q ∈ normalizedPriceDomain L, e q ≤ dot q y) (hwy : dot p y = e p) :
    y = x := by
  have slope (z : Bundle L) (hs : ∀ q ∈ normalizedPriceDomain L, e q ≤ dot q z)
      (hw : dot p z = e p) (i : Fin L) :
      dot (Pi.single i 1 - p) z =
        deriv (fun t : ℝ ↦ e (p + t • (Pi.single i 1 - p))) 0 := by
    have hmin : IsLocalMin
        (fun t : ℝ ↦ dot p z + t * dot (Pi.single i 1 - p) z -
          e (p + t • (Pi.single i 1 - p))) 0 := by
      filter_upwards [eventually_mem_normalizedPriceDomain hp i] with t ht
      simpa [hw, dot, add_dotProduct, smul_dotProduct] using
        sub_nonneg.mpr (hs _ ht)
    have hd := ((hasDerivAt_const (0 : ℝ) (dot p z)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (dot (Pi.single i 1 - p) z))).sub
        (he i).hasDerivAt
    have hz := hmin.hasDerivAt_eq_zero hd
    linarith
  ext i
  have hi := (slope y hsy hwy i).trans (slope x hsx hwx i).symm
  simp only [dot, sub_dotProduct, single_dotProduct, one_mul] at hi
  change y i - dot p y = x i - dot p x at hi
  rw [hwx, hwy] at hi
  linarith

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
  have hxnonneg : Nonnegative (m • b p) := fun i ↦ mul_nonneg hm.le (hn p p.property i)
  have hxcost : dot p (m • b p) = m := by
    simp only [dot, dotProduct_smul, smul_eq_mul]
    change m * dot p (b p) = m
    rw [hw p p.property, mul_one]
  have hxval : unitExpenditureUtility P e (m • b p) = m / e p := by
    apply le_antisymm
    · simpa only [hxcost] using unitExpenditureUtility_le hprice hepos p.property hxnonneg
    · apply le_csInf ((Set.nonempty_of_mem p.property).image _)
      rintro _ ⟨q, hq, rfl⟩
      rw [le_div_iff₀ (hepos q hq)]
      have h := mul_le_mul_of_nonneg_left (hs p p.property q hq) (div_nonneg hm.le hep.le)
      have hid : m / e p * (e p * dot q (b p)) = m * dot q (b p) := by
        field_simp
      simpa only [hid, dot, dotProduct_smul, smul_eq_mul] using h
  have hxmax : m • b p ∈ Choice.maximizers
      (Preferences.Preference.ofUtility (unitExpenditureUtility P e))
      {y | Nonnegative y ∧ dot p y ≤ m} := by
    refine ⟨⟨hxnonneg, hxcost.le⟩, ?_⟩
    intro y hy
    change unitExpenditureUtility P e y ≤ unitExpenditureUtility P e (m • b p)
    rw [hxval]
    exact (unitExpenditureUtility_le hprice hepos p.property hy.1).trans
      ((div_le_div_iff_of_pos_right hep).mpr hy.2)
  ext y
  constructor
  · intro hy
    have hyval : unitExpenditureUtility P e y = m / e p := by
      apply le_antisymm
      · rw [← hxval]
        exact hxmax.2 hy.1
      · rw [← hxval]
        exact hy.2 hxmax.1
    have hsupport : ∀ q ∈ P, (m / e p) * e q ≤ dot q y := by
      intro q hq
      apply (le_div_iff₀ (hepos q hq)).mp
      rw [← hyval]
      exact unitExpenditureUtility_le hprice hepos hq hy.1.1
    have hcost : dot p y = (m / e p) * e p := by
      have hid : m / e p * e p = m := div_mul_cancel₀ m (ne_of_gt hep)
      exact le_antisymm (hy.1.2.trans_eq hid.symm) (hsupport p p.property)
    have hderiv : HasFDerivAt (fun q ↦ (m / e p) * e q) (bundleCost (m • b p)) p := by
      have h := (he p p.property).const_mul (m / e p)
      have hid : (m / e p) • bundleCost (e p • b p) = bundleCost (m • b p) := by
        rw [← map_smul, smul_smul, div_mul_cancel₀ m (ne_of_gt hep)]
      simpa only [hid] using h
    exact eq_of_unitExpenditure_gradient ho p.property hderiv hsupport hcost
  · rintro rfl
    exact hxmax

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

/-- Directional differentiability on strictly positive normalized prices gives
singleton Marshallian demand at every positive income. Global support and contact
supply the directional slopes, so no ambient gradient is assumed. -/
theorem maximizers_unitExpenditureUtility_normalized
    {e : Bundle L → ℝ} {b : Bundle L → Bundle L}
    (hepos : ∀ p ∈ normalizedPriceDomain L, 0 < e p)
    (he : ∀ p ∈ normalizedPriceDomain L, ∀ i : Fin L, DifferentiableAt ℝ
      (fun t : ℝ ↦ e (p + t • (Pi.single i 1 - p))) 0)
    (hs : ∀ p ∈ normalizedPriceDomain L, ∀ q ∈ normalizedPriceDomain L,
      e q ≤ e p * dot q (b p))
    (hw : ∀ p ∈ normalizedPriceDomain L, dot p (b p) = 1)
    (hn : ∀ p ∈ normalizedPriceDomain L, Nonnegative (b p))
    (p : normalizedPriceDomain L) (m : ℝ) (hm : 0 < m) :
    Choice.maximizers
      (Preferences.Preference.ofUtility (unitExpenditureUtility (normalizedPriceDomain L) e))
      {y | Nonnegative y ∧ dot p y ≤ m} = {m • b p} := by
  have hep := hepos p p.property
  have hxnonneg : Nonnegative (m • b p) := fun i ↦ mul_nonneg hm.le (hn p p.property i)
  have hxcost : dot p (m • b p) = m := by
    simp only [dot, dotProduct_smul, smul_eq_mul]
    change m * dot p (b p) = m
    rw [hw p p.property, mul_one]
  have hxval : unitExpenditureUtility (normalizedPriceDomain L) e (m • b p) = m / e p := by
    apply le_antisymm
    · simpa only [hxcost] using unitExpenditureUtility_le
        (P := normalizedPriceDomain L) (fun _ hq ↦ hq.1) hepos p.property hxnonneg
    · apply le_csInf ((Set.nonempty_of_mem p.property).image _)
      rintro _ ⟨q, hq, rfl⟩
      rw [le_div_iff₀ (hepos q hq)]
      have h := mul_le_mul_of_nonneg_left (hs p p.property q hq) (div_nonneg hm.le hep.le)
      have hid : m / e p * (e p * dot q (b p)) = m * dot q (b p) := by
        field_simp
      simpa only [hid, dot, dotProduct_smul, smul_eq_mul] using h
  have hxmax : m • b p ∈ Choice.maximizers
      (Preferences.Preference.ofUtility (unitExpenditureUtility (normalizedPriceDomain L) e))
      {y | Nonnegative y ∧ dot p y ≤ m} := by
    refine ⟨⟨hxnonneg, hxcost.le⟩, ?_⟩
    intro y hy
    change unitExpenditureUtility (normalizedPriceDomain L) e y ≤
      unitExpenditureUtility (normalizedPriceDomain L) e (m • b p)
    rw [hxval]
    exact (unitExpenditureUtility_le (P := normalizedPriceDomain L)
      (fun _ hq ↦ hq.1) hepos p.property hy.1).trans
      ((div_le_div_iff_of_pos_right hep).mpr hy.2)
  ext y
  constructor
  · intro hy
    have hyval : unitExpenditureUtility (normalizedPriceDomain L) e y = m / e p := by
      apply le_antisymm
      · rw [← hxval]
        exact hxmax.2 hy.1
      · rw [← hxval]
        exact hy.2 hxmax.1
    have hsupport : ∀ q ∈ normalizedPriceDomain L, (m / e p) * e q ≤ dot q y := by
      intro q hq
      apply (le_div_iff₀ (hepos q hq)).mp
      rw [← hyval]
      exact unitExpenditureUtility_le (P := normalizedPriceDomain L)
        (fun _ hq ↦ hq.1) hepos hq hy.1.1
    have hcost : dot p y = (m / e p) * e p := by
      have hid : m / e p * e p = m := div_mul_cancel₀ m (ne_of_gt hep)
      exact le_antisymm (hy.1.2.trans_eq hid.symm) (hsupport p p.property)
    have hxsupport : ∀ q ∈ normalizedPriceDomain L, (m / e p) * e q ≤ dot q (m • b p) := by
      intro q hq
      have h := mul_le_mul_of_nonneg_left (hs p p.property q hq)
        (div_nonneg hm.le hep.le)
      have hid : m / e p * (e p * dot q (b p)) = m * dot q (b p) := by
        field_simp
      simpa only [hid, dot, dotProduct_smul, smul_eq_mul] using h
    apply eq_of_unitExpenditure_normalized p.property
      (fun i ↦ (he p p.property i).const_mul (m / e p)) hxsupport
      (hxcost.trans (div_mul_cancel₀ m (ne_of_gt hep)).symm) hsupport hcost
  · rintro rfl
    exact hxmax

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
      {y | Nonnegative y ∧ dot p y ≤ m} = {(m / e p) • h p} := by
  let b : Bundle L → Bundle L := fun q ↦ (e q)⁻¹ • h q
  have hnrm (q : Bundle L) (hq : q ∈ P) : e q • b q = h q := by
    simp only [b, smul_smul, mul_inv_cancel₀ (ne_of_gt (hepos q hq)), one_smul]
  have hder : ∀ q ∈ P, HasFDerivAt e (bundleCost (e q • b q)) q := by
    intro q hq
    rw [hnrm q hq]
    exact he q hq
  have hsup : ∀ q ∈ P, ∀ r ∈ P, e r ≤ e q * dot r (b q) := by
    intro q hq r hr
    have hid : e q * dot r (b q) = dot r (h q) := by
      simp only [b, dot, dotProduct_smul, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt (hepos q hq)), one_mul]
    rw [hid]
    exact hs q hq r hr
  have hwal : ∀ q ∈ P, dot q (b q) = 1 := by
    intro q hq
    simp only [b, dot, dotProduct_smul, smul_eq_mul]
    change (e q)⁻¹ * dot q (h q) = 1
    rw [hw q hq, inv_mul_cancel₀ (ne_of_gt (hepos q hq))]
  have hnn : ∀ q ∈ P, Nonnegative (b q) := by
    intro q hq i
    exact mul_nonneg (inv_nonneg.mpr (hepos q hq).le) (hn q hq i)
  simpa only [b, smul_smul, div_eq_mul_inv] using
    maximizers_unitExpenditureUtility ho hprice hepos hder hsup hwal hnn p m hm

end MathEconLib.RevealedPreference
