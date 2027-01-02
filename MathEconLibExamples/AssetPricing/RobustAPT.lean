/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.FactorPremia
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Robust factor pricing under loading uncertainty

A premium vector is chosen before the loading scenario is known. The objective is the
worst ℓ² error across scenarios, with the same expected excess returns throughout.
The dual tests finite collections of scenario-labelled positions. These are mathematical
certificates. Only a single position neutral in every scenario is used for arbitrage.

See El Ghaoui and Lebret (1997), *Robust Solutions to Least-Squares Problems with
Uncertain Data*, for the robust least-squares objective, and Huberman (1982),
*A Simple Approach to Arbitrage Pricing Theory*, for approximate factor pricing.
-/

@[expose] public section

namespace MathEconLibExamples.RobustAPT

open FactorPremia Filter Topology

variable {S K : Type*} [Fintype K] (μ : ℕ → ℝ) (β : S → ℕ → K → ℝ)

/-- A uniform bound on the ℓ² error, with a common premium vector. -/
def Fits (q : K → ℝ) (R : ℝ) : Prop :=
  ∀ s, Summable (fun i ↦ error μ (β s) q i ^ 2) ∧
    (∑' i, error μ (β s) q i ^ 2) ≤ R ^ 2

/-- Finite signed combinations of positions labelled by scenarios. -/
abbrev Test (S : Type*) := (S × Position) →₀ ℝ

/-- Sum of absolute coefficients times the Euclidean sizes of the positions. -/
noncomputable def mass (x : Test S) : ℝ :=
  x.sum fun t a ↦ |a| * √(sizeSq t.2)

/-- Aggregate expected gain of a test. -/
noncomputable def value : Test S →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun t ↦ gain μ t.2

/-- Aggregate loading of a test on one factor. -/
noncomputable def exposure (k : K) : Test S →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun t ↦ gain (fun i ↦ β t.1 i k) t.2

/-- Cancellation may involve different scenarios. -/
def Balanced (x : Test S) : Prop := ∀ k, exposure β k x = 0

private lemma mass_nonneg (x : Test S) : 0 ≤ mass x :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

private lemma mass_scale (c : ℝ) (x : Test S) :
    mass (c • x) = |c| * mass x := by
  unfold mass
  rw [Finsupp.sum_smul_index (by simp)]
  simp only [Finsupp.sum, abs_mul, mul_assoc, Finset.mul_sum]

private lemma mass_add (x y : Test S) : mass (x + y) ≤ mass x + mass y := by
  classical
  unfold mass
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_add _ (by simp),
    x.sum_of_support_subset (Finset.subset_union_left (s₂ := y.support)) _ (by simp),
    y.sum_of_support_subset (Finset.subset_union_right (s₁ := x.support)) _ (by simp),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [Finsupp.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.sqrt_nonneg _)

private lemma scalar_fit (a : ℕ → ℝ) {R : ℝ} (hr : 0 ≤ R) :
    (Summable (fun i ↦ a i ^ 2) ∧ (∑' i, a i ^ 2) ≤ R ^ 2) ↔
    ∀ w, |gain a w| ≤ R * √(sizeSq w) := by
  have h := premium_iff a (fun _ (k : Empty) ↦ k.elim) (sq_nonneg R)
  simp only [Neutral, error, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
    IsEmpty.forall_iff, true_implies, exists_const] at h
  rw [h]
  refine forall_congr' fun w ↦ ?_
  have hw : 0 ≤ sizeSq w := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg hr (Real.sqrt_nonneg _)),
    sq_abs, mul_pow, Real.sq_sqrt hw]

private lemma spread (q : K → ℝ) (t : S × Position) :
    gain (error μ (β t.1) q) t.2 =
      gain μ t.2 - ∑ k, q k * gain (fun i ↦ β t.1 i k) t.2 := by
  simp only [gain, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, error, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

private lemma test_eval (q : K → ℝ) (t : S × Position) (c : ℝ) :
    (value (S := S) μ - ∑ k, q k • exposure β k) (Finsupp.single t c) =
      c * gain (error μ (β t.1) q) t.2 := by
  simp only [spread μ β q t, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    value, exposure, Finsupp.linearCombination_single, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

private theorem test_bound {R : ℝ} (hr : 0 ≤ R) {q : K → ℝ} (hq : Fits μ β q R)
    (x : Test S) (hx : Balanced β x) : value μ x ≤ R * mass x := by
  let g := value (S := S) μ - ∑ k, q k • exposure β k
  have he : g x = value μ x := by
    unfold Balanced at hx
    simp only [g, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, hx,
      smul_zero, Finset.sum_const_zero, sub_zero]
  rw [← he]
  calc
    g x = ∑ t ∈ x.support, g (Finsupp.single t (x t)) := by
      rw [← map_sum]
      exact congrArg g x.sum_single.symm
    _ ≤ R * mass x := by
      rw [mass, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      dsimp only [g]
      rw [test_eval, mul_left_comm R]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((scalar_fit _ hr).mp (hq t.1) t.2) (abs_nonneg _)

/-- Robust pricing duality for arbitrary scenario sets. All finite balanced tests
pass at radius R exactly when one premium vector fits every scenario at R. -/
theorem fits_iff {R : ℝ} (hr : 0 ≤ R) :
    (∃ q, Fits μ β q R) ↔ ∀ x, Balanced β x → value μ x ≤ R * mass x := by
  constructor
  · rintro ⟨q, hq⟩
    exact test_bound μ β hr hq
  intro h
  let N := ⨅ k, LinearMap.ker (exposure β k)
  have hn (x : Test S) : x ∈ N ↔ Balanced β x := by
    simp only [N, Submodule.mem_iInf, LinearMap.mem_ker, Balanced]
  obtain ⟨g, he, hb⟩ := exists_extension_of_le_sublinear ((value μ).toPMap N)
    (fun x ↦ R * mass x) (by
      intro c hc x
      rw [mass_scale, abs_of_pos hc, mul_left_comm]) (by
      intro x y
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (mass_add x y) hr)
    (fun x ↦ h x ((hn x).mp x.property))
  have hk : ⨅ k, LinearMap.ker (exposure β k) ≤ LinearMap.ker (value μ - g) := by
    intro x hx
    have hh : g x = value μ x := he ⟨x, hx⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, hh, sub_self]
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker hk)
  refine ⟨q, fun s ↦ (scalar_fit _ hr).mpr ?_⟩
  intro w
  have ht (c : ℝ) : c * gain (error μ (β s) q) w ≤ R * (|c| * √(sizeSq w)) := by
    have hg : g = value (S := S) μ - ∑ k, q k • exposure β k := by rw [hq, sub_sub_cancel]
    have hh := hb (Finsupp.single (s, w) c)
    rw [hg, test_eval, mass, Finsupp.sum_single_index (by simp)] at hh
    exact hh
  have hp := ht 1
  have hm := ht (-1)
  simp only [abs_neg, abs_one, one_mul, neg_mul] at hp hm
  exact abs_le.mpr ⟨neg_le.mp hm, hp⟩

/-- Infeasibility has a finite witness even with infinitely many assets and models. -/
theorem certificate {R : ℝ} (hr : 0 ≤ R) :
    (¬ ∃ q, Fits μ β q R) ↔ ∃ x, Balanced β x ∧ R * mass x < value μ x := by
  rw [fits_iff μ β hr]
  push Not
  rfl

/-- The optimal common radius is attained whenever a finite radius is feasible.
Every smaller nonnegative radius admits a finite separating test. There need
not be a scenario realizing the worst error. -/
theorem minimax (hf : ∃ R, 0 ≤ R ∧ ∃ q, Fits μ β q R) :
    ∃ R, 0 ≤ R ∧ (∃ q, Fits μ β q R) ∧
      (∀ r, 0 ≤ r → (∃ q, Fits μ β q r) → R ≤ r) ∧
      ∀ r, 0 ≤ r → r < R → ∃ x, Balanced β x ∧ r * mass x < value μ x := by
  let D : Set ℝ := {r | 0 ≤ r ∧ ∃ q, Fits μ β q r}
  have hd : D.Nonempty := hf
  have hl : 0 ∈ lowerBounds D := fun _ h ↦ h.1
  have hi := le_csInf hd hl
  have hmin : ∀ r, 0 ≤ r → (∃ q, Fits μ β q r) → sInf D ≤ r :=
    fun _ hr hq ↦ csInf_le ⟨0, hl⟩ ⟨hr, hq⟩
  refine ⟨sInf D, hi, (fits_iff μ β hi).mpr ?_, hmin, ?_⟩
  · intro x hx
    have ht (r : ℝ) (h : r ∈ D) := (fits_iff μ β h.1).mp h.2 x hx
    rcases (mass_nonneg x).eq_or_lt with hz | hz
    · obtain ⟨r, hr⟩ := hd
      simpa only [← hz, mul_zero] using ht r hr
    exact (div_le_iff₀ hz).mp (le_csInf hd fun r h ↦ (div_le_iff₀ hz).mpr (ht r h))
  · intro r hr hlt
    exact (certificate μ β hr).mp fun h ↦ hlt.not_ge (hmin r hr h)

/-- Combined exposures constrain a single physical portfolio in every model.
The coefficients in this auxiliary span may vary by scenario. -/
def combined (i : ℕ) (j : S × K) : ℝ := β j.1 i j.2

variable [Fintype S]

/-- Failure of square-summable pricing even in the combined span forces a
single sequence of unit-mean, simultaneously neutral excess trades. Their
squared position sizes tend to zero. -/
theorem common_trades
    (h : ¬ ∃ q, Summable fun i ↦ error μ (combined β) q i ^ 2) :
    ∃ w : ℕ → Position, (∀ n s, Neutral (β s) (w n)) ∧ (∀ n, gain μ (w n) = 1) ∧
      Tendsto (fun n ↦ sizeSq (w n)) atTop (𝓝 0) := by
  have hn : ¬ NoAsymptoticArbitrage μ (combined β) sizeSq := by
    intro ha
    exact h (exists_premium μ (combined β) sizeSq zero_le_one
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ by simp) ha)
  unfold NoAsymptoticArbitrage at hn
  obtain ⟨w, hw, hg, ht⟩ := not_not.mp hn
  exact ⟨w, fun n s k ↦ hw n (s, k), hg, ht⟩

/-- A uniform neutral variance cap upgrades the trades to mean–variance
asymptotic arbitrage with one common vanishing risk bound. -/
theorem robust_arbitrage (risk : S → Position → ℝ) {B : ℝ}
    (hr : ∀ s w, 0 ≤ risk s w)
    (hc : ∀ s w, Neutral (β s) w → risk s w ≤ B * sizeSq w)
    (h : ¬ ∃ q, Summable fun i ↦ error μ (combined β) q i ^ 2) :
    ∃ w : ℕ → Position, (∀ n s, Neutral (β s) (w n)) ∧ (∀ n, gain μ (w n) = 1) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s, |risk s (w n)| < ε := by
  obtain ⟨w, hw, hg, ht⟩ := common_trades μ β h
  refine ⟨w, hw, hg, fun ε hε ↦ ?_⟩
  have hb : Tendsto (fun n ↦ B * sizeSq (w n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul B
  exact (hb.eventually (gt_mem_nhds hε)).mono fun n hn s ↦ by
    rw [abs_of_nonneg (hr s _)]
    exact lt_of_le_of_lt (hc s _ (hw n s)) hn

end MathEconLibExamples.RobustAPT
