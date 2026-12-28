/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.FiniteSpanning
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Probability.Martingale.Basic

import MathEconLib.ForMathlib.MeasureTheory.MartingalePerturbation
import MathEconLib.ForMathlib.MeasureTheory.PredictableGains
import MathEconLib.ForMathlib.MeasureTheory.SeparatingMoments
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.Sigma
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-!
# Martingale representation and uniqueness on arbitrary sample spaces

Fix a finite horizon and finitely many traded risks. In discrete time uniqueness of an
equivalent martingale probability forces every measurable real payoff to be attainable by
bounded predictable trading and deterministic cash. Conversely, trading strategies for
event indicators already imply uniqueness, even if the positions are unbounded. Since
uniqueness compares laws on the ambient σ-algebra, claims may use that whole σ-algebra.

With `d` traded risks over `T` periods, a measurable observation in a Hausdorff space
with measurable open sets has at most `(d + 1) ^ T` points in the support of its law
under uniqueness. For real claims this gives the essential boundedness needed to pass
from the intermediate result to arbitrary claims.

The proof derives finite spanning sets for the information available at each date. Once
the earlier signals have finite spanning sets, finitely many elementary trades test all
price increments up to the current date. A bounded error orthogonal to those trades and
cash would permit an equivalent change of law. Later increments impose no further
restriction on an error already observed. Uniqueness forces the error to vanish, so the
finite reconstruction theorem gives both the replicating trades and the next signals.
The last step applies to the ambient σ-algebra.

## References

Robert C. Dalang, Andrew Morton and Walter Willinger (1988),
[Equivalent Martingale Measures and No-Arbitrage in Stochastic Securities Market Models](
https://digitalassets.lib.berkeley.edu/sdtr/ucb/text/182.pdf#page=25), Corollary 3.5.
We relate uniqueness to replication of all measurable real claims. The corollary
formulates completeness for nonnegative claims and also gives a partition criterion.

Hans Föllmer and Alexander Schied (2004), [Stochastic Finance](https://doi.org/10.1515/9783110212075),
chapter 5. We prove the finite-horizon second fundamental theorem by induction on information
and a finite moment argument, without assuming a finite sample space.
-/

namespace MeasureTheory

open scoped InnerProductSpace
open Module

namespace Representation

variable {Ω F : Type*} {m0 : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {𝓕 : Filtration ℕ m0} {P : Measure Ω} {S : ℕ → Ω → F} {T : ℕ}

/-- Terminal cash flows of bounded predictable strategies, before identifying functions
almost everywhere. Bounds may depend on the trading date. -/
def attainable (𝓕 : Filtration ℕ m0) (S : ℕ → Ω → F) (T : ℕ) :
    Submodule ℝ (Ω → ℝ) where
  carrier := {y | ∃ (a : ℝ) (h : ℕ → Ω → F),
    (∀ t < T, StronglyMeasurable[𝓕 t] (h t) ∧ ∃ C : ℝ, ∀ ω, ‖h t ω‖ ≤ C) ∧
    ∀ ω, y ω = a + ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ}
  zero_mem' := by
    refine ⟨0, 0, fun t _ ↦ ⟨stronglyMeasurable_zero, 0, fun ω ↦ by simp⟩, ?_⟩
    simp
  add_mem' := by
    rintro x y ⟨a, h, hh, hx⟩ ⟨b, k, hk, hy⟩
    refine ⟨a + b, h + k, fun t ht ↦ ?_, fun ω ↦ ?_⟩
    · obtain ⟨hm, C, hC⟩ := hh t ht
      obtain ⟨km, D, hD⟩ := hk t ht
      exact ⟨hm.add km, C + D, fun ω ↦ (norm_add_le _ _).trans (add_le_add (hC ω) (hD ω))⟩
    · simp only [Pi.add_apply, hx, hy, inner_add_left, Finset.sum_add_distrib]
      exact add_add_add_comm ..
  smul_mem' := by
    rintro c x ⟨a, h, hh, hx⟩
    refine ⟨c * a, c • h, fun t ht ↦ ?_, fun ω ↦ ?_⟩
    · obtain ⟨hm, C, hC⟩ := hh t ht
      refine ⟨stronglyMeasurable_const.smul hm, ‖c‖ * C, fun ω ↦ ?_⟩
      simp only [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hC ω) (norm_nonneg _)
    · simp only [Pi.smul_apply, smul_eq_mul, hx, mul_add, Finset.mul_sum, real_inner_smul_left]

/-- A possibly redundant finite family spanning the bounded observables modulo null sets. -/
structure Signals (P : @Measure Ω m0) (m : MeasurableSpace Ω) where
  ι : Type
  [fin : Fintype ι]
  f : ι → Ω → ℝ
  good : ∀ i, StronglyMeasurable[m] (f i) ∧ ∃ C : ℝ, ∀ ω, ‖f i ω‖ ≤ C
  span : ∀ y : Ω → ℝ, StronglyMeasurable[m] y → (∃ C : ℝ, ∀ ω, ‖y ω‖ ≤ C) →
    ∃ a : ι → ℝ, y =ᵐ[P] fun ω ↦ ∑ i, a i * f i ω

attribute [local instance] Signals.fin

variable {n : ℕ} (G : ∀ s : Fin n, Signals P (𝓕 s))
    {J : Type} (b : Basis J ℝ F)

/-- One cash position and one trade per date, signal and coordinate. -/
abbrev Positions (J : Type) := Option (Σ s : Fin n, (G s).ι × J)

noncomputable def elementary (S : ℕ → Ω → F) : Positions G J → Ω → ℝ
  | none => fun _ ↦ 1
  | some ⟨s, i, j⟩ => fun ω ↦ (G s).f i ω * ⟪b j, S (s.val + 1) ω - S s ω⟫_ℝ

theorem elementary_mem (hn : n ≤ T) (u : Positions G J) :
    elementary G b S u ∈ attainable 𝓕 S T := by
  rcases u with _ | ⟨s, i, j⟩
  · refine ⟨1, 0, fun t _ ↦ ⟨stronglyMeasurable_zero, 0, fun ω ↦ by simp⟩, ?_⟩
    simp [elementary]
  obtain ⟨hi, C, hC⟩ := (G s).good i
  let h (t : ℕ) (ω : Ω) := if t = s.val then (G s).f i ω • b j else 0
  refine ⟨0, h, fun t _ ↦ ?_, fun ω ↦ ?_⟩
  · by_cases ht : t = s.val
    · subst t
      refine ⟨?_, C * ‖b j‖, fun ω ↦ ?_⟩
      · simp only [h, ite_true]
        exact hi.smul (stronglyMeasurable_const (b := b j))
      · simp only [h, ite_true, norm_smul]
        exact mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _)
    · simp only [h, ht, ↓reduceIte]
      exact ⟨stronglyMeasurable_const, 0, fun ω ↦ by simp⟩
  · rw [Finset.sum_eq_single_of_mem s.val (Finset.mem_range.mpr (s.isLt.trans_le hn))]
    · simp [elementary, h, real_inner_smul_left]
    · intro t _ ht
      simp [h, ht]

variable [IsProbabilityMeasure P] [CompleteSpace F]

theorem integrable_elementary (hM : Martingale S 𝓕 P) (u : Positions G J) :
    Integrable (elementary G b S u) P := by
  rcases u with _ | ⟨s, i, j⟩
  · exact integrable_const _
  obtain ⟨hi, C, hC⟩ := (G s).good i
  have hΔ : Integrable (S (s.val + 1) - S s) P := (hM.integrable _).sub (hM.integrable _)
  exact (hΔ.const_inner (𝕜 := ℝ) (b j)).bdd_mul
    (hi.mono (𝓕.le s)).aestronglyMeasurable (ae_of_all _ hC)

omit [IsProbabilityMeasure P] [CompleteSpace F] in
theorem measurable_elementary {m : MeasurableSpace Ω} (hle : ∀ t < n, 𝓕 (t + 1) ≤ m)
    (hM : Martingale S 𝓕 P) (u : Positions G J) :
    StronglyMeasurable[m] (elementary G b S u) := by
  rcases u with _ | ⟨s, i, j⟩
  · exact stronglyMeasurable_const
  have hs := hle _ s.isLt
  have hs' := (𝓕.mono s.val.le_succ).trans hs
  exact ((G s).good i).1.mono hs' |>.mul
    (stronglyMeasurable_const.inner (((hM.1 _).mono hs).sub ((hM.1 _).mono hs')))

/-- Earlier increments are tested by elementary trades. Substitute the signal expansion
of the indicator, then check vector equality on a basis. -/
theorem earlier {z : Ω → ℝ} (hz : StronglyMeasurable z) (hb : ∃ C : ℝ, ∀ ω, ‖z ω‖ ≤ C)
    (hM : Martingale S 𝓕 P) (he : ∀ u, ∫ ω, z ω * elementary G b S u ω ∂P = 0)
    (s : Fin n) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    (∫ ω in A, z ω • (S (s.val + 1) ω - S s ω) ∂P) = 0 := by
  obtain ⟨C, hC⟩ := hb
  have hΔ : Integrable (S (s.val + 1) - S s) P := (hM.integrable _).sub (hM.integrable _)
  have hi := hΔ.bdd_smul C hz.aestronglyMeasurable (ae_of_all _ hC)
  obtain ⟨a, ha⟩ := (G s).span (A.indicator (fun _ ↦ 1)) (stronglyMeasurable_const.indicator hA)
    ⟨1, fun ω ↦ by by_cases h : ω ∈ A <;> simp [h]⟩
  apply InnerProductSpace.ext_inner_left_basis b
  intro j
  let g (i : (G s).ι) (ω : Ω) := z ω * elementary G b S (some ⟨s, i, j⟩) ω
  have hg (i) : Integrable (g i) P :=
    (integrable_elementary G b hM _).bdd_mul hz.aestronglyMeasurable (ae_of_all _ hC)
  change ⟪b j, ∫ ω in A, (z • (S (s.val + 1) - S s)) ω ∂P⟫_ℝ = _
  rw [inner_zero_right, ← integral_inner (𝕜 := ℝ) hi.integrableOn,
    ← integral_indicator (𝓕.le s _ hA)]
  have hsum : (∫ ω, ∑ i, a i * g i ω ∂P) = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ (hg i).const_mul (a i))]
    exact Finset.sum_eq_zero fun i _ ↦ (integral_const_mul _ _).trans
      (by rw [show (∫ ω, g i ω ∂P) = 0 from he _, mul_zero])
  refine Eq.trans (integral_congr_ae ?_) hsum
  filter_upwards [ha] with ω hω
  have haux : A.indicator (fun x ↦ ⟪b j, (z • (S (s.val + 1) - S s)) x⟫_ℝ) ω =
      A.indicator (fun _ ↦ (1 : ℝ)) ω * ⟪b j, (z • (S (s.val + 1) - S s)) ω⟫_ℝ := by
    by_cases h : ω ∈ A <;> simp [h]
  rw [haux, hω, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change a i * (G s).f i ω * ⟪b j, z ω • (S (s.val + 1) ω - S s ω)⟫_ℝ = _
  simp only [g, elementary, real_inner_smul_right]
  ring

include G b in
/-- If the bounded signals at every earlier date have finite spanning families, the
current observables have both a finite spanning family and a trading representation. -/
theorem span_step [Fintype J] (hM : Martingale S 𝓕 P)
    (hu : ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
      Martingale (fun n ↦ S (min n T)) 𝓕 Q → Q = P)
    (hn : n ≤ T) {m : MeasurableSpace Ω} (hm : m ≤ m0)
    (hle : ∀ t < n, 𝓕 (t + 1) ≤ m) (hge : ∀ t < T, n ≤ t → m ≤ 𝓕 t) :
    (∃ D : Signals P m, Fintype.card D.ι =
      (∑ s : Fin n, Fintype.card (G s).ι * Fintype.card J) + 1) ∧
      ∀ y : Ω → ℝ, StronglyMeasurable[m] y → (∃ C : ℝ, ∀ ω, ‖y ω‖ ≤ C) →
        ∃ X ∈ attainable 𝓕 S T, y =ᵐ[P] X := by
  classical
  let _ (s : Fin n) : Fintype (G s).ι := (G s).fin
  let _ : Fintype (Positions G J) := by unfold Positions; infer_instance
  have hsep (z : Ω → ℝ) (hz : StronglyMeasurable[m] z) (hb : ∃ C : ℝ, ∀ ω, ‖z ω‖ ≤ C)
      (he : ∀ i, ∫ ω, z ω * elementary G b S i ω ∂P = 0) : z =ᵐ[P] 0 := by
    apply hM.ae_eq_zero_of_unique_of_setIntegral_smul_sub_eq_zero hu (hz.mono hm) hb
    · simpa [elementary] using he none
    intro t ht A hA
    rcases lt_or_ge t n with h | h
    · exact earlier G b (hz.mono hm) hb hM he ⟨t, h⟩ A hA
    · exact hM.setIntegral_smul_sub_eq_zero (hz.mono (hge t ht h)) hb hA
  obtain ⟨Y, hY, hrep⟩ := exists_bounded_reconstruction_of_separating_integrals hm
    (elementary G b S) (measurable_elementary G b hle hM) (integrable_elementary G b hM) hsep
  constructor
  · let D : Signals P m :=
      { ι := Positions G J, f := Y, good := hY, span := fun y hy hb ↦ ⟨_, (hrep y hy hb).1⟩ }
    refine ⟨D, ?_⟩
    change Fintype.card (Positions G J) = _
    simp [Positions]
  · intro y hy hb
    let a (i : Positions G J) := ∫ ω, Y i ω * y ω ∂P
    refine ⟨∑ i, a i • elementary G b S i,
      (attainable 𝓕 S T).sum_mem (fun i _ ↦
        (attainable 𝓕 S T).smul_mem _ (elementary_mem G b hn i)), ?_⟩
    filter_upwards [(hrep y hy hb).2] with ω hω
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a] using hω

variable [FiniteDimensional ℝ F]


/-- The number of elementary positions up to date `k`, including cash. -/
theorem count_positions (d k : ℕ) :
    (∑ s : Fin k, (d + 1) ^ s.val * d) + 1 = (d + 1) ^ k := by
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i ↦ (d + 1) ^ i)]
  exact geom_sum_mul_add d k

/-- At the last step use the ambient σ-algebra. This also handles an empty horizon. -/
theorem span_all (hM : Martingale S 𝓕 P)
    (hu : ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
      Martingale (fun n ↦ S (min n T)) 𝓕 Q → Q = P) :
    (∃ D : Signals P m0, Fintype.card D.ι = (Module.finrank ℝ F + 1) ^ T) ∧
      ∀ y : Ω → ℝ, StronglyMeasurable y → (∃ C : ℝ, ∀ ω, ‖y ω‖ ≤ C) →
        ∃ X ∈ attainable 𝓕 S T, y =ᵐ[P] X := by
  classical
  let d := Module.finrank ℝ F
  have step (k : ℕ) (hk : k ≤ T) :
      ∃ D : Signals P (𝓕 k), Fintype.card D.ι = (d + 1) ^ k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      choose G hG using fun s : Fin k ↦ ih s.val s.isLt (s.isLt.le.trans hk)
      obtain ⟨D, hD⟩ := (span_step G (Module.finBasis ℝ F) hM hu hk (𝓕.le k)
        (fun _ ht ↦ 𝓕.mono ht) (fun _ _ hkt ↦ 𝓕.mono hkt)).1
      refine ⟨D, hD.trans ?_⟩
      simp_rw [hG, Fintype.card_fin]
      exact count_positions d k
  choose G hG using fun s : Fin T ↦ step s.val s.isLt.le
  obtain ⟨⟨D, hD⟩, hrep⟩ := span_step G (Module.finBasis ℝ F) hM hu le_rfl (m := m0) le_rfl
    (fun _ _ ↦ 𝓕.le _) (fun _ ht hT ↦ (ht.not_ge hT).elim)
  refine ⟨⟨D, hD.trans ?_⟩, hrep⟩
  simp_rw [hG, Fintype.card_fin]
  exact count_positions d T

end Representation

open Representation

attribute [local instance] Signals.fin

variable {Ω F : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {𝓕 : Filtration ℕ m} {P : Measure Ω} {S : ℕ → Ω → F} {T : ℕ}

section FiniteDimensional

variable [FiniteDimensional ℝ F]

/-- Transfer the two spanning conclusions to the reference law. -/
theorem span_reference (hu : ∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    Martingale (fun n ↦ S (min n T)) 𝓕 Q) :
    (∃ D : Signals P m, Fintype.card D.ι = (Module.finrank ℝ F + 1) ^ T) ∧
      ∀ y : Ω → ℝ, StronglyMeasurable y → (∃ C : ℝ, ∀ ω, ‖y ω‖ ≤ C) →
        ∃ X ∈ attainable 𝓕 S T, y =ᵐ[P] X := by
  obtain ⟨Q, ⟨hQ, hQP, hPQ, hM⟩, hU⟩ := hu
  have hU' (R : Measure Ω) (hR : IsProbabilityMeasure R) (hRQ : R ≪ Q) (hQR : Q ≪ R)
      (h : Martingale (fun n ↦ S (min (min n T) T)) 𝓕 R) : R = Q :=
    hU R ⟨hR, hRQ.trans hQP, hPQ.trans hQR, by simpa [min_assoc] using h⟩
  obtain ⟨⟨D, hD⟩, hrep⟩ := span_all hM (T := T) hU'
  constructor
  · let G : Signals P m :=
      { ι := D.ι, f := D.f, good := D.good
        span := fun y hy hb ↦ by
          obtain ⟨a, ha⟩ := D.span y hy hb
          exact ⟨a, hPQ.ae_eq ha⟩ }
    exact ⟨G, hD⟩
  intro y hy hb
  obtain ⟨X, ⟨a, h, hh, hx⟩, he⟩ := hrep y hy hb
  refine ⟨X, ⟨a, h, hh, fun ω ↦ ?_⟩, hPQ.ae_eq he⟩
  rw [hx]
  refine congrArg (a + ·) (Finset.sum_congr rfl fun t ht ↦ ?_)
  have hl := Finset.mem_range.mp ht
  simp only [min_eq_left hl.le, min_eq_left (Nat.succ_le_of_lt hl)]

/-- **Support bound for complete markets.** With `d` traded risks and `T` periods, a unique
equivalent martingale probability forces the law of every measurable observation in a
Hausdorff space with measurable open sets to have at most `(d + 1) ^ T` support points. -/
public theorem encard_support_map_le_of_existsUnique_equivalent_martingale
    (hu : ∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun n ↦ S (min n T)) 𝓕 Q)
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Y : Ω → E} (hY : Measurable Y) :
    (P.map Y).support.encard ≤ ↑((Module.finrank ℝ F + 1) ^ T) := by
  obtain ⟨D, hD⟩ := (span_reference hu).1
  rw [← hD]
  apply encard_support_map_le_of_indicator_mem_span_ae D.f _ hY
  intro A hA
  exact D.span _ (stronglyMeasurable_const.indicator hA)
    ⟨1, fun ω ↦ by by_cases h : ω ∈ A <;> simp [h]⟩

/-- **Representation from uniqueness.** Every measurable real claim, with no initial
bound or integrability hypothesis, can be replicated almost surely by deterministic cash
and predictable positions bounded at each date. -/
public theorem exists_replication_of_existsUnique_equivalent_martingale
    (hu : ∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun n ↦ S (min n T)) 𝓕 Q)
    {y : Ω → ℝ} (hy : Measurable y) :
    ∃ (a : ℝ) (h : ℕ → Ω → F),
      (∀ t < T, StronglyMeasurable[𝓕 t] (h t) ∧ ∃ C : ℝ, ∀ ω, ‖h t ω‖ ≤ C) ∧
      y =ᵐ[P] fun ω ↦ a + ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ := by
  let K := (P.map y).support
  have hK : K.Finite := Set.finite_of_encard_le_coe
    (encard_support_map_le_of_existsUnique_equivalent_martingale hu hy)
  obtain ⟨C, hC⟩ := (hK.image (fun x ↦ ‖x‖)).bddAbove
  let z := (y ⁻¹' K).indicator y
  have hz : StronglyMeasurable z :=
    hy.stronglyMeasurable.indicator (hy hK.measurableSet)
  have hb : ∀ ω, ‖z ω‖ ≤ max C 0 := by
    intro ω
    by_cases h : y ω ∈ K
    · rw [show z ω = y ω from Set.indicator_of_mem (s := y ⁻¹' K) h y]
      exact (hC (Set.mem_image_of_mem _ h)).trans (le_max_left _ _)
    · simp [z, h]
  obtain ⟨X, ⟨a, h, hh, hx⟩, he⟩ := (span_reference hu).2 z hz ⟨_, hb⟩
  have hmem : ∀ᵐ ω ∂P, y ω ∈ K := ae_of_ae_map hy.aemeasurable Measure.support_mem_ae
  refine ⟨a, h, hh, ?_⟩
  filter_upwards [hmem, he] with ω hω hze
  exact (Set.indicator_of_mem (s := y ⁻¹' K) hω y).symm.trans (hze.trans (hx ω))

end FiniteDimensional

/-- **Uniqueness from event claims.** To show uniqueness it suffices that every event
indicator is attainable. The positions need only be predictable. This direction does not
require finite-dimensional prices. -/
public theorem existsUnique_equivalent_martingale_of_indicator_replication [CompleteSpace F]
    (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun n ↦ S (min n T)) 𝓕 Q)
    (hr : ∀ A : Set Ω, MeasurableSet A → ∃ (a : ℝ) (h : ℕ → Ω → F),
      (∀ t < T, StronglyMeasurable[𝓕 t] (h t)) ∧
      A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun ω ↦ a +
        ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) :
    ∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun n ↦ S (min n T)) 𝓕 Q := by
  obtain ⟨Q, hQ, hQP, hPQ, hM⟩ := hex
  refine ⟨Q, ⟨hQ, hQP, hPQ, hM⟩, ?_⟩
  rintro R ⟨hR, hRP, _, hN⟩
  ext1 A hA
  obtain ⟨a, h, hh, he⟩ := hr A hA
  have h1 := hM.integral_eq_of_replication hh ((integrable_const _).indicator hA) (hQP.ae_eq he)
  have h2 := hN.integral_eq_of_replication hh ((integrable_const _).indicator hA) (hRP.ae_eq he)
  apply (measureReal_eq_measureReal_iff (measure_ne_top R A) (measure_ne_top Q A)).mp
  simpa [integral_indicator hA] using h2.trans h1.symm

/-- **Second fundamental theorem of asset pricing in discrete time.** Suppose an
equivalent martingale probability exists. It is unique exactly when every measurable
real claim can be replicated by deterministic cash and predictable trading. This is an
equivalence on the ambient σ-algebra, with positions held over `[t, t + 1]` chosen at `t`.
It includes zero trading periods, incomplete terminal information and null states. -/
public theorem existsUnique_equivalent_martingale_iff [FiniteDimensional ℝ F]
    (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun n ↦ S (min n T)) 𝓕 Q) :
    (∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun n ↦ S (min n T)) 𝓕 Q) ↔
    ∀ y : Ω → ℝ, Measurable y → ∃ (a : ℝ) (h : ℕ → Ω → F),
      (∀ t < T, StronglyMeasurable[𝓕 t] (h t)) ∧
      y =ᵐ[P] fun ω ↦ a + ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ := by
  constructor
  · intro hu y hy
    obtain ⟨a, h, hh, he⟩ := exists_replication_of_existsUnique_equivalent_martingale hu hy
    exact ⟨a, h, fun t ht ↦ (hh t ht).1, he⟩
  · intro hr
    exact existsUnique_equivalent_martingale_of_indicator_replication hex fun A hA ↦
      hr _ (measurable_const.indicator hA)

end MeasureTheory
