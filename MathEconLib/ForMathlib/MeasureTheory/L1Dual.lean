/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Bounded representatives of continuous linear functionals on real L¹

On a probability space the real `L²` space embeds continuously in `L¹`. Represent the
restriction of the functional by an `L²` vector. Testing indicators bounds the vector
almost everywhere by the original operator norm. Simple-function induction extends
the representation from `L²` to `L¹`.
-/

open Filter Set
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

private noncomputable def asL1 : Lp ℝ 2 Q →L[ℝ] Lp ℝ 1 Q :=
  let L : Lp ℝ 2 Q →ₗ[ℝ] Lp ℝ 1 Q :=
    { toFun := fun f ↦ ⟨f.val, Lp.antitone (p := 1) (q := 2) (by norm_num) f.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  LinearMap.mkContinuous L 1 (by
    intro f
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)))

private lemma asL1_indicatorConst {s : Set Ω} (hs : MeasurableSet s) (hQ : Q s ≠ ∞) (c : ℝ) :
    asL1 (indicatorConstLp 2 hs hQ c) = indicatorConstLp 1 hs hQ c := rfl

private lemma bound_representative (F : Lp ℝ 1 Q →L[ℝ] ℝ) (Z : Lp ℝ 2 Q)
    (hZ : ∀ g : Lp ℝ 2 Q, F (asL1 g) = ⟪Z, g⟫_ℝ) :
    ∀ᵐ ω ∂Q, ‖Z ω‖ ≤ ‖F‖ := by
  have hb (s : Set Ω) (hs : MeasurableSet s) (hQ : Q s < ∞) :
      |∫ ω in s, Z ω ∂Q| ≤ ‖F‖ * Q.real s := by
    rw [← L2.inner_indicatorConstLp_one hs hQ.ne Z, real_inner_comm, ← hZ,
      asL1_indicatorConst, ← Real.norm_eq_abs]
    have h := F.le_opNorm (indicatorConstLp 1 hs hQ.ne (1 : ℝ))
    simpa [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top] using h
  have hi : Integrable (fun ω ↦ Z ω) Q :=
    memLp_one_iff_integrable.mp ((Lp.memLp Z).mono_exponent (by norm_num))
  have hu : Z ≤ᵐ[Q] (fun _ ↦ ‖F‖) := by
    refine ae_le_of_forall_setIntegral_le hi (integrable_const _) fun s hs hQ ↦ ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact (abs_le.mp (hb s hs hQ)).2
  have hl : (fun _ ↦ -‖F‖) ≤ᵐ[Q] Z := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _) hi fun s hs hQ ↦ ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm, neg_mul]
    exact (abs_le.mp (hb s hs hQ)).1
  filter_upwards [hu, hl] with ω hu' hl'
  exact abs_le.mpr ⟨hl', hu'⟩

/-- Every real continuous functional on `L¹` of a probability space is integration
against an essentially bounded real function. The pointwise bound is the original
operator norm. -/
public theorem Lp.exists_bounded_dual (F : Lp ℝ 1 Q →L[ℝ] ℝ) :
    ∃ z : Lp ℝ ∞ Q, (∀ᵐ ω ∂Q, ‖z ω‖ ≤ ‖F‖) ∧
      ∀ f : Lp ℝ 1 Q, F f = ∫ ω, z ω * f ω ∂Q := by
  obtain ⟨Z, he⟩ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 Q)).surjective (F.comp asL1)
  have hZ (g : Lp ℝ 2 Q) : F (asL1 g) = ⟪Z, g⟫_ℝ := by
    rw [← InnerProductSpace.toDual_apply_apply, he]
    rfl
  have hb := bound_representative F Z hZ
  have hm := memLp_top_of_bound (Lp.aestronglyMeasurable Z) ‖F‖ hb
  let z := hm.toLp (fun ω ↦ Z ω)
  have hz : z =ᵐ[Q] Z := hm.coeFn_toLp
  let G := (ContinuousLinearMap.mul ℝ ℝ).lpPairing Q ∞ 1 z
  have hG (g : Lp ℝ 1 Q) : G g = ∫ ω, z ω * g ω ∂Q :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral z g
  have h2 (g : Lp ℝ 2 Q) : F (asL1 g) = G (asL1 g) := by
    rw [hZ, L2.inner_def, hG]
    refine integral_congr_ae ?_
    filter_upwards [hz] with ω hω
    rw [hω]
    change g ω * Z ω = Z ω * g ω
    exact mul_comm _ _
  refine ⟨z, ?_, fun f ↦ ?_⟩
  · filter_upwards [hz, hb] with ω hω h
    rwa [hω]
  · rw [← hG]
    refine Lp.induction ENNReal.one_ne_top (fun g ↦ F g = G g) ?_ ?_ ?_ f
    · intro c s hs hQ
      rw [Lp.simpleFunc.coe_indicatorConst, ← asL1_indicatorConst]
      exact h2 _
    · intro f g hf hg _ he he'
      rw [map_add, map_add, he, he']
    · exact isClosed_eq F.continuous G.continuous

end MeasureTheory
