/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.EmpiricalProcess.SecondMoment
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Tightness from countably many linear tests

Summable weighted second moments control escape from compact simultaneous test balls.
Compactness of these balls is an explicit geometric premise.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace MathEconLib.Statistics.EmpiricalProcess

variable {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The simultaneous ball of a family of scalar continuous linear tests. -/
def testBall (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (R : ℝ) : Set E :=
  {x | ∀ i, ‖L i x‖ ≤ R * b i}

private lemma measure_norm_gt_le_second_moment {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → ℝ} (hY : Integrable (fun ω => ‖Y ω‖ ^ 2) μ)
    {a : ℝ} (ha : 0 < a) :
    μ {ω | a < ‖Y ω‖} ≤ ENNReal.ofReal ((∫ ω, ‖Y ω‖ ^ 2 ∂μ) / a ^ 2) := by
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2
  have hsub : {ω | a < ‖Y ω‖} ⊆ {ω | a ^ 2 ≤ ‖Y ω‖ ^ 2} := by
    intro ω hω
    dsimp at hω ⊢
    nlinarith [norm_nonneg (Y ω)]
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun ω => sq_nonneg ‖Y ω‖)) hY (a ^ 2)
  apply (le_div_iff₀ (sq_pos_of_pos ha)).2
  exact (mul_le_mul_of_nonneg_right (measureReal_mono hsub) (sq_nonneg a)).trans
    (by simpa [mul_comm] using hm)

variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Countable ι]

/-- A uniform bound for escape from simultaneous linear-test balls. -/
theorem measure_compl_testBall_normalized_le
    (X : ℕ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hLp : MemLp (X 0) 2 μ) (hcenter : ∫ ω, X 0 ω ∂μ = 0)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (hsum : Summable (fun i => (∫ ω, ‖L i (X 0 ω)‖ ^ 2 ∂μ) / (b i) ^ 2))
    {R : ℝ} (hR : 0 < R) (n : ℕ) :
    μ.map (normalized X n) (testBall L b R)ᶜ ≤
      ENNReal.ofReal ((∑' i, (∫ ω, ‖L i (X 0 ω)‖ ^ 2 ∂μ) / (b i) ^ 2) / R ^ 2) := by
  have hclosed : IsClosed (testBall L b R) := by
    have he : testBall L b R = ⋂ i, {x | ‖L i x‖ ≤ R * b i} := by
      ext x
      simp [testBall]
    rw [he]
    exact isClosed_iInter (fun i => isClosed_le (L i).continuous.norm continuous_const)
  rw [Measure.map_apply_of_aemeasurable
    (aemeasurable_normalized (fun i => (hident i).aemeasurable_fst) n)
    hclosed.measurableSet.compl]
  have hset : normalized X n ⁻¹' (testBall L b R)ᶜ =
      ⋃ i, {ω | R * b i < ‖L i (normalized X n ω)‖} := by
    ext ω
    simp [testBall, not_forall, not_le]
  rw [hset]
  have heq (i : ι) : (fun ω => L i (normalized X n ω)) =
      normalized (fun j => L i ∘ X j) n := by
    funext ω
    simp [normalized, map_smul, map_sum]
  have ht (i : ι) : μ {ω | R * b i < ‖L i (normalized X n ω)‖} ≤
      ENNReal.ofReal (((∫ ω, ‖L i (X 0 ω)‖ ^ 2 ∂μ) / (b i) ^ 2) / R ^ 2) := by
    have hLpL := (L i).comp_memLp' hLp
    have hidL := fun j => (hident j).comp (L i).continuous.measurable
    have hmeanL : ∫ ω, (L i ∘ X 0) ω ∂μ = 0 := by
      change (∫ ω, L i (X 0 ω) ∂μ) = 0
      rw [(L i).integral_comp_comm (hLp.integrable (by norm_num)), hcenter, map_zero]
    have hmom := integral_normalized_sq_le hLpL
      (hindep.comp (fun _ => L i) (fun _ => (L i).continuous.measurable)) hidL hmeanL n
    have hint := integrable_normalized_sq hLpL hidL n
    have hm := measure_norm_gt_le_second_moment hint (mul_pos hR (hb i))
    rw [← heq i] at hm hmom
    refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      (∫ ω, ‖L i (normalized X n ω)‖ ^ 2 ∂μ) / (R * b i) ^ 2
          ≤ (∫ ω, ‖L i (X 0 ω)‖ ^ 2 ∂μ) / (R * b i) ^ 2 :=
        div_le_div_of_nonneg_right hmom (sq_nonneg _)
      _ = _ := by rw [mul_pow]; ring
  refine (measure_iUnion_le _).trans ((tsum_le_tsum ht).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (hsum.div_const (R ^ 2)),
    tsum_div_const]

/-- Primitive iid moment conditions and compact countable-test balls imply tightness. -/
theorem tight_normalized_of_countable_tests
    (X : ℕ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hLp : MemLp (X 0) 2 μ) (hcenter : ∫ ω, X 0 ω ∂μ = 0)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (hcompact : ∀ R : ℝ, 0 < R → IsCompact (testBall L b R))
    (hsum : Summable (fun i => (∫ ω, ‖L i (X 0 ω)‖ ^ 2 ∂μ) / (b i) ^ 2)) :
    IsTightMeasureSet (Set.range (fun n => μ.map (normalized X n))) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hη' : 0 < (η : ℝ) := by exact_mod_cast hη
  let C : ℝ := ∑' i, (∫ ω, ‖L i (X 0 ω)‖ ^ 2 ∂μ) / (b i) ^ 2
  have hC : 0 ≤ C := tsum_nonneg (fun i => by positivity)
  let R : ℝ := C / η + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [div_nonneg hC hη'.le]
  have hbound : C / R ^ 2 ≤ η := by
    apply (div_le_iff₀ (sq_pos_of_pos hR)).2
    have heq : C = (R - 1) * η := by dsimp [R]; field_simp; ring
    nlinarith [sq_nonneg (R - 1)]
  refine ⟨testBall L b R, hcompact R hR, ?_⟩
  rintro ν ⟨n, rfl⟩
  refine (measure_compl_testBall_normalized_le X μ hLp hcenter hindep hident
    L b hb hsum hR n).trans ?_
  exact (ENNReal.ofReal_le_ofReal hbound).trans (by simpa using hηε.le)

end MathEconLib.Statistics.EmpiricalProcess
