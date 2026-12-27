/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module


public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith

/-!
# Valuing attainable payoffs without bounds on trading positions

Trading at date `t` uses the information at `t` and earns the inner product of the
position with the next price increment. Suppose the discounted prices are a martingale.
If final wealth is integrable, its expectation equals the initial capital. Intermediate
wealth and individual positions are not assumed to be integrable.

The key step is local. Multiply the final wealth equation by a strictly positive
observable factor that makes the position bounded. Conditional expectation applies to
each term of the scaled equation. Cancelling the factor recovers the value one date
earlier and proves it integrable. Iterate backwards.

## References

Hans Föllmer and Alexander Schied (2004), [Stochastic Finance](https://doi.org/10.1515/9783110212075),
chapter 5, self-financing strategies. The bounded-position calculation adapts Raphael
Coelho (2026), [martingale transforms in formal-mathfin](https://github.com/formal-applied-math/formal-mathfin/blob/d7c8deb458c919c6bb7320b59455c94caaecd115/MathFin/Probability/Discrete/MartingaleTransform.lean).
-/

namespace MeasureTheory

open scoped InnerProductSpace

variable {Ω F : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {𝓕 : Filtration ℕ m} {P : Measure Ω} {S : ℕ → Ω → F}

/-- A bounded position chosen at date `s` earns an integrable gain from `s` to `t`
with zero conditional mean given the information at `s`. -/
public theorem Martingale.integrable_condExp_inner_sub_eq_zero [CompleteSpace F] [IsFiniteMeasure P]
    (hM : Martingale S 𝓕 P) {s t : ℕ} (hst : s ≤ t) {h : Ω → F}
    (hh : StronglyMeasurable[𝓕 s] h) {C : ℝ} (hb : ∀ ω, ‖h ω‖ ≤ C) :
    Integrable (fun ω ↦ ⟪h ω, S t ω - S s ω⟫_ℝ) P ∧
    P[fun ω ↦ ⟪h ω, S t ω - S s ω⟫_ℝ | 𝓕 s] =ᵐ[P] 0 := by
  have hint : Integrable (S t - S s) P := (hM.integrable _).sub (hM.integrable _)
  have hi : Integrable (fun ω ↦ ⟪h ω, (S t - S s) ω⟫_ℝ) P := by
    refine Integrable.mono' (hint.norm.const_mul C)
      (((hh.mono (𝓕.le s)).aestronglyMeasurable).inner hint.aestronglyMeasurable) ?_
    filter_upwards with ω
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb ω) (norm_nonneg _))
  have he : P[S t - S s | 𝓕 s] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hM.integrable t) (hM.integrable s) (𝓕 s),
      hM.condExp_ae_eq hst] with ω hs hω
    rw [hs, Pi.sub_apply, hω,
      condExp_of_stronglyMeasurable (𝓕.le s) (hM.1 s) (hM.integrable s), sub_self, Pi.zero_apply]
  refine ⟨hi, (condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hh hi hint).trans ?_⟩
  filter_upwards [he] with ω hω
  simp [hω]

variable [CompleteSpace F]

/-- If the wealth after the trade is integrable, its conditional expectation is the
wealth before the trade. The position and the earlier wealth may be unbounded. -/
public theorem Martingale.condExp_add_inner_sub [IsFiniteMeasure P]
    (hM : Martingale S 𝓕 P) {t : ℕ}
    {W : Ω → ℝ} {h : Ω → F} (hW : StronglyMeasurable[𝓕 t] W)
    (hh : StronglyMeasurable[𝓕 t] h)
    (hi : Integrable (fun ω ↦ W ω + ⟪h ω, S (t + 1) ω - S t ω⟫_ℝ) P) :
    P[fun ω ↦ W ω + ⟪h ω, S (t + 1) ω - S t ω⟫_ℝ | 𝓕 t] =ᵐ[P] W := by
  let a (ω : Ω) := (1 + ‖h ω‖)⁻¹
  have ha (ω) : 0 < a ω := by unfold a; positivity
  have hm : StronglyMeasurable[𝓕 t] a :=
    ((continuous_const.add continuous_norm).inv₀
      fun _ ↦ (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne').comp_stronglyMeasurable hh
  have hb (ω) : ‖a ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (ha ω)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg _))
  let V (ω) := W ω + ⟪h ω, S (t + 1) ω - S t ω⟫_ℝ
  let G (ω) := ⟪a ω • h ω, S (t + 1) ω - S t ω⟫_ℝ
  have hV : Integrable (a * V) P :=
    hi.bdd_mul (hm.mono (𝓕.le t)).aestronglyMeasurable (ae_of_all _ hb)
  have hbh (ω) : ‖a ω • h ω‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha ω)]
    exact (inv_mul_le_iff₀ (by positivity : 0 < 1 + ‖h ω‖)).mpr (by linarith)
  obtain ⟨hiG, heG⟩ := hM.integrable_condExp_inner_sub_eq_zero t.le_succ (hm.smul hh) hbh
  change Integrable G P at hiG
  have hdecomp : a * V = a * W + G := by
    ext ω
    simp [G, V, real_inner_smul_left, mul_add]
  have hpre : Integrable (a * W) P := by
    rw [hdecomp] at hV
    simpa only [add_sub_cancel_right] using hV.sub hiG
  have he : a * P[V | 𝓕 t] =ᵐ[P] a * W := by
    refine (condExp_mul_of_stronglyMeasurable_left hm hV hi).symm.trans ?_
    rw [hdecomp]
    refine (condExp_add hpre hiG (𝓕 t)).trans ?_
    rw [condExp_of_stronglyMeasurable (𝓕.le t) (hm.mul hW) hpre]
    filter_upwards [heG] with ω hω
    exact (congrArg (_ + ·) hω).trans (add_zero _)
  filter_upwards [he] with ω hω
  exact mul_left_cancel₀ (ha ω).ne' hω

variable [IsProbabilityMeasure P]

/-- **Valuation of attainable payoffs.** If terminal wealth is integrable under a
martingale probability, its expectation is the initial cash position. Only predictability
is required of the positions. -/
public theorem Martingale.integral_const_add_sum_inner_sub (hM : Martingale S 𝓕 P)
    {T : ℕ} {a : ℝ} {h : ℕ → Ω → F} (hh : ∀ t < T, StronglyMeasurable[𝓕 t] (h t))
    (hi : Integrable (fun ω ↦ a + ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) P) :
    (∫ ω, a + ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ ∂P) = a := by
  induction T with
  | zero => simp
  | succ n ih =>
    let W (ω) := a + ∑ t ∈ Finset.range n, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ
    have hw : StronglyMeasurable[𝓕 n] W := by
      refine stronglyMeasurable_const.add
        (Finset.stronglyMeasurable_fun_sum (Finset.range n) fun t ht ↦ ?_)
      have htn := Finset.mem_range.mp ht
      have hle := 𝓕.mono htn.le
      exact ((hh _ (htn.trans n.lt_succ_self)).mono hle).inner
        (((hM.1 (t + 1)).mono (𝓕.mono htn)).sub ((hM.1 t).mono hle))
    simp only [Finset.sum_range_succ, ← add_assoc] at hi ⊢
    have he := hM.condExp_add_inner_sub hw (hh n n.lt_succ_self) hi
    rw [← integral_condExp (𝓕.le n), integral_congr_ae he]
    exact ih (fun _ ht ↦ hh _ (ht.trans n.lt_succ_self)) (integrable_condExp.congr he)

/-- A replicated integrable claim has the same expected value under every equivalent
martingale probability that makes the claim integrable. Prices need only be a martingale
up to the trading horizon. -/
public theorem Martingale.integral_eq_of_replication {T : ℕ}
    (hM : Martingale (fun n ↦ S (min n T)) 𝓕 P) {a : ℝ} {h : ℕ → Ω → F} {y : Ω → ℝ}
    (hh : ∀ t < T, StronglyMeasurable[𝓕 t] (h t)) (hi : Integrable y P)
    (hy : y =ᵐ[P] fun ω ↦ a + ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) :
    ∫ ω, y ω ∂P = a := by
  have he : y =ᵐ[P] fun ω ↦ a + ∑ t ∈ Finset.range T,
      ⟪h t ω, S (min (t + 1) T) ω - S (min t T) ω⟫_ℝ := by
    filter_upwards [hy] with ω hω
    rw [hω]
    refine congrArg (a + ·) (Finset.sum_congr rfl fun t ht ↦ ?_)
    have hl := Finset.mem_range.mp ht
    rw [min_eq_left hl.le, min_eq_left (Nat.succ_le_of_lt hl)]
  rw [integral_congr_ae he]
  exact hM.integral_const_add_sum_inner_sub hh (hi.congr he)

end MeasureTheory
