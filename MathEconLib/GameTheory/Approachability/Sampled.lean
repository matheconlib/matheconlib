/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.GameTheory.Approachability.Basic
public import MathEconLib.Probability.FinDist.HistoryVariance
public import MathEconLib.Probability.FinDist.ConditionalOn
import Mathlib.Tactic.FieldSimp

/-!
# Sampled Blackwell approachability

At round `n`, an opponent sees the first `n` learner draws and chooses a move.
The learner then draws from the mixture prescribed by the past opponent moves.
The finite history law allows arbitrary dependence on earlier draws.

The expected-distance and single-horizon probability bounds follow by applying
the mixed-payoff bound to the realized opponent path and bounding the second
moment of the sampling error. The radius is measured about a point of the target.
-/

@[expose] public noncomputable section

namespace MathEconLib.GameTheory.Approachability

open MathEconLib.Probability FinDist

variable {A B E : Type*} [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The opponent sees the prefix before choosing the next move. In particular,
at round zero the opponent has only the empty history. -/
abbrev AdaptiveOpponent (A B : Type*) := ∀ n, History A n → B

/-- The chronological opponent history associated to a learner prefix. -/
def opponentHistory (b : AdaptiveOpponent A B) : ∀ n, History A n → List B
  | 0, _ => []
  | n + 1, ha => (opponentHistory b n ha.1).concat (b n ha.1)

/-- The conditional law of a fresh learner draw at a realized prefix. -/
def samplingKernel (σ : LearnerStrategy A B) (b : AdaptiveOpponent A B) : History.Kernel A :=
  fun n h ↦ σ (opponentHistory b n h)

/-- The average of the first `T` sampled stage payoffs, with empty average zero. -/
def sampledAverage (g : A → B → E) (b : AdaptiveOpponent A B) (T : ℕ) (h : History A T) : E :=
  (T : ℝ)⁻¹ • History.cumulative (fun n h a ↦ g a (b n h)) T h

/-- The centered difference at a prefix, after the learner's next draw. -/
def samplingError (g : A → B → E) (σ : LearnerStrategy A B) (b : AdaptiveOpponent A B)
    (n : ℕ) (h : History A n) (a : A) : E :=
  g a (b n h) - (samplingKernel σ b n h).expect (g · (b n h))

/-- Conditional mean zero for a fresh draw. -/
theorem expect_samplingError (g : A → B → E) (σ : LearnerStrategy A B)
    (b : AdaptiveOpponent A B) (n : ℕ) (h : History A n) :
    (samplingKernel σ b n h).expect (samplingError g σ b n h) = 0 := by
  unfold samplingError
  rw [expect_sub _ (g · (b n h)) (fun _ ↦ (samplingKernel σ b n h).expect (g · (b n h))),
    expect_const, sub_self]

/-- The conditional second moment of the sampling error is bounded by the squared radius. -/
theorem expect_norm_samplingError_sq_le (g : A → B → E) (σ : LearnerStrategy A B)
    (b : AdaptiveOpponent A B) {z : E} {R : ℝ} (hr : ∀ a b, ‖g a b - z‖ ≤ R)
    (n : ℕ) (h : History A n) :
    (samplingKernel σ b n h).expect (fun a ↦ ‖samplingError g σ b n h a‖ ^ 2) ≤ R ^ 2 := by
  unfold samplingError
  rw [expect_norm_sub_expect_sq _ _ z]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  rw [← expect_const (samplingKernel σ b n h) (R ^ 2)]
  exact expect_mono _ _ _ fun a ↦ pow_le_pow_left₀ (norm_nonneg _) (hr a (b n h)) 2

private def mixedIncrement (g : A → B → E) (σ : LearnerStrategy A B)
    (b : AdaptiveOpponent A B) (n : ℕ) (h : History A n) (_ : A) : E :=
  (samplingKernel σ b n h).expect (g · (b n h))

private theorem cumulative_split (g : A → B → E) (σ : LearnerStrategy A B)
    (b : AdaptiveOpponent A B) (T : ℕ) (h : History A T) :
    History.cumulative (fun n h a ↦ g a (b n h)) T h =
      History.cumulative (mixedIncrement g σ b) T h +
      History.cumulative (samplingError g σ b) T h := by
  induction T with
  | zero => simp [History.cumulative]
  | succ n ih =>
    rw [History.cumulative, History.cumulative, History.cumulative, ih h.1]
    unfold mixedIncrement samplingError
    abel

private theorem cumulative_mixed_eq (g : A → B → E) (σ : LearnerStrategy A B)
    (b : AdaptiveOpponent A B) (s : ℕ → B) (T : ℕ) (h : History A T)
    (hs : opponentHistory b T h = List.ofFn fun i : Fin T ↦ s i) :
    History.cumulative (mixedIncrement g σ b) T h =
      ∑ t ∈ Finset.range T, (σ.play s t).expect (g · (s t)) := by
  induction T with
  | zero => simp [History.cumulative]
  | succ n ih =>
    rw [List.ofFn_succ'] at hs
    have hp := List.concat_inj.mp hs
    rw [History.cumulative, Finset.sum_range_succ, ih _ hp.1]
    simp only [mixedIncrement, samplingKernel, LearnerStrategy.play, hp.1, hp.2,
      Fin.val_last, Fin.val_castSucc]

omit [Fintype A] in
private theorem exists_path [Nonempty B] (b : AdaptiveOpponent A B)
    (T : ℕ) (h : History A T) :
    ∃ s : ℕ → B, opponentHistory b T h = List.ofFn fun i : Fin T ↦ s i := by
  induction T with
  | zero => exact ⟨fun _ ↦ Classical.arbitrary B, rfl⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih h.1
    refine ⟨Function.update s n (b n h.1), ?_⟩
    rw [opponentHistory, List.ofFn_succ', List.concat_inj]
    refine ⟨hs.trans (congrArg List.ofFn (funext fun i ↦ ?_)), ?_⟩
    · exact (Function.update_of_ne (Nat.ne_of_lt i.isLt) _ _).symm
    · simp

private theorem infDist_sampledAverage_le [Nonempty B] (g : A → B → E)
    (σ : LearnerStrategy A B) (b : AdaptiveOpponent A B) (S : Set E) {K : ℝ}
    (T : ℕ) (h : History A T)
    (hb : ∀ s : ℕ → B, Metric.infDist (average (fun t ↦ (σ.play s t).expect (g · (s t))) T) S ≤ K) :
    Metric.infDist (sampledAverage g b T h) S ≤
      K + (T : ℝ)⁻¹ * ‖History.cumulative (samplingError g σ b) T h‖ := by
  obtain ⟨s, hs⟩ := exists_path b T h
  have he : sampledAverage g b T h =
      average (fun t ↦ (σ.play s t).expect (g · (s t))) T +
        (T : ℝ)⁻¹ • History.cumulative (samplingError g σ b) T h := by
    rw [sampledAverage, cumulative_split g σ b, smul_add, cumulative_mixed_eq g σ b s T h hs]
    rfl
  refine Metric.infDist_le_infDist_add_dist.trans (add_le_add (hb s) ?_)
  rw [he, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (T : ℝ)⁻¹)]

private theorem sq_expect_le_expect_sq {H : Type*} [Fintype H] (d : FinDist H) (f : H → ℝ) :
    (d.expect f) ^ 2 ≤ d.expect (fun h ↦ f h ^ 2) := by
  have hn := d.expect_nonneg (fun h ↦ ‖f h - d.expect f‖ ^ 2) (fun _ ↦ sq_nonneg _)
  rw [expect_norm_sub_expect_sq _ _ 0] at hn
  simp only [sub_zero, Real.norm_eq_abs, sq_abs] at hn
  exact sub_nonneg.mp hn

open Classical in
private theorem probEvent_ge_one_sub_of_sq {H : Type*} [Fintype H] (d : FinDist H)
    (f : H → ℝ) {c δ : ℝ} (hc : 0 < c) (hf : d.expect (fun h ↦ f h ^ 2) ≤ δ * c ^ 2) :
    1 - δ ≤ d.probEvent {h | f h ≤ c} := by
  have hle : (1 - d.probEvent {h | f h ≤ c}) * c ^ 2 ≤ d.expect (fun h ↦ f h ^ 2) := by
    rw [probEvent_eq_sum_ite, ← d.sum_one, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    change (d h - (if f h ≤ c then d h else 0)) * c ^ 2 ≤ d h * f h ^ 2
    split_ifs with hp
    · simp only [sub_self, zero_mul]
      exact mul_nonneg (d.nonneg h) (sq_nonneg _)
    · rw [sub_zero]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hc.le (le_of_not_ge hp) 2) (d.nonneg h)
  have := le_of_mul_le_mul_right (hle.trans hf) (sq_pos_of_pos hc)
  linarith

open Classical in
/-- A responsive closed convex target admits a single causal strategy with expected
sampled-average distance at most `3R / √T` against every adaptive opponent.
At each positive horizon the distance is at most `(2 + 1 / √δ) R / √T`
with probability at least `1 - δ`, under the finite law of the first `T` draws. -/
theorem IsResponsive.exists_sampledAverage_bounds [Fintype B] [CompleteSpace E] [Nonempty B]
    {g : A → B → E} {S : Set E} (h : IsResponsive g S)
    (hclosed : IsClosed S) (hconvex : Convex ℝ S) {z : E} (hz : z ∈ S)
    {R : ℝ} (hr : ∀ a b, ‖g a b - z‖ ≤ R) :
    ∃ σ : LearnerStrategy A B, ∀ (b : AdaptiveOpponent A B) (T : ℕ), 0 < T →
      let d := History.law (samplingKernel σ b) T
      (d.expect (fun h ↦ Metric.infDist (sampledAverage g b T h) S) ≤ 3 * R / Real.sqrt T) ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          1 - δ ≤ d.probEvent {h |
            Metric.infDist (sampledAverage g b T h) S ≤
              (2 + 1 / Real.sqrt δ) * R / Real.sqrt T} := by
  obtain ⟨σ, hσ⟩ := h.exists_infDist_average_le hclosed hconvex hz hr
  refine ⟨σ, fun b T hT ↦ ?_⟩
  let d := History.law (samplingKernel σ b) T
  let f (h : History A T) := ‖History.cumulative (samplingError g σ b) T h‖
  obtain ⟨a, _⟩ := (σ []).exists_pmf_pos
  have hR : 0 ≤ R := (norm_nonneg _).trans (hr a (b 0 PUnit.unit))
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  have hsT := Real.sqrt_pos.2 hT'
  have hsq := Real.sq_sqrt hT'.le
  have hInv : (T : ℝ)⁻¹ = (Real.sqrt T)⁻¹ ^ 2 := by rw [inv_pow, hsq]
  have hm : d.expect (fun h ↦ f h ^ 2) ≤ (T : ℝ) * R ^ 2 :=
    History.expect_norm_cumulative_sq_le _ _ (expect_samplingError g σ b)
      (expect_norm_samplingError_sq_le g σ b hr) T
  have hd (h : History A T) : Metric.infDist (sampledAverage g b T h) S ≤
      2 * R / Real.sqrt T + (T : ℝ)⁻¹ * f h :=
    infDist_sampledAverage_le g σ b S T h (fun s ↦ hσ s T hT)
  have hn (h : History A T) : 0 ≤ f h := norm_nonneg _
  have he : d.expect f ≤ Real.sqrt T * R := by
    apply (sq_le_sq₀ (expect_nonneg _ _ hn) (by positivity)).mp
    rw [mul_pow, hsq]
    exact (sq_expect_le_expect_sq d f).trans hm
  constructor
  · change d.expect _ ≤ _
    refine (expect_mono _ _ _ hd).trans ?_
    rw [expect_const_add]
    change 2 * R / Real.sqrt T + d.expect ((T : ℝ)⁻¹ • f) ≤ _
    rw [expect_smul, smul_eq_mul]
    calc
      _ ≤ 2 * R / Real.sqrt T + (T : ℝ)⁻¹ * (Real.sqrt T * R) :=
        add_le_add_right (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hT'.le)) _
      _ = _ := by rw [hInv]; field_simp; ring
  · intro δ hδ _
    change 1 - δ ≤ d.probEvent _
    have hsδ := Real.sqrt_pos.2 hδ
    by_cases hzero : R = 0
    · have hz' (a : A) (v : B) : g a v = z := by
        simpa [hzero, norm_le_zero_iff, sub_eq_zero] using hr a v
      have hmzero (n : ℕ) (h : History A n) (a : A) : samplingError g σ b n h a = 0 := by
        simp [samplingError, hz', expect_const]
      have hfzero (n : ℕ) (h : History A n) :
          History.cumulative (samplingError g σ b) n h = 0 := by
        induction n with
        | zero => rfl
        | succ n ih => simp [History.cumulative, hmzero, ih]
      have hall (h : History A T) : Metric.infDist (sampledAverage g b T h) S ≤ 0 := by
        simpa [hzero, f, hfzero] using hd h
      rw [probEvent_eq_sum_ite]
      simp only [hzero, mul_zero, zero_div, Set.mem_ofPred_eq, hall, ite_true,
        ← pmf_eq_coe, sum_one]
      linarith
    · let c := Real.sqrt T * R / Real.sqrt δ
      have hc : 0 < c := by positivity
      have hcsq : δ * c ^ 2 = (T : ℝ) * R ^ 2 := by
        rw [show c = Real.sqrt T * R / Real.sqrt δ from rfl, div_pow, mul_pow, hsq,
          Real.sq_sqrt hδ.le]
        field_simp
      refine (probEvent_ge_one_sub_of_sq d f hc (hcsq ▸ hm)).trans (probEvent_mono d ?_)
      intro h hh
      refine (hd h).trans ?_
      change f h ≤ c at hh
      calc
        _ ≤ 2 * R / Real.sqrt T + (T : ℝ)⁻¹ * c :=
          add_le_add_right (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hT'.le)) _
        _ = _ := by dsimp [c]; rw [hInv]; field_simp

end MathEconLib.GameTheory.Approachability
