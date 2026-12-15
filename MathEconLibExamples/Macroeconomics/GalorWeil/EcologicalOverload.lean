/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EcologicalGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Eventual compute overload and finite viability failure

Above the activation threshold, positive relative-capability feedback
forces finite-time failure if net computing pressure eventually exceeds maximum
renewal by a fixed positive amount. A positive linear lower bound is one sufficient
condition. Baseline resource efficiency may
improve without bound. Its nonnegative residual cannot cancel compute pressure.
The economic interpretation ends at the first failure of household viability
or positive stock.
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology

private theorem activation_pos_after {T M : ℝ} (hT : 0 < T) (hM : T < M) :
    0 < activation T M := by
  have hMpos := hT.trans hM
  have hratio0 : 0 ≤ T / M := div_nonneg hT.le hMpos.le
  have hratio1 : T / M < 1 := (div_lt_one hMpos).mpr hM
  have hinner : 0 < 1 - (T / M) ^ 2 := by nlinarith
  rw [activation, ite_eq_right (not_le_of_gt hM)]
  exact sq_pos_of_pos hinner

private theorem activation_mono_after {T M₀ M : ℝ} (hT : 0 < T) (hinit : T < M₀)
    (hM : M₀ ≤ M) : activation T M₀ ≤ activation T M := by
  have hM₀pos := hT.trans hinit
  have hMpos := hM₀pos.trans_le hM
  have hratio : T / M ≤ T / M₀ := div_le_div_of_nonneg_left hT.le hM₀pos hM
  have hratio0 : 0 ≤ T / M := div_nonneg hT.le hMpos.le
  have hratio1 : T / M₀ < 1 := (div_lt_one hM₀pos).mpr hinit
  have hsq : (T / M) ^ 2 ≤ (T / M₀) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hratio)
      (show 0 ≤ T / M₀ + T / M by linarith)]
  have hinner : 0 ≤ 1 - (T / M₀) ^ 2 := by nlinarith
  have hprod := mul_nonneg (sub_nonneg.mpr hsq)
    (show 0 ≤ (1 - (T / M) ^ 2) + (1 - (T / M₀) ^ 2) by linarith)
  rw [activation, ite_eq_right (not_le_of_gt hinit), activation,
    ite_eq_right (not_le_of_gt (hinit.trans_le hM))]
  nlinarith

private theorem autonomous_initial_lower {T M₀ M A m : ℝ} (hT : 0 < T)
    (hinit : T < M₀) (hM : M₀ ≤ M) (hm : 0 ≤ m) (hrel : m ≤ M / A) :
    activation T M₀ * m ≤ autonomous T M A := by
  exact mul_le_mul (activation_mono_after hT hinit hM) hrel hm (activation_nonneg T M)

private theorem renewed_le_one {r R : ℝ} (_hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hR : 0 ≤ R) (hR1 : R ≤ 1) : R + renewal r R ≤ 1 := by
  have hfactor : 0 ≤ 1 - r * R := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr1) hR]
  have hprod := mul_nonneg (sub_nonneg.mpr hR1) hfactor
  dsimp [renewal]
  nlinarith

private theorem burden_ge_compute {p : Scenario} {v : World}
    (hd : 0 ≤ p.d) (hη : 0 ≤ p.η) (hL : 0 ≤ v.s.L) (hi : 0 ≤ flow p v) :
    p.compute (flow p v) ≤ burden p v := by
  have hbase : 0 ≤ p.d * v.s.L / (1 + p.η * flow p v) := by positivity
  change _ ≤ _ + _
  linarith

/-- Eventual compute pressure above maximum renewal defeats indefinite household-and-stock
viability. Every strictly positive initial activation share suffices; compute pressure
need not grow linearly or without bound. -/
theorem finite_failure_of_eventual_overload {P : Model} {p : Scenario} {w : World}
    (hP : P.Regular) (hr : 0 ≤ p.r) (hr1 : p.r ≤ 1)
    (hd : 0 ≤ p.d) (hη : 0 ≤ p.η) (hT : 0 < p.T) (hspeed : 0 < p.speed)
    (hcompute : ∀ I : ℝ, 0 ≤ I → 0 ≤ p.compute I)
    (hoverload : ∃ J ε : ℝ, 0 < ε ∧
      ∀ I : ℝ, J ≤ I → p.r / 4 + ε ≤ p.compute I)
    (hA : 0 < w.A) (hM : p.T < w.M) (_hR : 0 < w.R) (hR1 : w.R ≤ 1) :
    ∃ t, ¬(viable P (run P p w t).s ∧ 0 < (run P p w t).R) := by
  by_contra hnever
  have hall : ∀ t, viable P (run P p w t).s ∧ 0 < (run P p w t).R := by
    intro t
    by_contra ht
    exact hnever ⟨t, ht⟩
  let m : ℝ := w.M / w.A
  let c : ℝ := activation p.T w.M
  have hc : 0 < c := activation_pos_after hT hM
  let δ : ℝ := m * (p.speed * (c * m))
  have hMpos : 0 < w.M := by linarith
  have hm : 0 < m := div_pos hMpos hA
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hinv : ∀ t, 0 < (run P p w t).A ∧ w.M ≤ (run P p w t).M ∧
      m + (t : ℝ) * δ ≤ (run P p w t).M / (run P p w t).A ∧
      (run P p w t).R ≤ 1 := by
    intro t
    induction t with
    | zero =>
      simpa [run, m] using
        (show 0 < w.A ∧ w.M ≤ w.M ∧ w.M / w.A ≤ w.M / w.A ∧ w.R ≤ 1 from
          ⟨hA, le_rfl, le_rfl, hR1⟩)
    | succ t ih =>
      let v := run P p w t
      have hv : viable P v.s := (hall t).1
      have hvR : 0 < v.R := (hall t).2
      have hvA : 0 < v.A := ih.1
      have hvM : 0 < v.M := hMpos.trans_le ih.2.1
      have hq : m ≤ v.M / v.A := by
        have htδ : 0 ≤ (t : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
        exact le_trans (by linarith) ih.2.2.1
      have hi : 0 ≤ flow p v := autonomous_nonneg hvM.le hvA
      have hilo : c * m ≤ flow p v := autonomous_initial_lower hT hM ih.2.1 hm.le hq
      have hg : 1 ≤ gross P p v := by
        have hrate := rate_ge_flow p hP hv
        change 1 ≤ 1 + rate (engine P p v) v.s
        linarith
      have hgpos : 0 < gross P p v := lt_of_lt_of_le zero_lt_one hg
      have hmult : 1 ≤ 1 + p.speed * flow p v := by
        linarith [mul_nonneg hspeed.le hi]
      have hMstep : v.M ≤ (advance P p v).M := by
        change v.M ≤ gross P p v * v.M * (1 + p.speed * flow p v)
        calc
          v.M ≤ gross P p v * v.M := le_mul_of_one_le_left hvM.le hg
          _ ≤ gross P p v * v.M * (1 + p.speed * flow p v) :=
            le_mul_of_one_le_right (mul_nonneg hgpos.le hvM.le) hmult
      have hincrement : δ ≤ (v.M / v.A) * (p.speed * flow p v) := by
        exact mul_le_mul hq (mul_le_mul_of_nonneg_left hilo hspeed.le)
          (by positivity) (div_pos hvM hvA).le
      have hratio : m + ((t + 1 : ℕ) : ℝ) * δ ≤
          (advance P p v).M / (advance P p v).A := by
        rw [relative_next P p v hgpos, Nat.cast_add, Nat.cast_one]
        have hprev : m + (t : ℝ) * δ ≤ v.M / v.A := ih.2.2.1
        nlinarith
      have hburden : 0 ≤ burden p v :=
        (hcompute _ hi).trans (burden_ge_compute hd hη hv.2.2.2.1.le hi)
      have hstock : (advance P p v).R ≤ 1 := by
        change max 0 (v.R + renewal p.r v.R - burden p v) ≤ 1
        apply max_le (by norm_num)
        have hb := renewed_le_one hr hr1 hvR.le ih.2.2.2
        linarith
      rw [run_succ]
      exact ⟨mul_pos hgpos hvA, ih.2.1.trans hMstep, hratio, hstock⟩
  obtain ⟨J, ε, hε, hthreshold⟩ := hoverload
  have hcδ : 0 < c * δ := mul_pos hc hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (J / (c * δ))
  have hlarge : J < (N : ℝ) * (c * δ) := (div_lt_iff₀ hcδ).mp hN
  have heventual : ∀ t : ℕ, N ≤ t → p.r / 4 + ε ≤ burden p (run P p w t) := by
    intro t ht
    let v := run P p w t
    have hv : viable P v.s := (hall t).1
    have hvA : 0 < v.A := (hinv t).1
    have hvM : 0 < v.M := hMpos.trans_le (hinv t).2.1
    have hi : 0 ≤ flow p v := autonomous_nonneg hvM.le hvA
    have hlo : c * (v.M / v.A) ≤ flow p v :=
      autonomous_initial_lower hT hM (hinv t).2.1 (div_pos hvM hvA).le le_rfl
    have hratio : (t : ℝ) * δ ≤ v.M / v.A := by
      have hbound : m + (t : ℝ) * δ ≤ v.M / v.A := (hinv t).2.2.1
      linarith
    have ht' : (N : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
    have htime := mul_le_mul_of_nonneg_right ht' hcδ.le
    have hproduct := mul_le_mul_of_nonneg_left hratio hc.le
    have hflow : J ≤ flow p v := by nlinarith
    exact (hthreshold _ hflow).trans (burden_ge_compute hd hη hv.2.2.2.1.le hi)
  have hdrop : ∀ t : ℕ, N ≤ t →
      (run P p w (t + 1)).R ≤ (run P p w t).R - ε := by
    intro t ht
    let v := run P p w t
    have hb : p.r / 4 + ε ≤ burden p v := heventual t ht
    have hrenew : renewal p.r v.R ≤ p.r / 4 := by
      have hsquare := mul_nonneg hr (sq_nonneg (v.R - 1 / 2))
      unfold renewal
      nlinarith
    have hnext := (hall (t + 1)).2
    rw [run_succ] at hnext
    change 0 < max 0 (v.R + renewal p.r v.R - burden p v) at hnext
    have hraw : 0 < v.R + renewal p.r v.R - burden p v :=
      (lt_max_iff.mp hnext).resolve_left (lt_irrefl 0)
    rw [run_succ]
    change max 0 (v.R + renewal p.r v.R - burden p v) ≤ v.R - ε
    rw [max_eq_right hraw.le]
    linarith
  have hdepletion : ∀ k : ℕ,
      (run P p w (N + k)).R ≤ (run P p w N).R - (k : ℝ) * ε := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := hdrop (N + k) (Nat.le_add_right N k)
      simp only [Nat.cast_succ]
      rw [← Nat.add_assoc]
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((run P p w N).R / ε)
  have htime : (run P p w N).R < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
  have hbound := hdepletion K
  have hpositive := (hall (N + K)).2
  linarith

/-- A strictly positive linear compute lower bound implies eventual overload. -/
theorem finite_failure_of_compute_lower {P : Model} {p : Scenario} {w : World} {κ : ℝ}
    (hP : P.Regular) (hr : 0 ≤ p.r) (hr1 : p.r ≤ 1)
    (hd : 0 ≤ p.d) (hη : 0 ≤ p.η) (hT : 0 < p.T) (hspeed : 0 < p.speed)
    (hκ : 0 < κ) (hcompute : ∀ I : ℝ, 0 ≤ I → κ * I ≤ p.compute I)
    (hA : 0 < w.A) (hM : p.T < w.M) (_hR : 0 < w.R) (hR1 : w.R ≤ 1) :
    ∃ t, ¬(viable P (run P p w t).s ∧ 0 < (run P p w t).R) := by
  apply finite_failure_of_eventual_overload hP hr hr1 hd hη hT hspeed
    (fun I hI => (mul_nonneg hκ.le hI).trans (hcompute I hI)) ?_ hA hM _hR hR1
  refine ⟨(p.r / 4 + 1) / κ, 1, zero_lt_one, ?_⟩
  intro I hI
  have hJ : 0 < (p.r / 4 + 1) / κ := by positivity
  have hi : 0 ≤ I := (hJ.trans_le hI).le
  have hlower : p.r / 4 + 1 ≤ κ * I := by
    have hh := (div_le_iff₀ hκ).mp hI
    nlinarith
  exact hlower.trans (hcompute I hi)

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology
end
