/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.Cournot.Linear
public import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# When hidden cost heterogeneity cannot improve the fit of a Cournot model

Only total quantities are observed. Inverse demand has a common positive slope
parameter and a possibly different intercept at each date. The fixed comparator
faces the realized rival quantities, so the price changes under deviation.

Any history meeting a common external regret bound with arbitrary firm-specific,
time-invariant, convex nondecreasing costs can be replaced by an equal split
with a single nonnegative linear cost. The replacement preserves the totals and
the bound. It need not preserve individual payoffs.

To see why, ask each firm to produce a common fraction of its own historical mean.
Jensen's inequality makes its total cost weakly smaller. Dispersion of firm means
only increases the sum of the gains from these proportional cuts. Thus the equal
split passes every downward test. One common marginal cost then controls all
upward deviations without sacrificing the downward guarantee.

`exists_convex_cost_iff_cuts` gives a test using only observed totals and demand.
`exists_convex_cost_iff_linear` gives the equivalent equal-share representation.
The bound concerns the sum of gains over dates, with no truncation at zero.
-/

@[expose] public noncomputable section

namespace MathEconLib.Competition.Cournot

open Finset

variable {T : Type*} [Fintype T] {n : ℕ}

/-- Gains from fixed quantities under firm-specific total cost functions.
The existing zero-marginal-cost profit gives gross revenue. -/
def CostRegretLE (a : T → ℝ) (b : ℝ) (C : Fin n → ℝ → ℝ)
    (q : T → Fin n → ℝ) (ε : ℝ) : Prop :=
  ∀ (i : Fin n) (x : ℝ), 0 ≤ x →
    ∑ t, (profit (a t) b 0 i (Function.update (q t) i x) - C i x -
      (profit (a t) b 0 i (q t) - C i (q t i))) ≤ ε

namespace Pooling

private def gain (p z : T → ℝ) (b x : ℝ) : ℝ :=
  ∑ t, (x - z t) * (p t - b * x)

private theorem expand (p z : T → ℝ) (b x : ℝ) :
    gain p z b x = x * ∑ t, p t - (∑ t, z t * p t) -
      b * x * (Fintype.card T * x - ∑ t, z t) := by
  have e (t : T) : (x - z t) * (p t - b * x) =
      x * p t - z t * p t - b * x * (x - z t) := by ring
  simp only [gain, e, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]

omit [Fintype T] in
private theorem revenue {Q : T → ℝ} {q : T → Fin n → ℝ}
    (hq : ((∀ t i, 0 ≤ q t i) ∧ ∀ t, ∑ i, q t i = Q t))
    (a b k : ℝ) (i : Fin n) (x : ℝ) (t : T) :
    profit a b k i (Function.update (q t) i x) - profit a b k i (q t) =
      (x - q t i) * (a - b * Q t - k - b * x) := by
  have hs : (∑ j, Function.update (q t) i x j) = x + (Q t - q t i) := by
    rw [sum_update_of_mem (mem_univ i), ← hq.2 t, sdiff_singleton_eq_erase,
      ← sum_erase_add _ _ (mem_univ i), add_sub_cancel_right]
  simp only [profit, Function.update_self, hs, hq.2 t]
  ring

private theorem savings [Nonempty T] (z : T → ℝ) (hz : ∀ t, 0 ≤ z t) (C : ℝ → ℝ)
    (hc : ConvexOn ℝ (Set.Ici 0) C) (hm : MonotoneOn C (Set.Ici 0))
    (r : ℝ) (hr : ∑ t, z t = Fintype.card T * r) (x : ℝ) (hx : 0 ≤ x) (hle : x ≤ r) :
    (Fintype.card T : ℝ) * C x ≤ ∑ t, C (z t) := by
  have hN : 0 < (Fintype.card T : ℝ) := by positivity
  have H := hc.map_sum_le (t := univ) (w := fun _ : T => (Fintype.card T : ℝ)⁻¹)
    (p := z) (fun _ _ => by positivity) (by simp [hN.ne']) (fun t _ => hz t)
  simp only [smul_eq_mul, ← mul_sum, hr, inv_mul_cancel_left₀ hN.ne'] at H
  have h := (hm hx (hx.trans hle) hle).trans H
  exact (le_inv_mul_iff₀ hN).mp h

private theorem downward [Nonempty T] {Q a : T → ℝ} {q : T → Fin n → ℝ}
    {C : Fin n → ℝ → ℝ} {ε b : ℝ}
    (hq : ((∀ t i, 0 ≤ q t i) ∧ ∀ t, ∑ i, q t i = Q t))
    (hc : ∀ i, ConvexOn ℝ (Set.Ici 0) (C i)) (hm : ∀ i, MonotoneOn (C i) (Set.Ici 0))
    (H : CostRegretLE a b C q ε) (i : Fin n) (r : ℝ)
    (hr : ∑ t, q t i = Fintype.card T * r) (x : ℝ) (hx : 0 ≤ x) (hle : x ≤ r) :
    gain (fun t => a t - b * Q t) (fun t => q t i) b x ≤ ε := by
  have hs := savings (fun t => q t i) (fun t => hq.1 t i) (C i) (hc i) (hm i) r hr x hx hle
  have h := H i x hx
  have e (t : T) :
      profit (a t) b 0 i (Function.update (q t) i x) - C i x -
        (profit (a t) b 0 i (q t) - C i (q t i)) =
        (x - q t i) * (a t - b * Q t - b * x) - C i x + C i (q t i) := by
    linarith [revenue hq (a t) b 0 i x t]
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  unfold gain
  linarith

private theorem pool {Q : T → ℝ} {q : T → Fin n → ℝ}
    (hq : ((∀ t i, 0 ≤ q t i) ∧ ∀ t, ∑ i, q t i = Q t))
    (p z : T → ℝ) (r : Fin n → ℝ) (m b ε : ℝ) (hb : 0 < b) (hn : 0 < n)
    (hz : ∀ t, n * z t = Q t) (hr : ∀ i, ∑ t, q t i = Fintype.card T * r i)
    (hzsum : ∑ t, z t = Fintype.card T * m) (hrsum : ∑ i, r i = n * m)
    (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1)
    (H : ∀ i, gain p (fun t => q t i) b (d * r i) ≤ ε) :
    gain p z b (d * m) ≤ ε := by
  let N : ℝ := Fintype.card T
  let L := b * N * d * (1 - d)
  have hL : 0 ≤ L := by
    have : 0 ≤ 1 - d := sub_nonneg.mpr hu
    unfold L N
    positivity
  have e (i : Fin n) :
      d * r i * (∑ t, p t) - (∑ t, q t i * p t) + L * (2 * m * r i - m ^ 2) ≤ ε := by
    have h := H i
    rw [expand, hr] at h
    have hsq := mul_nonneg hL (sq_nonneg (r i - m))
    unfold L N at *
    linarith
  have h := sum_le_sum (s := univ) fun i _ => e i
  have cross : (∑ i, ∑ t, q t i * p t) = n * ∑ t, z t * p t := by
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro t _
    rw [← sum_mul, hq.2 t, ← mul_assoc, hz]
  rw [sum_add_distrib, sum_sub_distrib, cross, ← sum_mul, ← mul_sum, hrsum,
    ← mul_sum, sum_sub_distrib, ← mul_sum, hrsum, sum_const, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < n)
  rw [expand, hzsum]
  unfold L N at h
  linarith

private theorem adjust [Nonempty T] (p z : T → ℝ) (b m ε : ℝ) (hb : 0 < b)
    (hm : 0 ≤ m) (hz : ∑ t, z t = Fintype.card T * m)
    (H : ∀ d : ℝ, 0 ≤ d → d ≤ 1 → gain p z b (d * m) ≤ ε) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ x : ℝ, 0 ≤ x → gain (fun t => p t - k) z b x ≤ ε := by
  let N : ℝ := Fintype.card T
  let P := ∑ t, p t
  have hN : 0 < N := by unfold N; positivity
  have base : gain p z b m ≤ ε := by simpa using H 1 zero_le_one le_rfl
  have high (k x : ℝ) (h : (x - m) * (P - N * k - b * N * x) ≤ 0) :
      gain (fun t => p t - k) z b x ≤ ε := by
    rw [expand, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hz]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hz]
    rw [expand, hz] at base
    unfold P N at h
    linarith
  rcases le_total P (b * N * m) with h | h
  · refine ⟨0, le_rfl, fun x hx => ?_⟩
    rcases lt_or_ge x m with e | e
    · have pos := hx.trans_lt e
      have htest := H (x / m) (div_nonneg hx hm) ((div_le_one pos).mpr e.le)
      simpa [div_mul_cancel₀ _ pos.ne'] using htest
    · apply high
      apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr e)
      linarith [mul_le_mul_of_nonneg_left e (mul_pos hb hN).le]
  · refine ⟨(P - b * N * m) / N, div_nonneg (sub_nonneg.mpr h) hN.le, fun x _ => ?_⟩
    apply high
    rw [mul_div_cancel₀ _ hN.ne']
    linarith [mul_nonneg (mul_pos hb hN).le (sq_nonneg (x - m))]

private theorem cuts_of_history [Nonempty T] (hn : 0 < n)
    (a : T → ℝ) (b : ℝ) (hb : 0 < b) (Q : T → ℝ) (q : T → Fin n → ℝ)
    (hq : ((∀ t i, 0 ≤ q t i) ∧ ∀ t, ∑ i, q t i = Q t)) (C : Fin n → ℝ → ℝ)
    (hc : ∀ i, ConvexOn ℝ (Set.Ici 0) (C i)) (hm : ∀ i, MonotoneOn (C i) (Set.Ici 0))
    (ε : ℝ) (H : CostRegretLE a b C q ε) :
    let z := fun t => Q t / n
      let m := (∑ t, z t) / Fintype.card T
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
        ∑ t, (d * m - z t) * (a t - b * Q t - b * (d * m)) ≤ ε := by
  let N : ℝ := Fintype.card T
  let r (i : Fin n) := (∑ t, q t i) / N
  let z (t : T) := Q t / n
  let m := (∑ t, z t) / N
  let p (t : T) := a t - b * Q t
  have hN : 0 < N := by unfold N; positivity
  have hnr : 0 < (n : ℝ) := by positivity
  have hr (i : Fin n) : ∑ t, q t i = N * r i := (mul_div_cancel₀ _ hN.ne').symm
  have hz (t : T) : n * z t = Q t := mul_div_cancel₀ _ hnr.ne'
  have hzsum : ∑ t, z t = N * m := (mul_div_cancel₀ _ hN.ne').symm
  have hrsum : ∑ i, r i = n * m := by
    apply mul_left_cancel₀ hN.ne'
    rw [mul_sum, mul_left_comm N (n : ℝ), ← hzsum, mul_sum]
    simp only [← hr, hz, ← hq.2]
    exact sum_comm
  have hr0 (i : Fin n) : 0 ≤ r i :=
    div_nonneg (sum_nonneg fun t _ => hq.1 t i) hN.le
  have hm0 : 0 ≤ m := by
    apply le_of_mul_le_mul_left _ hnr
    rw [mul_zero, ← hrsum]
    exact sum_nonneg fun i _ => hr0 i
  have low (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1) : gain p z b (d * m) ≤ ε := by
    apply pool hq p z r m b ε hb hn hz hr hzsum hrsum d hd hu
    intro i
    exact downward hq hc hm H i (r i) (hr i) _ (mul_nonneg hd (hr0 i))
      (mul_le_of_le_one_left (hr0 i) hu)
  exact low

private theorem linear_of_cuts [Nonempty T] (n : ℕ) (hn : 0 < n)
    (a : T → ℝ) (b : ℝ) (hb : 0 < b) (Q : T → ℝ) (hQ : ∀ t, 0 ≤ Q t) (ε : ℝ)
    (H : let z := fun t => Q t / n
      let m := (∑ t, z t) / Fintype.card T
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
        ∑ t, (d * m - z t) * (a t - b * Q t - b * (d * m)) ≤ ε) :
    (∃ k : ℝ, 0 ≤ k ∧ CostRegretLE a b (fun _ x => k * x)
      (fun t (_ : Fin n) => Q t / n) ε) := by
  let z (t : T) := Q t / n
  let m := (∑ t, z t) / Fintype.card T
  let p (t : T) := a t - b * Q t
  have hN : 0 < (Fintype.card T : ℝ) := by positivity
  have hz (t : T) : 0 ≤ z t := div_nonneg (hQ t) (by positivity)
  have hm : 0 ≤ m := div_nonneg (sum_nonneg fun t _ => hz t) hN.le
  have hsum : ∑ t, z t = Fintype.card T * m := (mul_div_cancel₀ _ hN.ne').symm
  obtain ⟨k, hk, h⟩ := adjust p z b m ε hb hm hsum H
  have he : (∀ t (_ : Fin n), 0 ≤ z t) ∧ (∀ t, ∑ _ : Fin n, z t = Q t) := by
    refine ⟨fun t _ => hz t, fun t => ?_⟩
    simp [z, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
  refine ⟨k, hk, fun i x hx => ?_⟩
  apply le_trans _ (h x hx)
  unfold gain
  apply sum_le_sum
  intro t _
  have e := revenue (q := fun t (_ : Fin n) => z t) (Q := Q) he (a t) b 0 i x t
  change profit (a t) b 0 i (Function.update (fun _ => z t) i x) - k * x -
    (profit (a t) b 0 i (fun _ => z t) - k * z t) ≤ (x - z t) * (p t - k - b * x)
  unfold p
  linarith

end Pooling

open Pooling

/-- Firm-specific convex costs and unobserved market shares yield exactly the
same feasible bounds as a single linear cost with equal shares on every date. -/
theorem exists_convex_cost_iff_linear [Nonempty T] (n : ℕ) (hn : 0 < n)
    (a : T → ℝ) (b : ℝ) (hb : 0 < b) (Q : T → ℝ) (hQ : ∀ t, 0 ≤ Q t) (ε : ℝ) :
    (∃ (C : Fin n → ℝ → ℝ) (q : T → Fin n → ℝ),
      (∀ t i, 0 ≤ q t i) ∧ (∀ t, ∑ i, q t i = Q t) ∧
      (∀ i, ConvexOn ℝ (Set.Ici 0) (C i)) ∧ (∀ i, MonotoneOn (C i) (Set.Ici 0)) ∧
      CostRegretLE a b C q ε) ↔
    (∃ k : ℝ, 0 ≤ k ∧ CostRegretLE a b (fun _ x => k * x)
      (fun t (_ : Fin n) => Q t / n) ε) := by
  constructor
  · rintro ⟨C, q, hnq, hsum, hc, hm, H⟩
    exact linear_of_cuts n hn a b hb Q hQ ε
      (cuts_of_history hn a b hb Q q ⟨hnq, hsum⟩ C hc hm ε H)
  · rintro ⟨k, hk, H⟩
    refine ⟨fun _ x => k * x, fun t _ => Q t / n, ?_, ?_, ?_, ?_, H⟩
    · exact fun t _ => div_nonneg (hQ t) (by positivity)
    · intro t
      simp [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    · intro _
      refine ⟨convex_Ici _, ?_⟩
      intro x _ y _ u v _ _ _
      simp only [smul_eq_mul]
      exact le_of_eq (by ring)
    · exact fun _ _ _ _ _ h => mul_le_mul_of_nonneg_left h hk

/-- Observable criterion. It suffices to check gross gains at constant quantities
between zero and average output per firm. No costs or hidden shares enter the test. -/
theorem exists_convex_cost_iff_cuts [Nonempty T] (n : ℕ) (hn : 0 < n)
    (a : T → ℝ) (b : ℝ) (hb : 0 < b) (Q : T → ℝ) (hQ : ∀ t, 0 ≤ Q t) (ε : ℝ) :
    (∃ (C : Fin n → ℝ → ℝ) (q : T → Fin n → ℝ),
      (∀ t i, 0 ≤ q t i) ∧ (∀ t, ∑ i, q t i = Q t) ∧
      (∀ i, ConvexOn ℝ (Set.Ici 0) (C i)) ∧ (∀ i, MonotoneOn (C i) (Set.Ici 0)) ∧
      CostRegretLE a b C q ε) ↔
      let z := fun t => Q t / n
      let m := (∑ t, z t) / Fintype.card T
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
        ∑ t, (d * m - z t) * (a t - b * Q t - b * (d * m)) ≤ ε := by
  constructor
  · rintro ⟨C, q, hnq, hsum, hc, hm, H⟩
    exact cuts_of_history hn a b hb Q q ⟨hnq, hsum⟩ C hc hm ε H
  · intro H
    exact (exists_convex_cost_iff_linear n hn a b hb Q hQ ε).mpr
      (linear_of_cuts n hn a b hb Q hQ ε H)

end MathEconLib.Competition.Cournot
