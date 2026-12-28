/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.ContractChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifetime of a fixed shadow price

The resources and exact deliveries move on an affine ray. A different plan
may realize the quote at each step. Maximizing the step subject to exact
payment gives another finite linear program. Its optimum, if finite, is
attained even when there are redundant rows or unbounded sets of plans.

See Boyd and Vandenberghe, *Convex Optimization* (2004), §5.6.2 for the
global upper bound from which the exactness question arises.
-/

@[expose] public section

namespace MathEconLib.Optimization.QuoteLifetime

open MathEconLib.Optimization.FiniteLP

variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
variable {A : Matrix R I ℝ} {S : Matrix J I ℝ}
variable {b u p : R → ℝ} {d v q : J → ℝ} {c x : I → ℝ} {t s : ℝ}

/-- The original prices pass at some feasible plan after a nonnegative step. -/
def ExactAt (A : Matrix R I ℝ) (S : Matrix J I ℝ) (c : I → ℝ)
    (b u p : R → ℝ) (d v q : J → ℝ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∃ y, Balanced A (b + t • u) S (d + t • v) y ∧
    PassesProbes A S c y (b + t • u) p (d + t • v) q

private theorem pass_of_pay (hx : Balanced A b S d x) (hp : Supports A S c p q)
    (he : dotProduct c x = dotProduct b p + dotProduct d q) :
    PassesProbes A S c x b p d q := by
  apply (globalQuote_iff_probes hx).mp
  intro _ _ _ hy
  rw [he]
  exact sub_le_sub (weak_mixed hy hp) le_rfl

private theorem bill {K : Type*} [Fintype K] (a w r : K → ℝ) (z : ℝ) :
    dotProduct (a + z • w) r = dotProduct a r + z * dotProduct w r := by
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

private theorem blend (a x y : I → ℝ) (r : ℝ) :
    dotProduct a ((1-r) • x + r • y) =
      (1-r) * dotProduct a x + r * dotProduct a y := by
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

/-- Checking the endpoint certifies all intermediate steps with the same prices. -/
theorem ExactAt.down (ht : ExactAt A S c b u p d v q t)
    (hx : Balanced A b S d x) (hp : PassesProbes A S c x b p d q)
    (hs : 0 ≤ s) (hst : s ≤ t) : ExactAt A S c b u p d v q s := by
  rcases ht with ⟨ht, y, hy, hpy⟩
  rcases ht.eq_or_lt with h | h
  · have he := le_antisymm (hst.trans h.ge) hs
    subst s
    exact ⟨le_rfl, x, by simpa using hx, by simpa using hp⟩
  let r := s / t
  have hr : 0 ≤ r := div_nonneg hs h.le
  have hl : 0 ≤ 1 - r := sub_nonneg.mpr ((div_le_one h).mpr hst)
  have he : r * t = s := div_mul_cancel₀ _ h.ne'
  let z := (1-r) • x + r • y
  have hz : Balanced A (b + s • u) S (d + s • v) z := by
    refine ⟨⟨fun i ↦ add_nonneg (mul_nonneg hl (hx.1.1 i)) (mul_nonneg hr (hy.1.1 i)),
      fun i ↦ ?_⟩, fun j ↦ ?_⟩
    · change dotProduct (A i) z ≤ b i + s * u i
      unfold z
      rw [blend]
      refine (add_le_add (mul_le_mul_of_nonneg_left (hx.1.2 i) hl)
        (mul_le_mul_of_nonneg_left (hy.1.2 i) hr)).trans ?_
      change (1-r) * b i + r * (b i + t * u i) ≤ _
      rw [← he]
      exact le_of_eq (by ring)
    · change dotProduct (S j) ((1-r) • x + r • y) = d j + s * v j
      rw [blend, show dotProduct (S j) x = d j from hx.2 j,
        show dotProduct (S j) y = d j + t * v j from hy.2 j, ← he]
      ring
  refine ⟨hs, z, hz, pass_of_pay hz hp.certificate.1 ?_⟩
  unfold z
  rw [blend, hp.certificate.2, hpy.certificate.2, bill, bill, bill, bill, ← he]
  ring

private def row (a : I → ℝ) (k : ℝ) : I ⊕ Unit → ℝ := Sum.elim a (fun _ ↦ -k)

private theorem evalRow (a : I → ℝ) (k : ℝ) (z : I ⊕ Unit → ℝ) :
    dotProduct (row a k) z =
      dotProduct a (fun i ↦ z (.inl i)) - k * z (.inr ()) := by
  simp [dotProduct, row, Fintype.sum_sum_type, sub_eq_add_neg]

private def cap (A : Matrix R I ℝ) (u : R → ℝ) : Matrix R (I ⊕ Unit) ℝ :=
  fun i ↦ row (A i) (u i)

private def eqs (S : Matrix J I ℝ) (v : J → ℝ) (c : I → ℝ) (k : ℝ) :
    Matrix (J ⊕ Unit) (I ⊕ Unit) ℝ :=
  Sum.elim (fun j ↦ row (S j) (v j)) (fun _ ↦ row c k)

private theorem lift_iff (hp : Supports A S c p q) (z : I ⊕ Unit → ℝ) :
    Balanced (cap A u) b (eqs S v c (dotProduct u p + dotProduct v q))
        (Sum.elim d (fun _ ↦ dotProduct b p + dotProduct d q)) z ↔
    0 ≤ z (.inr ()) ∧
    Balanced A (b + z (.inr ()) • u) S (d + z (.inr ()) • v) (fun i ↦ z (.inl i)) ∧
    PassesProbes A S c (fun i ↦ z (.inl i)) (b + z (.inr ()) • u) p
      (d + z (.inr ()) • v) q := by
  let t := z (.inr ())
  let y := fun i ↦ z (.inl i)
  have hrow (a : I → ℝ) (k : ℝ) : dotProduct (row a k) z = dotProduct a y - t * k := by
    rw [evalRow, mul_comm k]
  constructor
  · intro h
    have hy : Balanced A (b + t • u) S (d + t • v) y := by
      refine ⟨⟨fun i ↦ h.1.1 (.inl i), fun i ↦ ?_⟩, fun j ↦ ?_⟩
      · have hi : dotProduct (row (A i) (u i)) z ≤ b i := h.1.2 i
        rw [hrow] at hi
        exact sub_le_iff_le_add.mp hi
      · have hj : dotProduct (row (S j) (v j)) z = d j := h.2 (.inl j)
        rw [hrow] at hj
        exact sub_eq_iff_eq_add.mp hj
    refine ⟨h.1.1 (.inr ()), hy, pass_of_pay hy hp ?_⟩
    have he : dotProduct (row c (dotProduct u p + dotProduct v q)) z =
        dotProduct b p + dotProduct d q := h.2 (.inr ())
    rw [hrow] at he
    change dotProduct c y = dotProduct (b + t • u) p + dotProduct (d + t • v) q
    rw [bill, bill]
    linarith only [he]
  · rintro ⟨ht, hy, hpy⟩
    refine ⟨⟨Sum.rec (fun i ↦ hy.1.1 i) (fun _ ↦ ht), fun i ↦ ?_⟩, ?_⟩
    · change dotProduct (row (A i) (u i)) z ≤ b i
      rw [hrow]
      exact sub_le_iff_le_add.mpr (hy.1.2 i)
    · rintro (j | ⟨⟩)
      · change dotProduct (row (S j) (v j)) z = d j
        rw [hrow]
        exact sub_eq_iff_eq_add.mpr (hy.2 j)
      · change dotProduct (row c (dotProduct u p + dotProduct v q)) z =
          dotProduct b p + dotProduct d q
        rw [hrow]
        have he : dotProduct c y = dotProduct (b + t • u) p + dotProduct (d + t • v) q :=
          hpy.certificate.2
        rw [bill, bill] at he
        linarith only [he]

/-- The quote lasts forever or has an attained last step, possibly zero.
Both capacity and delivery directions can have arbitrary signs. -/
theorem lifetime (hx : Balanced A b S d x) (hp : PassesProbes A S c x b p d q)
    (u : R → ℝ) (v : J → ℝ) :
    (∀ t, 0 ≤ t → ExactAt A S c b u p d v q t) ∨
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t, ExactAt A S c b u p d v q t ↔ 0 ≤ t ∧ t ≤ T := by
  by_cases hall : ∀ t, 0 ≤ t → ExactAt A S c b u p d v q t
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨m, hm, hn⟩ := hall
  let k : I ⊕ Unit → ℝ := row 0 (-1)
  have hk (z : I ⊕ Unit → ℝ) : dotProduct k z = z (.inr ()) := by
    unfold k
    rw [evalRow]
    simp [dotProduct]
  have hl := lift_iff (b := b) (d := d) (u := u) (v := v) hp.certificate.1
  let z₀ : I ⊕ Unit → ℝ := Sum.elim x (fun _ ↦ 0)
  have h₀ := (hl z₀).mpr ⟨le_rfl, by simpa [z₀] using hx, by simpa [z₀] using hp⟩
  obtain ⟨z, a, e, hz, hsup, he⟩ := strong_mixed (c := k) h₀ ⟨m, fun w hw ↦ by
    rw [hk]
    have hw' := (hl w).mp hw
    have hw'' : ExactAt A S c b u p d v q (w (.inr ())) :=
      ⟨hw'.1, _, hw'.2⟩
    exact le_of_not_ge fun h ↦ hn (hw''.down hx hp hm h)⟩
  have hz' := (hl z).mp hz
  have hT : ExactAt A S c b u p d v q (z (.inr ())) := ⟨hz'.1, _, hz'.2⟩
  refine ⟨_, hT.1, fun t ↦ ⟨?_, fun h ↦ hT.down hx hp h.1 h.2⟩⟩
  rintro ⟨ht, y, hy, hpy⟩
  let w : I ⊕ Unit → ℝ := Sum.elim y (fun _ ↦ t)
  have hw := (hl w).mpr ⟨ht, hy, hpy⟩
  have hle := (weak_mixed hw hsup).trans he.ge
  rw [hk, hk] at hle
  exact ⟨ht, hle⟩

/-- The last valid endpoint certifies the exact maximum contract fee at every
intermediate step. The signed threshold is step size times the quoted rate. -/
theorem ExactAt.fee_iff (ht : ExactAt A S c b u p d v q t)
    (hx : Balanced A b S d x) (hp : PassesProbes A S c x b p d q)
    (hs : 0 ≤ s) (hst : s ≤ t) (fee : ℝ) :
    (∃ z, Balanced A (b + s • u) S (d + s • v) z ∧ fee + dotProduct c x ≤ dotProduct c z) ↔
      fee ≤ s * (dotProduct u p + dotProduct v q) := by
  obtain ⟨_, y, hy, hpy⟩ := ht.down hx hp hs hst
  rw [ContractChange.fee_iff hx hy hp hpy, bill, bill]
  constructor <;> intro h <;> linarith only [h]

/-- After expiry, every feasible plan earns strictly less than the quoted gain.
This does not assume that the new delivery obligations are feasible. -/
theorem strict_of_expired (hp : PassesProbes A S c x b p d q)
    (ht : 0 ≤ t) (hn : ¬ ExactAt A S c b u p d v q t)
    {y : I → ℝ} (hy : Balanced A (b + t • u) S (d + t • v) y) :
    dotProduct c y - dotProduct c x < t * (dotProduct u p + dotProduct v q) := by
  obtain ⟨hs, he⟩ := hp.certificate
  have hlt := (weak_mixed hy hs).lt_of_ne fun h ↦ hn ⟨ht, y, hy, pass_of_pay hy hs h⟩
  rw [bill, bill] at hlt
  linarith only [he, hlt]

end MathEconLib.Optimization.QuoteLifetime
