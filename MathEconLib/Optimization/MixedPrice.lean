/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.FiniteLP
import Mathlib.Tactic.Linarith

/-!
# Finite tests for global resource prices

See Boyd and Vandenberghe, *Convex Optimization* (2004), §5.6.2.
The technology and returns stay fixed. Capacity and exact delivery targets may
both vary over all real vectors. A quoted price bounds every attainable gain
iff it passes two scale tests and one test per resource and activity.
-/

@[expose] public section

namespace MathEconLib.Optimization.FiniteLP

variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
variable {A : Matrix R I ℝ} {S : Matrix J I ℝ}
variable {b p : R → ℝ} {d q : J → ℝ} {c x : I → ℝ}

/-- A gain bound against every feasible alternative, including changes of scale. -/
def GlobalQuote (A : Matrix R I ℝ) (S : Matrix J I ℝ) (c x : I → ℝ)
    (b p : R → ℝ) (d q : J → ℝ) : Prop :=
  ∀ b' d' y, Balanced A b' S d' y →
    dotProduct c y - dotProduct c x ≤
      (dotProduct b' p + dotProduct d' q) - (dotProduct b p + dotProduct d q)

/-- The zero and doubled economies, one unused resource and one active column.
The last two tests use their explicit bills, so no choice of basis is needed. -/
def PassesProbes (A : Matrix R I ℝ) (S : Matrix J I ℝ) (c x : I → ℝ)
    (b p : R → ℝ) (d q : J → ℝ) : Prop :=
  let v := dotProduct c x
  let w := dotProduct b p + dotProduct d q
  0 - v ≤ 0 - w ∧
  (v + v) - v ≤ (w + w) - w ∧
  (∀ r, 0 - v ≤ p r - w) ∧
  ∀ i, c i - v ≤ ((A.transpose.mulVec p) i + (S.transpose.mulVec q) i) - w

/-- Each probe is an attainable counterfactual if the baseline is feasible. -/
theorem GlobalQuote.probes (h : GlobalQuote A S c x b p d q)
    (hx : Balanced A b S d x) : PassesProbes A S c x b p d q := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [dotProduct] using h 0 0 0 (by simp [Balanced, Feasible])
  · have hd : Balanced A (b + b) S (d + d) (x + x) := by
      refine ⟨⟨fun i ↦ add_nonneg (hx.1.1 i) (hx.1.1 i), fun r ↦ ?_⟩, fun j ↦ ?_⟩
      · rw [Matrix.mulVec_add, Pi.add_apply, Pi.add_apply]
        exact add_le_add (hx.1.2 r) (hx.1.2 r)
      · rw [Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, hx.2 j]
    have hh := h _ _ _ hd
    simp only [dotProduct, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib] at hh ⊢
    linarith only [hh]
  · intro r
    have hr : Balanced A (Pi.single r 1) S 0 0 := by
      refine ⟨⟨fun _ ↦ le_rfl, fun t ↦ ?_⟩, by simp⟩
      by_cases ht : t = r <;> simp [ht]
    simpa [dotProduct, Pi.single_apply, ite_mul] using h _ _ _ hr
  · intro i
    let y : I → ℝ := Pi.single i 1
    have hi : Balanced A (A.mulVec y) S (S.mulVec y) y := by
      refine ⟨⟨fun t ↦ ?_, fun _ ↦ le_rfl⟩, fun _ ↦ rfl⟩
      by_cases ht : t = i <;> simp [y, ht]
    have hh := h _ _ _ hi
    rw [← accounting A p y, ← accounting S q y] at hh
    simpa [y, dotProduct, Pi.single_apply, mul_ite] using hh

/-- A finite test certifies both price feasibility and exact payment. -/
theorem PassesProbes.certificate (h : PassesProbes A S c x b p d q) :
    Supports A S c p q ∧ dotProduct c x = dotProduct b p + dotProduct d q := by
  unfold PassesProbes at h
  obtain ⟨hz, ht, hr, hi⟩ := h
  have he : dotProduct c x = dotProduct b p + dotProduct d q := by linarith
  exact ⟨⟨fun r ↦ by linarith only [he, hr r], fun i ↦ by linarith only [he, hi i]⟩, he⟩

/-- When the baseline bill equals the return, supporting prices bound the gain
from any feasible change in capacities and delivery targets. -/
theorem Supports.globalQuote (hp : Supports A S c p q)
    (he : dotProduct c x = dotProduct b p + dotProduct d q) :
    GlobalQuote A S c x b p d q := by
  intro b' d' y hy
  rw [add_sub_add_comm, ← sub_dotProduct, ← sub_dotProduct]
  exact hp.gain_le he hy

/-- Supporting prices pass the finite tests at a feasible plan that pays its exact bill. -/
theorem Supports.passesProbes (hp : Supports A S c p q) (hx : Balanced A b S d x)
    (he : dotProduct c x = dotProduct b p + dotProduct d q) :
    PassesProbes A S c x b p d q :=
  (hp.globalQuote he).probes hx

/-- The finite probes are sufficient even when some delivery prices are negative. -/
theorem globalQuote_iff_probes (hx : Balanced A b S d x) :
    GlobalQuote A S c x b p d q ↔ PassesProbes A S c x b p d q :=
  ⟨fun h ↦ h.probes hx, fun h ↦ h.certificate.1.globalQuote h.certificate.2⟩

/-- Every feasible instance with bounded return has a globally valid quote. -/
theorem exists_globalQuote (hx : Balanced A b S d x)
    (hb : ∃ M, ∀ y, Balanced A b S d y → dotProduct c y ≤ M) :
    ∃ y p q, Balanced A b S d y ∧ GlobalQuote A S c y b p d q := by
  obtain ⟨y, p, q, hy, hs, he⟩ := strong_mixed hx hb
  exact ⟨y, p, q, hy, hs.globalQuote he⟩

/-- A manager can certify a specified plan without first computing an optimum.
The attaining prices for any other optimizer work for this plan too. -/
theorem optimal_iff_exists_probes (hx : Balanced A b S d x) :
    (∀ z, Balanced A b S d z → dotProduct c z ≤ dotProduct c x) ↔
      ∃ p q, PassesProbes A S c x b p d q := by
  constructor
  · intro h
    obtain ⟨y, p, q, hy, hs, he⟩ := strong_mixed (c := c) hx ⟨dotProduct c x, h⟩
    have hpay := le_antisymm (weak_mixed hx hs) (he.ge.trans (h y hy))
    exact ⟨p, q, hs.passesProbes hx hpay⟩
  · rintro ⟨p, q, hp⟩ z hz
    obtain ⟨hs, he⟩ := hp.certificate
    exact (weak_mixed hz hs).trans he.ge

/-- The old quote predicts the exact gain precisely when it also passes
the tests at the new plan. This allows arbitrary simultaneous changes. -/
theorem exact_gain_iff_probes {b' : R → ℝ} {d' : J → ℝ} {y : I → ℝ}
    (hp : PassesProbes A S c x b p d q) (hy : Balanced A b' S d' y) :
    dotProduct c y - dotProduct c x =
      (dotProduct b' p + dotProduct d' q) - (dotProduct b p + dotProduct d q) ↔
    PassesProbes A S c y b' p d' q := by
  obtain ⟨hs, he⟩ := hp.certificate
  rw [he]
  constructor
  · intro h
    exact hs.passesProbes hy (by linarith only [h])
  · intro h
    rw [h.certificate.2]

end MathEconLib.Optimization.FiniteLP
