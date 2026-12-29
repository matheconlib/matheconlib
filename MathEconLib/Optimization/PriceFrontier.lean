/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.QuoteLifetime
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite shadow-price menus

Fix the technology and objective of a mixed linear program. The zero capacity
prices and tight activity columns determine which feasible plans a quote
certifies. One representative per realized pattern suffices for every
right-hand side, including signed delivery targets and redundant balances.

Along an affine resource path this yields a finite lower envelope. Interpret
its kinks as welfare changes only in the interior of the feasible domain.
See Boyd and Vandenberghe, *Convex Optimization* (2004), §5.6.2 for the
underlying global sensitivity inequality.
-/

@[expose] public section

namespace MathEconLib.Optimization.PriceFrontier

open MathEconLib.Optimization.FiniteLP

variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
variable {A : Matrix R I ℝ} {S : Matrix J I ℝ} {c : I → ℝ}
variable {p : R → ℝ} {q : J → ℝ}

private noncomputable def pattern (A : Matrix R I ℝ) (S : Matrix J I ℝ) (c : I → ℝ)
    (w : (R → ℝ) × (J → ℝ)) : (R → Bool) × (I → Bool) := by
  classical
  exact (fun r ↦ decide (w.1 r = 0),
    fun i ↦ decide ((A.transpose.mulVec w.1) i + (S.transpose.mulVec w.2) i - c i = 0))

private theorem transfer {b : R → ℝ} {d : J → ℝ} {x : I → ℝ}
    {w : (R → ℝ) × (J → ℝ)} (hx : Balanced A b S d x)
    (hp : Supports A S c p q) (hw : Supports A S c w.1 w.2)
    (hm : pattern A S c w = pattern A S c (p, q))
    (he : dotProduct c x = dotProduct b p + dotProduct d q) :
    dotProduct c x = dotProduct b w.1 + dotProduct d w.2 := by
  obtain ⟨hr, hi⟩ := (eq_iff_complementary_slackness_mixed hx hp).mp he
  apply (eq_iff_complementary_slackness_mixed hx hw).mpr
  constructor
  · intro r
    have h : w.1 r = 0 ↔ p r = 0 := by
      simpa [pattern] using congrFun (congrArg Prod.fst hm) r
    exact mul_eq_zero.mpr ((mul_eq_zero.mp (hr r)).imp_right h.mpr)
  · intro i
    have h : (A.transpose.mulVec w.1) i + (S.transpose.mulVec w.2) i - c i = 0 ↔
        (A.transpose.mulVec p) i + (S.transpose.mulVec q) i - c i = 0 := by
      simpa [pattern] using congrFun (congrArg Prod.snd hm) i
    exact mul_eq_zero.mpr ((mul_eq_zero.mp (hi i)).imp_left h.mpr)

/-- A finite menu covers all feasible right-hand sides simultaneously.
Only one supporting vector is needed to rule out unbounded return. -/
theorem finite_menu (hp : Supports A S c p q) :
    ∃ F : Finset ((R → ℝ) × (J → ℝ)), F.Nonempty ∧
      F.card ≤ 2 ^ (Fintype.card R + Fintype.card I) ∧
      (∀ w ∈ F, Supports A S c w.1 w.2) ∧
      ∀ b d x, Balanced A b S d x →
        ∃ y, Balanced A b S d y ∧ ∃ w ∈ F,
          dotProduct c y = dotProduct b w.1 + dotProduct d w.2 := by
  classical
  have pick (m : (R → Bool) × (I → Bool)) :
      ∃ w : (R → ℝ) × (J → ℝ), Supports A S c w.1 w.2 ∧
        ((∃ z : (R → ℝ) × (J → ℝ), Supports A S c z.1 z.2 ∧ pattern A S c z = m) →
          pattern A S c w = m) := by
    by_cases h : ∃ z : (R → ℝ) × (J → ℝ), Supports A S c z.1 z.2 ∧ pattern A S c z = m
    · obtain ⟨z, hz, he⟩ := h
      exact ⟨z, hz, fun _ ↦ he⟩
    · exact ⟨(p, q), hp, fun hh ↦ (h hh).elim⟩
  choose rep hrep using pick
  refine ⟨Finset.univ.image rep, Finset.univ_nonempty.image _, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp [Fintype.card_prod, pow_add]
  · intro w hw
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hw
    exact (hrep m).1
  · intro b d x hx
    obtain ⟨y, a, e, hy, ha, he⟩ := strong_mixed (c := c) hx
      ⟨_, fun _ hz ↦ weak_mixed hz hp⟩
    let m := pattern A S c (a, e)
    exact ⟨y, hy, rep m, Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩,
      transfer hy ha (hrep m).1 ((hrep m).2 ⟨(a, e), ha, rfl⟩) he⟩

/-- A line is represented by its intercept and rate, in that order. -/
noncomputable def bill (l : ℝ × ℝ) (t : ℝ) : ℝ := l.1 + t * l.2

/-- A cheapest line at this step. Ties are allowed. -/
def Active (L : Finset (ℝ × ℝ)) (t : ℝ) (l : ℝ × ℝ) : Prop :=
  l ∈ L ∧ ∀ k ∈ L, bill l t ≤ bill k t

private theorem affine {K : Type*} [Fintype K] (a w r : K → ℝ) (z : ℝ) :
    dotProduct (a + z • w) r = dotProduct a r + z * dotProduct w r := by
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

/-- At every feasible step the optimal return is attained and equals the
least affine bill. Every line comes from actual supporting prices. -/
theorem frontier (hp : Supports A S c p q) (b u : R → ℝ) (d v : J → ℝ) :
    ∃ L : Finset (ℝ × ℝ), L.Nonempty ∧
      L.card ≤ 2 ^ (Fintype.card R + Fintype.card I) ∧
      (∀ l ∈ L, ∃ a e, Supports A S c a e ∧
        l = (dotProduct b a + dotProduct d e, dotProduct u a + dotProduct v e)) ∧
      ∀ (t : ℝ) x, Balanced A (b + t • u) S (d + t • v) x →
        ∃ y, Balanced A (b + t • u) S (d + t • v) y ∧
          (∀ z, Balanced A (b + t • u) S (d + t • v) z → dotProduct c z ≤ dotProduct c y) ∧
          ∀ l ∈ L, Active L t l ↔ dotProduct c y = bill l t := by
  classical
  obtain ⟨F, hn, hcard, hs, hf⟩ := finite_menu hp
  let line (w : (R → ℝ) × (J → ℝ)) :=
    (dotProduct b w.1 + dotProduct d w.2, dotProduct u w.1 + dotProduct v w.2)
  have price (w : (R → ℝ) × (J → ℝ)) (t : ℝ) :
      dotProduct (b + t • u) w.1 + dotProduct (d + t • v) w.2 = bill (line w) t := by
    rw [affine, affine]
    unfold bill line
    ring
  refine ⟨F.image line, hn.image _, Finset.card_image_le.trans hcard, ?_, ?_⟩
  · intro l hl
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hl
    exact ⟨_, _, hs w hw, rfl⟩
  · intro t x hx
    obtain ⟨y, hy, w, hw, he⟩ := hf _ _ _ hx
    refine ⟨y, hy, fun z hz ↦ (weak_mixed hz (hs w hw)).trans he.ge, ?_⟩
    rw [price] at he
    have bound (l) (hl : l ∈ F.image line) : dotProduct c y ≤ bill l t := by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
      exact (weak_mixed hy (hs a ha)).trans_eq (price a t)
    intro l hl
    exact ⟨fun h ↦ le_antisymm (bound l hl)
      ((h.2 _ (Finset.mem_image_of_mem line hw)).trans_eq he.symm),
      fun h ↦ ⟨hl, fun k hk ↦ h.ge.trans (bound k hk)⟩⟩

/-- At any feasible nonnegative step, the lifetime predicate for an arbitrary
supporting quote is equivalent to its bill meeting the optimal value. The
original quote need not be a chosen representative of its pattern. -/
theorem exactAt_iff_bill {b u : R → ℝ} {d v : J → ℝ} {t : ℝ} {x : I → ℝ}
    (hp : Supports A S c p q) (ht : 0 ≤ t)
    (hx : Balanced A (b + t • u) S (d + t • v) x)
    (ho : ∀ z, Balanced A (b + t • u) S (d + t • v) z → dotProduct c z ≤ dotProduct c x) :
    QuoteLifetime.ExactAt A S c b u p d v q t ↔
      dotProduct c x = bill (dotProduct b p + dotProduct d q,
        dotProduct u p + dotProduct v q) t := by
  have e : dotProduct (b + t • u) p + dotProduct (d + t • v) q =
      bill (dotProduct b p + dotProduct d q, dotProduct u p + dotProduct v q) t := by
    rw [affine, affine]
    simp only [bill]
    ring
  rw [← e]
  constructor
  · rintro ⟨_, y, hy, hpy⟩
    exact le_antisymm (weak_mixed hx hp) (hpy.certificate.2.ge.trans (ho y hy))
  · intro he
    refine ⟨ht, x, hx, (globalQuote_iff_probes hx).mp ?_⟩
    intro _ _ _ hz
    rw [he]
    exact sub_le_sub (weak_mixed hz hp) le_rfl

end MathEconLib.Optimization.PriceFrontier
