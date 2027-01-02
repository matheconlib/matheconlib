/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Process.Recovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Paying for information before dispatch

Keep investment columns shared across disruptions. Give each dispatch
activity a copy for each disruption. For example, use columns I ⊕ (S × K)
and select the right summand with a. Shared capacity rows can bound each
dispatch by the same installed reserve. The cost vector can include
probability-weighted operating costs. Delivery remains mandatory in every
scenario, even one with zero objective weight.

A report determines which dispatch copies must agree. Encode agreement
as pairs of linear inequalities to inherit attainment from least_recovery.
-/

@[expose] public section

namespace MathEconLibExamples.Recovery

open MathEconLib.Optimization.FiniteLP

variable {I S K R J O P W : Type*} {a : S → K → I} {o : S → O} {f : S → P}
  {x y : I → ℝ}

/-- Only the observed report may influence dispatch. -/
def Agrees (a : S → K → I) (o : S → O) (x : I → ℝ) : Prop :=
  ∀ s t, o s = o t → ∀ k, x (a s k) = x (a t k)

/-- A finer report can implement every old dispatch. -/
theorem Agrees.refine (h : Agrees a o x) (hf : ∀ s t, f s = f t → o s = o t) :
    Agrees a f x := fun s t e ↦ h s t (hf s t e)

/-- With perfect observation there are no cross-scenario ties. -/
theorem agrees_id (a : S → K → I) (x : I → ℝ) : Agrees a id x := by
  intro s t h
  change s = t at h
  subst t
  exact fun _ ↦ rfl

variable [Fintype I] {G : W × J → I → ℝ} {H : R → I → ℝ}
  {d : W × J → ℝ} {b : R → ℝ} {c : I → ℝ}

/-- A cost-minimizing investment and dispatch plan for a given report. -/
def Best (G : W × J → I → ℝ) (H : R → I → ℝ) (d : W × J → ℝ)
    (b : R → ℝ) (c : I → ℝ) (a : S → K → I) (o : S → O) (x : I → ℝ) : Prop :=
  Secures G H d b x ∧ Agrees a o x ∧
    ∀ z, Secures G H d b z → Agrees a o z → total c x ≤ total c z

private theorem row (i j : I) (x : I → ℝ) [DecidableEq I] :
    total (fun k ↦ (if k = i then 1 else 0) - (if k = j then 1 else 0)) x =
      x i - x j := by
  simp [total, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- Any feasible report structure has an attaining optimum for nonnegative costs.
Neither uniqueness nor a compact feasible region is required. -/
theorem best_exists [Finite W] [Finite S] [Finite J] [Finite R]
    [Finite K]
    (hx : Secures G H d b x) (ho : Agrees a o x) (hc : ∀ i, 0 ≤ c i) :
    ∃ y, Best G H d b c a o y := by
  classical
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite J
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite K
  let L : S × S × K → I → ℝ := fun (s, t, k) i ↦
    if o s = o t then (if i = a s k then 1 else 0) - (if i = a t k then 1 else 0) else 0
  have he (z : I → ℝ) :
      Secures G (Sum.elim H L) d (Sum.elim b 0) z ↔ Secures G H d b z ∧ Agrees a o z := by
    constructor
    · rintro ⟨hn, hd, hr⟩
      refine ⟨⟨hn, hd, fun r ↦ hr (.inl r)⟩, ?_⟩
      have hle (s t : S) (h : o s = o t) (k : K) : z (a s k) ≤ z (a t k) := by
        have ht : total (L (s, t, k)) z ≤ 0 := hr (.inr (s, t, k))
        simp only [L, ite_eq_left h, row, sub_nonpos] at ht
        exact ht
      exact fun s t h k ↦ le_antisymm (hle s t h k) (hle t s h.symm k)
    · rintro ⟨⟨hn, hd, hr⟩, h⟩
      refine ⟨hn, hd, ?_⟩
      rintro (r|⟨s,t,k⟩)
      · exact hr r
      · change total (L (s, t, k)) z ≤ 0
        by_cases e : o s = o t
        · simp only [L, ite_eq_left e, row, h s t e k, sub_self, le_refl]
        · simp [L, e, total, dotProduct]
  obtain ⟨y, _, _, hy, _, _, _, _, hm⟩ := least_recovery ((he x).mpr ⟨hx, ho⟩) hc
  exact ⟨y, ((he y).mp hy).1, ((he y).mp hy).2, fun z hz h ↦ hm z ((he z).mpr ⟨hz, h⟩)⟩

/-- The value of finer information is nonnegative and strictly positive
exactly when every fine optimum violates a coarse dispatch tie. -/
theorem dispatch_value (hx : Best G H d b c a o x) (hy : Best G H d b c a f y)
    (hf : ∀ s t, f s = f t → o s = o t) :
    0 ≤ total c x - total c y ∧
    (0 < total c x - total c y ↔ ∀ z, Best G H d b c a f z → ¬ Agrees a o z) := by
  have h := hy.2.2 x hx.1 (hx.2.1.refine hf)
  refine ⟨sub_nonneg.mpr h, ?_, ?_⟩
  · intro hv z hz ho
    exact (sub_pos.mp hv).not_ge ((hx.2.2 z hz.1 ho).trans (hz.2.2 y hy.1 hy.2.1))
  · intro hn
    by_contra! hle
    exact hn x ⟨hx.1, hx.2.1.refine hf, fun z hz ho ↦
      (sub_nonpos.mp hle).trans (hy.2.2 z hz ho)⟩ hx.2.1

/-- The exact fee ceiling for implementing a new report without exceeding
the old optimum. This comparison even permits unrelated reports. -/
theorem dispatch_fee (hx : Best G H d b c a o x) (hy : Best G H d b c a f y) (fee : ℝ) :
    (∃ z, Secures G H d b z ∧ Agrees a f z ∧
      ∀ w, Secures G H d b w → Agrees a o w → total c z + fee ≤ total c w) ↔
      fee ≤ total c x - total c y := by
  constructor
  · rintro ⟨z, hz, ho, h⟩
    linarith [hy.2.2 z hz ho, h x hx.1 hx.2.1]
  · intro h
    refine ⟨y, hy.1, hy.2.1, fun w hw ho ↦ ?_⟩
    linarith [hx.2.2 w hw ho]

/-- The route is closed in one state and needed in the other. A fixed
dispatch requires a full unit of advance reserve. An informed dispatcher
can meet the same obligations without buying any reserve. -/
theorem reserve_or_dispatch :
    let a : Bool → Unit → Option Bool := fun s _ ↦ some s
    let G : Bool × Unit → Option Bool → ℝ := fun j i ↦
      if i = none ∨ i = some j.1 then 1 else 0
    let H : Unit → Option Bool → ℝ := fun _ i ↦ if i = some false then 1 else 0
    let d : Bool × Unit → ℝ := fun j ↦ if j.1 then 1 else 0
    let c : Option Bool → ℝ := fun i ↦ if i = none then 1 else 0
    let y : Option Bool → ℝ := fun i ↦ if i = some true then 1 else 0
    Best G H d 0 c a (fun _ ↦ ()) c ∧ Best G H d 0 c a id y ∧
      total c c - total c y = 1 := by
  intro a G H d c y
  have bill (z : Option Bool → ℝ) : total c z = z none := by simp [total, dotProduct, c]
  have closed (z : Option Bool → ℝ) (hz : Secures G H d 0 z) : z (some false) ≤ 0 := by
    simpa [total, dotProduct, H] using hz.2.2 ()
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, agrees_id _ _, ?_⟩, ?_⟩
  · intro i
    unfold c; split <;> norm_num
  · rintro ⟨s, _⟩
    cases s <;> norm_num [G, d, c, total, dotProduct, Fintype.sum_option]
  · intro r
    simp [H, total, dotProduct, c]
  · intro s t _ k
    simp [a, c]
  · intro z hz ho
    have hd := hz.2.1 (true, ())
    have ht : z (some true) = z (some false) := ho true false rfl ()
    norm_num [G, d, total, dotProduct, Fintype.sum_option] at hd
    rw [bill, bill]
    change 1 ≤ z none
    linarith [closed z hz]
  · intro i
    unfold y; split <;> norm_num
  · rintro ⟨s, _⟩
    cases s <;> norm_num [G, d, y, total, dotProduct, Fintype.sum_option]
  · intro r
    simp [H, total, dotProduct, y]
  · intro z hz _
    rw [bill, bill]
    exact hz.1 none
  · rw [bill, bill]
    norm_num [c, y]

end MathEconLibExamples.Recovery
