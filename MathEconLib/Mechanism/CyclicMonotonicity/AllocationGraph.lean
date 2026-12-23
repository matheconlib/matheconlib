/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.CyclicMonotonicity.Uniqueness
import Mathlib.Tactic.Linarith

/-!
# Revenue equivalence on the allocation graph

Fix one agent and the reports of the others. Collapse reports with the same outcome. The
edge from `x` to `y` bounds the increase in the charge paid by the agent. Its weight takes
an infimum over the reports giving **the destination**. Even with finitely many outcomes,
there need not be a report attaining that infimum.

* `paymentEquivAllocationPotential` identifies implementing payments with potentials.
* `pathPotential_eq_allocation` identifies the directed distances by comparing extremal payments.
* `exists_payment_eq_iff_allocation` and `existsUnique_payment_iff_allocation` give the anchored
  interval and uniqueness test on the attained range alone.
* `forall_payment_eq_add_const_iff_allocation` gives the all-pairs criterion without an anchor.

## References

Birgit Heydenreich, Rudolf Müller, Marc Uetz and Rakesh V. Vohra (2009),
[Characterization of Revenue Equivalence](https://doi.org/10.3982/ECTA7168),
*Econometrica* **77**(1), 307–316, §3, Observation 1, Theorem 1 and Corollary 1.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Mechanism.DirectMechanism.Quasilinear

open Set (range rangeFactorization)

variable {T O : Type*} {v : T → O → ℝ} {f : T → O}

/-- The tightest bound on the charge increase imposed by all reports giving `y`,
expressed as the infimum of their gains over obtaining `x`. -/
def allocationWeight (v : T → O → ℝ) (f : T → O) (x y : range f) : ℝ :=
  sInf {c | ∃ t, f t = y.val ∧ v t y.val - v t x.val = c}

private theorem gains_nonempty (v : T → O → ℝ) (x y : range f) :
    {c | ∃ t, f t = y.val ∧ v t y.val - v t x.val = c}.Nonempty :=
  ⟨_, y.property.choose, y.property.choose_spec, rfl⟩

@[simp] theorem allocationWeight_self (v : T → O → ℝ) (x : range f) :
    allocationWeight v f x x = 0 := by
  have hx : ∃ t, f t = x.val := x.property
  simp [allocationWeight, hx]

theorem payment_eq_of_same_fiber {p : T → ℝ}
    (hp : ∀ t s, v t (f s) - p s ≤ v t (f t) - p t) {s t : T} (e : f s = f t) :
    p s = p t := by
  have hs := hp s t
  have ht := hp t s
  rw [e] at hs ht
  linarith

private theorem payment_lowerBound {p : T → ℝ}
    (hp : ∀ t s, v t (f s) - p s ≤ v t (f t) - p t) (x y : range f) :
    p y.property.choose - p x.property.choose ∈
      lowerBounds {c | ∃ t, f t = y.val ∧ v t y.val - v t x.val = c} := by
  rintro _ ⟨t, ht, rfl⟩
  rw [payment_eq_of_same_fiber hp (y.property.choose_spec.trans ht.symm)]
  simpa only [misreportLoss, ht, x.property.choose_spec] using
    (truthful_iff_sub_le_misreportLoss v f p).1 hp x.property.choose t

/-- Cyclic monotonicity supplies an implementing payment and hence a real lower bound.
Any report in the destination fiber gives an upper bound for the infimum. -/
theorem allocationWeight_le (h : CyclicallyMonotone v f) (x y : range f) {t : T}
    (ht : f t = y.val) : allocationWeight v f x y ≤ v t y.val - v t x.val := by
  obtain ⟨p, hp⟩ := (exists_payment_iff_cyclicallyMonotone v f).2 h
  exact csInf_le ⟨_, payment_lowerBound hp x y⟩ ⟨t, ht, rfl⟩

/-- Implementing payments obey the edge bound at any pair of representative reports. -/
theorem payment_sub_le_allocationWeight {p : T → ℝ}
    (hp : ∀ t s, v t (f s) - p s ≤ v t (f t) - p t) {x y : range f} {s t : T}
    (hs : f s = x.val) (ht : f t = y.val) :
    p t - p s ≤ allocationWeight v f x y := by
  rw [payment_eq_of_same_fiber hp (hs.trans x.property.choose_spec.symm),
    payment_eq_of_same_fiber hp (ht.trans y.property.choose_spec.symm)]
  exact le_csInf (gains_nonempty v x y) (payment_lowerBound hp x y)

/-- Implementing payments descend to the attained outcomes and potentials pull back along
the outcome rule. Cyclic monotonicity prevents unbounded-below fibers in the reverse map. -/
def paymentEquivAllocationPotential (h : CyclicallyMonotone v f) :
    {p : T → ℝ // ∀ t s, v t (f s) - p s ≤ v t (f t) - p t} ≃
      {q : range f → ℝ // ∀ x y, q y - q x ≤ allocationWeight v f x y} where
  toFun p := ⟨fun x ↦ p.val x.property.choose,
    fun x y ↦ payment_sub_le_allocationWeight p.property x.property.choose_spec
      y.property.choose_spec⟩
  invFun q := ⟨fun t ↦ q.val (rangeFactorization f t),
    (truthful_iff_sub_le_misreportLoss v f _).2 fun s t ↦
      (q.property (rangeFactorization f s) _).trans (allocationWeight_le h _ _ (t := t) rfl)⟩
  left_inv p := Subtype.ext (funext fun t ↦
    payment_eq_of_same_fiber p.property (rangeFactorization f t).property.choose_spec)
  right_inv q := Subtype.ext (funext fun x ↦
    congrArg q.val (Subtype.ext x.property.choose_spec))

/-- Evaluation commutes with descent, in particular at a zero-payment anchor. -/
@[simp] theorem paymentEquivAllocationPotential_apply (h : CyclicallyMonotone v f)
    (p : {p : T → ℝ // ∀ t s, v t (f s) - p s ≤ v t (f t) - p t}) (t : T) :
    (paymentEquivAllocationPotential h p).val (rangeFactorization f t) = p.val t :=
  payment_eq_of_same_fiber p.property (rangeFactorization f t).property.choose_spec

@[simp] theorem paymentEquivAllocationPotential_symm_apply (h : CyclicallyMonotone v f)
    (q : {q : range f → ℝ // ∀ x y, q y - q x ≤ allocationWeight v f x y}) (t : T) :
    ((paymentEquivAllocationPotential h).symm q).val t = q.val (rangeFactorization f t) := rfl

theorem hasNoNegativeCycle_allocationWeight (h : CyclicallyMonotone v f) :
    Quiver.HasNoNegativeCycle (Quiver.Complete.weight (allocationWeight v f)) := by
  obtain ⟨p, hp⟩ := (exists_payment_iff_cyclicallyMonotone v f).2 h
  let q := paymentEquivAllocationPotential h ⟨p, hp⟩
  exact Quiver.hasNoNegativeCycle_of_potential (φ := fun x ↦ q.val x.as)
    fun {x y} _ ↦ q.property x.as y.as

/-- Directed distances agree, even when edge infima are not attained. Descend the greatest
anchored charge for one inequality and pull back the allocation path potential for the other. -/
theorem pathPotential_eq_allocation (h : CyclicallyMonotone v f) (s t : T) :
    Quiver.pathPotential (Quiver.Complete.weight (misreportLoss v f)) ⟨s⟩ ⟨t⟩ =
      Quiver.pathPotential (Quiver.Complete.weight (allocationWeight v f))
        ⟨rangeFactorization f s⟩ ⟨rangeFactorization f t⟩ := by
  have hm := isGreatest_payment h s
  have hn := hasNoNegativeCycle_allocationWeight h
  let a := rangeFactorization f s
  let w := allocationWeight v f
  apply le_antisymm
  · let p := (⟨_, hm.1.1⟩ : {p : T → ℝ // ∀ t s, v t (f s) - p s ≤ v t (f t) - p t})
    let q := paymentEquivAllocationPotential h p
    have bound := Quiver.le_pathPotential (w := Quiver.Complete.weight w)
      (φ := fun x ↦ q.val x.as) (fun {x y} _ ↦ q.property x.as y.as)
      (a := ⟨rangeFactorization f s⟩) (t := ⟨rangeFactorization f t⟩)
    have hz : p.val s = 0 := hm.1.2
    simpa only [q, paymentEquivAllocationPotential_apply, hz, sub_zero] using bound
  · let q : {q : range f → ℝ // ∀ x y, q y - q x ≤ w x y} :=
      ⟨fun x ↦ Quiver.pathPotential (Quiver.Complete.weight w) ⟨a⟩ ⟨x⟩,
        fun x y ↦ hn.pathPotential_sub_le (Quiver.Complete.path y [] a) (s := ⟨x⟩) ()⟩
    exact @hm.2 ((paymentEquivAllocationPotential h).symm q).val
      ⟨((paymentEquivAllocationPotential h).symm q).property, hn.pathPotential_self ⟨a⟩⟩ t

/-- Attainable charges with a zero charge at `a`, computed on outcomes. -/
theorem exists_payment_eq_iff_allocation (h : CyclicallyMonotone v f) (a t : T) (c : ℝ) :
    (∃ p : T → ℝ, (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧ p a = 0 ∧ p t = c) ↔
      c ∈ Set.Icc
        (-Quiver.pathPotential (Quiver.Complete.weight (allocationWeight v f))
          ⟨rangeFactorization f t⟩ ⟨rangeFactorization f a⟩)
        (Quiver.pathPotential (Quiver.Complete.weight (allocationWeight v f))
          ⟨rangeFactorization f a⟩ ⟨rangeFactorization f t⟩) := by
  rw [exists_payment_eq_iff h, pathPotential_eq_allocation h, pathPotential_eq_allocation h]

/-- Revenue equivalence with a fixed anchor is a zero round-trip test over attained outcomes. -/
theorem existsUnique_payment_iff_allocation (h : CyclicallyMonotone v f) (a : T) :
    (∃! p : T → ℝ, (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ∧ p a = 0) ↔
      ∀ x : range f, Quiver.pathPotential (Quiver.Complete.weight (allocationWeight v f))
          ⟨rangeFactorization f a⟩ ⟨x⟩ +
        Quiver.pathPotential (Quiver.Complete.weight (allocationWeight v f))
          ⟨x⟩ ⟨rangeFactorization f a⟩ = 0 := by
  simp only [existsUnique_payment_iff h, pathPotential_eq_allocation h]
  constructor
  · rintro H ⟨_, t, rfl⟩
    exact H t
  · exact fun H t ↦ H (rangeFactorization f t)

/-- The allocation-graph criterion for revenue equivalence (Heydenreich et al., Theorem 1).
No distinguished anchor or inhabitedness assumption is needed. -/
theorem forall_payment_eq_add_const_iff_allocation (h : CyclicallyMonotone v f) :
    (∀ p q : T → ℝ, (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) →
        (∀ t s, v t (f s) - q s ≤ v t (f t) - q t) → ∃ c, ∀ t, p t = q t + c) ↔
      ∀ x y : range f,
        Quiver.pathPotential (Quiver.Complete.weight (allocationWeight v f)) ⟨x⟩ ⟨y⟩ =
          -Quiver.pathPotential (Quiver.Complete.weight (allocationWeight v f)) ⟨y⟩ ⟨x⟩ := by
  constructor
  · rintro H ⟨_, s, rfl⟩ ⟨_, t, rfl⟩
    have he := (forall_payment_eq_add_const_iff h s).1 H t
    rw [pathPotential_eq_allocation h, pathPotential_eq_allocation h] at he
    exact eq_neg_of_add_eq_zero_left he
  · intro H
    rcases isEmpty_or_nonempty T with hT | hT
    · exact fun _ _ _ _ ↦ ⟨0, fun t ↦ isEmptyElim t⟩
    obtain ⟨a⟩ := hT
    refine (forall_payment_eq_add_const_iff h a).2 fun t ↦ ?_
    rw [pathPotential_eq_allocation h, pathPotential_eq_allocation h, H, neg_add_cancel]

end MathEconLib.Mechanism.DirectMechanism.Quasilinear

end

end
