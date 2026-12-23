/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.ForMathlib.Combinatorics.Quiver.Path.Potential
public import MathEconLib.Mechanism.Core.SolutionConcepts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith

/-!
# Rochet's cyclic monotonicity theorem

An outcome rule can be made dominant-strategy incentive compatible with quasilinear payments
exactly when it is cyclically monotone: around every finite cycle of types, the values lost by
each type when it reports the previous type sum to a nonnegative number. With several agents and
private values the condition is imposed on every agent's slice of the rule, the outcome rule seen
by that agent when the other agents' reports are held fixed.

The types of one agent are the vertices of the complete quiver `Quiver.Complete T`. Its arrow
`s ⟶ t` stands for true type `t` considering the report `s`, and its weight is the value `t`
would lose by that report. Payments make truthful reporting optimal exactly when they are a
potential for these weights, so Rochet's theorem is the complete-quiver case of
`Quiver.hasNoNegativeCycle_iff_exists_potential`. The sufficiency direction fixes an anchor type
and charges each type the infimum of the weights of the paths from the anchor. The direct arrows
to and from the anchor bound these anchored payments, which vanish at the anchor and are the
largest implementing payments that vanish there. No finiteness, countability, continuity or
measurability of type spaces is assumed.

## Main definitions

* `DirectMechanism.Quasilinear.misreportLoss v f s t`: the value type `t` loses by reporting `s`.
* `DirectMechanism.Quasilinear.CyclicallyMonotone v f`: Rochet's condition for one agent.
* `DirectMechanism.Quasilinear.SliceCyclicallyMonotone v f`: every agent's slice is cyclically
  monotone.
* `DirectMechanism.Quasilinear.WeaklyMonotone v f`: the two-cycle case of Rochet's condition.
* `DirectMechanism.Quasilinear.SliceWeaklyMonotone v f`: every agent's slice is weakly monotone.
* `DirectMechanism.Quasilinear.rochet v f a`: the outcome rule `f` with Rochet transfers anchored
  at the report profile `a`.

## Main statements

* `DirectMechanism.Quasilinear.exists_payment_iff_cyclicallyMonotone`: Rochet's theorem for one
  agent.
* `DirectMechanism.Quasilinear.scalar_cyclicallyMonotone_iff_monotone`: with linear scalar values,
  cyclic monotonicity is equivalent to monotonicity of the quantity rule.
* `DirectMechanism.Quasilinear.scalar_exists_payment_iff_monotone`: nondecreasing quantity rules
  are exactly those that admit truthful payments in the linear scalar model.
* `DirectMechanism.Quasilinear.exists_isDSIC_iff_sliceCyclicallyMonotone`: Rochet's theorem for
  the library's dominant-strategy incentive compatibility under private values.
* `DirectMechanism.IsDSIC.sliceWeaklyMonotone`: the outcome rule of a DSIC mechanism
  is slice weakly monotone. `SliceCyclicallyMonotone.sliceWeaklyMonotone` gives the same
  conclusion from Rochet's condition.
* `DirectMechanism.Quasilinear.isDSIC_rochet`: anchored Rochet transfers implement every
  slice-cyclically monotone rule.
* `DirectMechanism.Quasilinear.payment_sub_le_payment_rochet`: relative to its payment at the
  anchor report, a DSIC mechanism charges no more than the Rochet payment for its outcome rule.
* `DirectMechanism.Quasilinear.payment_le_payment_rochet`: DSIC payments that vanish at the
  anchor never exceed Rochet payments.

## References

Jean-Charles Rochet (1987), *A necessary and sufficient condition for rationalizability in a
quasi-linear context*, *Journal of Mathematical Economics* **16**(2), 191–200.
[DOI: 10.1016/0304-4068(87)90007-3](https://doi.org/10.1016/0304-4068(87)90007-3).

## Implementation notes

The development is ported from the standalone formalization at
https://github.com/Arthur742Ramos/rochet-cyclic-monotonicity-lean (commit `88171ba`), which
represents cycles of types as lists. The payment convention is the library's: transfers are
received by agents and payments are their negatives.

## Tags

mechanism design, cyclic monotonicity, implementability, dominant-strategy incentive
compatibility, quasilinear utility
-/

@[expose] public section

namespace MathEconLib.Mechanism

namespace DirectMechanism

namespace Quasilinear

section OneAgent

variable {T O : Type*}

/-- The value type `t` loses under outcome rule `f` by reporting `s` instead of `t`. It weighs the
arrow `s ⟶ t` of the complete quiver on `T`, which stands for true type `t` considering the report
`s`. Under payments `p`, truthful reporting gives type `t` a utility surplus over reporting `s` of
`misreportLoss v f s t - (p t - p s)`. -/
def misreportLoss (v : T → O → ℝ) (f : T → O) (s t : T) : ℝ :=
  v t (f t) - v t (f s)

/-- Payments make truthful reporting optimal exactly when they satisfy the arrow constraints of
the misreport losses: `p t - p s ≤ misreportLoss v f s t` for every true type `t` and report
`s`. -/
theorem truthful_iff_sub_le_misreportLoss (v : T → O → ℝ) (f : T → O) (p : T → ℝ) :
    (∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ↔
      ∀ s t, p t - p s ≤ misreportLoss v f s t := by
  constructor
  · intro h s t
    have := h t s
    rw [misreportLoss]
    linarith
  · intro h t s
    have := h s t
    rw [misreportLoss] at this
    linarith

/-- Rochet's condition for one agent with own-type values `v` facing outcome rule `f`: around
every finite cycle of types the misreport losses sum to a nonnegative number. The cycles are the
closed paths of the complete quiver on `T`, whose arrow `s ⟶ t` weighs `misreportLoss v f s t`. -/
def CyclicallyMonotone (v : T → O → ℝ) (f : T → O) : Prop :=
  Quiver.HasNoNegativeCycle (Quiver.Complete.weight (misreportLoss v f))

/-- **Rochet's theorem** for one agent: some payments make truthful reporting optimal exactly
when the outcome rule is cyclically monotone. -/
theorem exists_payment_iff_cyclicallyMonotone (v : T → O → ℝ) (f : T → O) :
    (∃ p : T → ℝ, ∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ↔ CyclicallyMonotone v f := by
  rw [CyclicallyMonotone,
    Quiver.hasNoNegativeCycle_iff_exists_potential Quiver.Complete.isStronglyConnected]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨fun t ↦ p t.as, fun {s t} _ ↦ (truthful_iff_sub_le_misreportLoss v f p).1 hp s.as t.as⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨fun t ↦ φ ⟨t⟩, (truthful_iff_sub_le_misreportLoss v f _).2 fun s t ↦
      hφ (s := ⟨s⟩) (t := ⟨t⟩) ()⟩

/-- Weak monotonicity for one agent: around every two-cycle of types the misreport losses sum to
a nonnegative number. It is the two-cycle case of `CyclicallyMonotone`. -/
def WeaklyMonotone (v : T → O → ℝ) (f : T → O) : Prop :=
  ∀ s t, 0 ≤ misreportLoss v f s t + misreportLoss v f t s

/-- Weak monotonicity in difference form: if report `s` yields `f s` and report `t` yields `f t`,
then type `t` gains at least as much as type `s` from moving the outcome from `f s` to `f t`. -/
theorem weaklyMonotone_iff (v : T → O → ℝ) (f : T → O) :
    WeaklyMonotone v f ↔ ∀ s t, v s (f t) - v s (f s) ≤ v t (f t) - v t (f s) := by
  refine forall₂_congr fun s t ↦ ?_
  rw [misreportLoss, misreportLoss]
  constructor <;> intro h <;> linarith

/-- Payments that make truthful reporting optimal force weak monotonicity: adding the arrow
constraints of a two-cycle cancels the payments. -/
theorem weaklyMonotone_of_truthful {v : T → O → ℝ} {f : T → O} (p : T → ℝ)
    (hp : ∀ t s, v t (f s) - p s ≤ v t (f t) - p t) : WeaklyMonotone v f := by
  intro s t
  have h := (truthful_iff_sub_le_misreportLoss v f p).1 hp
  linarith [h s t, h t s]

/-- Cyclic monotonicity implies weak monotonicity. -/
theorem CyclicallyMonotone.weaklyMonotone {v : T → O → ℝ} {f : T → O}
    (h : CyclicallyMonotone v f) : WeaklyMonotone v f := by
  obtain ⟨p, hp⟩ := (exists_payment_iff_cyclicallyMonotone v f).2 h
  exact weaklyMonotone_of_truthful p hp

end OneAgent

section Scalar

open scoped BigOperators

/-- Enumerate the vertices from the start to the end of a path and sum the corresponding edge
weights. -/
private theorem exists_vertices_addWeightOfEPs_eq_sum {V : Type*} [Quiver V]
    (w : V → V → ℝ) {a b : V} (p : Quiver.Path a b) :
    ∃ vertices : Fin (p.length + 1) → V, vertices 0 = a ∧ vertices (Fin.last _) = b ∧
      p.addWeightOfEPs w = ∑ i : Fin p.length, w (vertices i.castSucc) (vertices i.succ) := by
  induction p with
  | nil =>
    refine ⟨fun _ ↦ a, rfl, rfl, ?_⟩
    change (Quiver.Path.nil : Quiver.Path a a).addWeightOfEPs w = ∑ _ : Fin 0, w a a
    simp [Quiver.Path.addWeightOfEPs_nil]
  | @cons b c p e ih =>
    obtain ⟨vertices, hfirst, hlast, hsum⟩ := ih
    let allVertices : Fin (p.length + 1 + 1) → V := Fin.snoc vertices c
    refine ⟨allVertices, ?_, Fin.snoc_last _ _, ?_⟩
    · change allVertices 0 = a
      simpa only [allVertices, Fin.snoc_apply_zero] using hfirst
    · change (p.cons e).addWeightOfEPs w =
        ∑ i : Fin (p.length + 1), w (allVertices i.castSucc) (allVertices i.succ)
      rw [Quiver.Path.addWeightOfEPs_cons, hsum, Fin.sum_univ_castSucc]
      simp only [allVertices, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
        hlast]

private theorem cycle_vertices_rotate {V : Type*} {n : ℕ} (vertices : Fin (n + 1) → V)
    (hcycle : vertices (Fin.last n) = vertices 0) (i : Fin n) :
    vertices i.succ = vertices (finRotate n i).castSucc := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.succ_last, finRotate_last, Fin.castSucc_zero] using hcycle
    · rw [show finRotate (n + 1) j.castSucc = j.succ from finRotate_of_lt j.isLt,
        Fin.succ_castSucc]

variable {T : Type*} [LinearOrder T]

/-- Suppose type `t` values quantity `q` at `value t * q`, where `value` is an order embedding
into the reals. A quantity rule is cyclically monotone exactly when it is nondecreasing. -/
theorem scalar_cyclicallyMonotone_iff_monotone (value : T ↪o ℝ) (quantity : T → ℝ) :
    CyclicallyMonotone (fun t q ↦ value t * q) quantity ↔ Monotone quantity := by
  constructor
  · intro h s t hst
    obtain ⟨p, hp⟩ := (exists_payment_iff_cyclicallyMonotone _ _).2 h
    by_contra! hq
    have hv := value.strictMono (lt_of_le_of_ne hst fun he ↦ hq.ne (congrArg quantity he).symm)
    nlinarith [hp s t, hp t s, mul_pos (sub_pos.mpr hv) (sub_pos.mpr hq)]
  · intro hq a p
    let w : Quiver.Complete T → Quiver.Complete T → ℝ :=
      fun s t ↦ misreportLoss (fun t q ↦ value t * q) quantity s.as t.as
    change 0 ≤ p.addWeightOfEPs w
    obtain ⟨vertices, hfirst, hlast, hsum⟩ := exists_vertices_addWeightOfEPs_eq_sum w p
    let types : Fin p.length → T := fun i ↦ (vertices i.castSucc).as
    let next := finRotate p.length
    -- The destination types are the source types shifted by one position around the cycle.
    have hnext (i : Fin p.length) : (vertices i.succ).as = types (next i) :=
      congrArg Quiver.Complete.as (cycle_vertices_rotate vertices (hlast.trans hfirst.symm) i)
    -- Reassigning quantities to the next type on the cycle cannot increase total value.
    have hperm :=
      ((value.monotone.monovary hq).comp_right types).sum_comp_perm_mul_le_sum_mul (σ := next)
    rw [hsum]
    change 0 ≤ ∑ i : Fin p.length,
      (value (vertices i.succ).as * quantity (vertices i.succ).as -
        value (vertices i.succ).as * quantity (types i))
    simp only [hnext, Finset.sum_sub_distrib,
      Equiv.sum_comp next (fun i ↦ value (types i) * quantity (types i))]
    exact sub_nonneg.mpr hperm

/-- In the linear scalar model, payments can make truthful reporting optimal exactly when the
quantity rule is nondecreasing. -/
theorem scalar_exists_payment_iff_monotone (value : T ↪o ℝ) (quantity : T → ℝ) :
    (∃ p : T → ℝ, ∀ t s, value t * quantity s - p s ≤ value t * quantity t - p t) ↔
      Monotone quantity :=
  (exists_payment_iff_cyclicallyMonotone (fun t q ↦ value t * q) quantity).trans
    (scalar_cyclicallyMonotone_iff_monotone value quantity)

end Scalar

section Multiagent

variable {I : Type*} {T : I → Type*} {O : Type*} [DecidableEq I]
  {v : (i : I) → T i → O → ℝ} {f : Profile T → O}

/-- Every agent's slice of `f`, with the other agents' reports held fixed, is cyclically
monotone. -/
def SliceCyclicallyMonotone (v : (i : I) → T i → O → ℝ) (f : Profile T → O) : Prop :=
  ∀ i (r : Profile T), CyclicallyMonotone (v i) fun t ↦ f (Function.update r i t)

/-- Every agent's slice of `f`, with the other agents' reports held fixed, is weakly monotone. -/
def SliceWeaklyMonotone (v : (i : I) → T i → O → ℝ) (f : Profile T → O) : Prop :=
  ∀ i (r : Profile T), WeaklyMonotone (v i) fun t ↦ f (Function.update r i t)

/-- Slice cyclic monotonicity implies slice weak monotonicity. -/
theorem SliceCyclicallyMonotone.sliceWeaklyMonotone (h : SliceCyclicallyMonotone v f) :
    SliceWeaklyMonotone v f :=
  fun i r ↦ (h i r).weaklyMonotone

/-- The outcome rule of a DSIC mechanism under private values is slice weakly monotone. -/
theorem _root_.MathEconLib.Mechanism.DirectMechanism.IsDSIC.sliceWeaklyMonotone
    {M : DirectMechanism I T O} (hM : IsDSIC (.ofPrivate v) M) :
    SliceWeaklyMonotone v M.outcome :=
  fun i r ↦ weaklyMonotone_of_truthful _ (hM.slice i r)

/-- The outcome rule `f` with Rochet transfers anchored at the report profile `a`. On each agent's
slice, the agent pays the path potential of the misreport losses from its anchor report `a i`.
By `isDSIC_rochet`, these transfers make every slice-cyclically monotone rule DSIC. -/
noncomputable def rochet (v : (i : I) → T i → O → ℝ) (f : Profile T → O) (a : Profile T) :
    DirectMechanism I T O where
  outcome := f
  transfer i r := -Quiver.pathPotential
    (Quiver.Complete.weight (misreportLoss (v i) fun t ↦ f (Function.update r i t))) ⟨a i⟩ ⟨r i⟩

@[simp] theorem outcome_rochet (v : (i : I) → T i → O → ℝ) (f : Profile T → O) (a : Profile T) :
    (rochet v f a).outcome = f := rfl

theorem payment_rochet (v : (i : I) → T i → O → ℝ) (f : Profile T → O) (a : Profile T) (i : I)
    (r : Profile T) :
    (rochet v f a).payment i r = Quiver.pathPotential
      (Quiver.Complete.weight (misreportLoss (v i) fun t ↦ f (Function.update r i t))) ⟨a i⟩
        ⟨r i⟩ := by
  simp [rochet, Mechanism.payment]

/-- Changing an agent's own report does not change that agent's Rochet payment schedule. -/
theorem payment_rochet_update (v : (i : I) → T i → O → ℝ) (f : Profile T → O) (a : Profile T)
    (i : I) (r : Profile T) (t : T i) :
    (rochet v f a).payment i (Function.update r i t) = Quiver.pathPotential
      (Quiver.Complete.weight (misreportLoss (v i) fun t ↦ f (Function.update r i t))) ⟨a i⟩
        ⟨t⟩ := by
  rw [payment_rochet]
  simp only [Function.update_idem, Function.update_self]

/-- Rochet transfers make every slice-cyclically monotone rule DSIC. -/
theorem isDSIC_rochet (h : SliceCyclicallyMonotone v f) (a : Profile T) :
    IsDSIC (.ofPrivate v) (rochet v f a) := by
  rw [isDSIC_ofPrivate_iff]
  intro i r t
  have he := (h i r).pathPotential_sub_le (a := ⟨a i⟩) (s := ⟨r i⟩) (t := ⟨t⟩)
    (Quiver.Complete.path t [] (a i)) ()
  have hr := payment_rochet v f a i r
  rw [payment_rochet_update, hr, outcome_rochet]
  rw [Quiver.Complete.weight_apply, misreportLoss, Function.update_eq_self] at he
  linarith

/-- Rochet payments vanish when an agent reports its anchor type. -/
theorem payment_rochet_update_anchor (h : SliceCyclicallyMonotone v f) (a r : Profile T)
    (i : I) : (rochet v f a).payment i (Function.update r i (a i)) = 0 := by
  rw [payment_rochet_update]
  exact (h i r).pathPotential_self ⟨a i⟩

/-- The direct arrows to and from the anchor bound Rochet payments on each slice. -/
theorem payment_rochet_bounds (h : SliceCyclicallyMonotone v f) (a r : Profile T) (i : I) :
    -misreportLoss (v i) (fun t ↦ f (Function.update r i t)) (r i) (a i) ≤
        (rochet v f a).payment i r ∧
      (rochet v f a).payment i r ≤
        misreportLoss (v i) (fun t ↦ f (Function.update r i t)) (a i) (r i) := by
  rw [payment_rochet]
  constructor
  · simpa using (h i r).neg_le_pathPotential (Quiver.Complete.path (r i) [] (a i))
  · simpa using (h i r).pathPotential_le (Quiver.Complete.path (r i) [] (a i))
      (Quiver.Complete.path (a i) [] (r i))

/-- Relative to its payment at the anchor report, a DSIC mechanism charges an agent no more than
the Rochet payment for its own outcome rule. -/
theorem payment_sub_le_payment_rochet {M : DirectMechanism I T O}
    (hM : IsDSIC (.ofPrivate v) M) (a : Profile T) (i : I) (r : Profile T) :
    M.payment i r - M.payment i (Function.update r i (a i)) ≤
      (rochet v M.outcome a).payment i r := by
  have hp := (truthful_iff_sub_le_misreportLoss (v i)
    (fun t ↦ M.outcome (Function.update r i t))
    (fun t ↦ M.payment i (Function.update r i t))).1 (hM.slice i r)
  have hle := Quiver.le_pathPotential
    (w := Quiver.Complete.weight (misreportLoss (v i) fun t ↦ M.outcome (Function.update r i t)))
    (φ := fun t ↦ M.payment i (Function.update r i t.as)) (fun {s t} _ ↦ hp s.as t.as)
    (a := ⟨a i⟩) (t := ⟨r i⟩)
  rw [payment_rochet]
  simpa only [Function.update_eq_self] using hle

/-- Rochet payments are the largest implementing payments that vanish at the anchor: a DSIC
mechanism whose payments vanish whenever an agent reports its anchor type charges no more than the
Rochet payments for its own outcome rule. -/
theorem payment_le_payment_rochet {M : DirectMechanism I T O}
    (hM : IsDSIC (.ofPrivate v) M) (a : Profile T)
    (h₀ : ∀ i (r : Profile T), M.payment i (Function.update r i (a i)) = 0)
    (i : I) (r : Profile T) :
    M.payment i r ≤ (rochet v M.outcome a).payment i r := by
  have := payment_sub_le_payment_rochet hM a i r
  rwa [h₀, sub_zero] at this

/-- **Rochet's theorem** for the library's dominant-strategy incentive compatibility under
private values: some transfers make `f` DSIC exactly when every agent's slice of `f` is
cyclically monotone. -/
theorem exists_isDSIC_iff_sliceCyclicallyMonotone (v : (i : I) → T i → O → ℝ)
    (f : Profile T → O) :
    (∃ τ : (i : I) → Profile T → ℝ, IsDSIC (.ofPrivate v) ⟨f, τ⟩) ↔
      SliceCyclicallyMonotone v f := by
  constructor
  · rintro ⟨τ, hτ⟩ i r
    exact (exists_payment_iff_cyclicallyMonotone _ _).1
      ⟨fun t ↦ Mechanism.payment ⟨f, τ⟩ i (Function.update r i t), hτ.slice i r⟩
  · intro h
    rcases isEmpty_or_nonempty (Profile T) with hT | ⟨⟨a⟩⟩
    · exact ⟨fun _ _ ↦ 0, fun _ θ ↦ isEmptyElim θ⟩
    · exact ⟨(rochet v f a).transfer, isDSIC_rochet h a⟩

end Multiagent

end Quasilinear

end DirectMechanism

end MathEconLib.Mechanism

end
