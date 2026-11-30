/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.ForMathlib.Combinatorics.WalkPotential
public import MathEconLib.Mechanism.Core.SolutionConcepts

/-!
# Rochet's cyclic monotonicity theorem

An outcome rule can be made dominant-strategy incentive compatible with quasilinear payments
exactly when it is cyclically monotone: around every finite cycle of types, the values lost by
each type when it reports the previous type sum to a nonnegative number. With several agents and
private values the condition is imposed on every agent's slice of the rule, the outcome rule seen
by that agent when the other agents' reports are held fixed.

The sufficiency direction builds payments from shortest walks: fixing an anchor type, each type
pays the infimum of the weights of finite walks from the anchor. These anchored payments vanish at
the anchor, satisfy the two return-edge bounds, and are the largest implementing payments that
vanish there. No finiteness, countability, continuity or measurability of type spaces is assumed.

## Main definitions

* `DirectMechanism.misreportLoss v f s t`: the value type `t` loses by reporting `s`.
* `DirectMechanism.CyclicallyMonotone v f`: Rochet's condition for one agent.
* `DirectMechanism.SliceCyclicallyMonotone v f`: every agent's slice is cyclically monotone.
* `DirectMechanism.rochet v f a`: the outcome rule `f` with Rochet transfers anchored at the
  report profile `a`.

## Main statements

* `DirectMechanism.exists_payment_iff_cyclicallyMonotone`: Rochet's theorem for one agent.
* `DirectMechanism.exists_isDSIC_iff_sliceCyclicallyMonotone`: Rochet's theorem for the library's
  dominant-strategy incentive compatibility under private values.
* `DirectMechanism.isDSIC_rochet`: anchored Rochet transfers implement every slice-cyclically
  monotone rule.
* `DirectMechanism.IsDSIC.payment_le_payment_rochet`: implementing payments that vanish at the
  anchor never exceed Rochet payments.

## References

Jean-Charles Rochet (1987), *A necessary and sufficient condition for rationalizability in a
quasi-linear context*, *Journal of Mathematical Economics* **16**(2), 191–200.
[DOI: 10.1016/0304-4068(87)90007-3](https://doi.org/10.1016/0304-4068(87)90007-3).

## Implementation notes

The development is ported from the standalone formalization at
https://github.com/Arthur742Ramos/rochet-cyclic-monotonicity-lean (commit `88171ba`). The payment
convention is the library's: transfers are received by agents and payments are their negatives.

## Tags

mechanism design, cyclic monotonicity, implementability, dominant-strategy incentive
compatibility, quasilinear utility
-/

@[expose] public section

namespace MathEconLib.Mechanism

namespace DirectMechanism

section OneAgent

variable {T O : Type*}

/-- The value type `t` loses under outcome rule `f` by reporting `s` instead of `t`. -/
def misreportLoss (v : T → O → ℝ) (f : T → O) (s t : T) : ℝ :=
  v t (f t) - v t (f s)

/-- Rochet's condition for one agent with own-type values `v` facing outcome rule `f`: around
every finite cycle of types the misreport losses sum to a nonnegative number. -/
def CyclicallyMonotone (v : T → O → ℝ) (f : T → O) : Prop :=
  HasNoNegativeCycle (misreportLoss v f)

/-- Payments make truthful reporting optimal exactly when they satisfy the edge constraints of
the misreport losses. -/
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

/-- **Rochet's theorem** for one agent: some payments make truthful reporting optimal exactly
when the outcome rule is cyclically monotone. -/
theorem exists_payment_iff_cyclicallyMonotone (v : T → O → ℝ) (f : T → O) :
    (∃ p : T → ℝ, ∀ t s, v t (f s) - p s ≤ v t (f t) - p t) ↔ CyclicallyMonotone v f := by
  simp only [truthful_iff_sub_le_misreportLoss, CyclicallyMonotone,
    hasNoNegativeCycle_iff_exists_potential]

end OneAgent

section Multiagent

variable {I : Type*} {T : I → Type*} {O : Type*} [DecidableEq I]
  {v : (i : I) → T i → O → ℝ} {f : Profile T → O}

/-- Every agent's slice of `f`, with the other agents' reports held fixed, is cyclically
monotone. -/
def SliceCyclicallyMonotone (v : (i : I) → T i → O → ℝ) (f : Profile T → O) : Prop :=
  ∀ i (r : Profile T), CyclicallyMonotone (v i) fun t ↦ f (Function.update r i t)

/-- Under private values, dominant-strategy incentive compatibility compares, for each agent,
each own true type with every own report at fixed reports of the others. -/
theorem isDSIC_ofPrivate_iff (v : (i : I) → T i → O → ℝ) (M : DirectMechanism I T O) :
    IsDSIC (.ofPrivate v) M ↔ ∀ i (r : Profile T) (t : T i),
      v i t (M.outcome r) - M.payment i r ≤
        v i t (M.outcome (Function.update r i t)) - M.payment i (Function.update r i t) := by
  simp only [IsDSIC, QuasilinearEnvironment.utility_eq_value_sub_payment,
    QuasilinearEnvironment.value_ofPrivate]
  constructor
  · intro h i r t
    simpa using h i (Function.update r i t) r
  · intro h i θ r
    exact h i r (θ i)

/-- A DSIC mechanism under private values makes truthful reporting optimal on every slice. -/
theorem IsDSIC.slice {M : DirectMechanism I T O} (hM : IsDSIC (.ofPrivate v) M) (i : I)
    (r : Profile T) (t s : T i) :
    v i t (M.outcome (Function.update r i s)) - M.payment i (Function.update r i s) ≤
      v i t (M.outcome (Function.update r i t)) - M.payment i (Function.update r i t) := by
  simpa using (isDSIC_ofPrivate_iff v M).1 hM i (Function.update r i s) t

/-- Within one DSIC mechanism, two own reports that give the same outcome at fixed reports of the
others carry the same payment. -/
theorem IsDSIC.payment_eq_of_outcome_eq {M : DirectMechanism I T O}
    (hM : IsDSIC (.ofPrivate v) M) (i : I) (r : Profile T) {s t : T i}
    (h : M.outcome (Function.update r i s) = M.outcome (Function.update r i t)) :
    M.payment i (Function.update r i s) = M.payment i (Function.update r i t) := by
  have h₁ := hM.slice i r t s
  have h₂ := hM.slice i r s t
  rw [h] at h₁ h₂
  linarith

/-- The outcome rule `f` with Rochet transfers anchored at the report profile `a`: on each agent's
slice, the agent pays the walk potential of the misreport losses from its anchor report `a i`. -/
noncomputable def rochet (v : (i : I) → T i → O → ℝ) (f : Profile T → O) (a : Profile T) :
    DirectMechanism I T O where
  outcome := f
  transfer i r := -walkPotential (misreportLoss (v i) fun t ↦ f (Function.update r i t)) (a i) (r i)

@[simp] theorem outcome_rochet (v : (i : I) → T i → O → ℝ) (f : Profile T → O) (a : Profile T) :
    (rochet v f a).outcome = f := rfl

theorem payment_rochet (v : (i : I) → T i → O → ℝ) (f : Profile T → O) (a : Profile T) (i : I)
    (r : Profile T) :
    (rochet v f a).payment i r =
      walkPotential (misreportLoss (v i) fun t ↦ f (Function.update r i t)) (a i) (r i) := by
  simp [rochet, Mechanism.payment]

/-- Changing an agent's own report does not change that agent's Rochet payment schedule. -/
theorem payment_rochet_update (v : (i : I) → T i → O → ℝ) (f : Profile T → O) (a : Profile T)
    (i : I) (r : Profile T) (t : T i) :
    (rochet v f a).payment i (Function.update r i t) =
      walkPotential (misreportLoss (v i) fun t ↦ f (Function.update r i t)) (a i) t := by
  rw [payment_rochet]
  simp only [Function.update_idem, Function.update_self]

/-- Rochet transfers make every slice-cyclically monotone rule DSIC. -/
theorem isDSIC_rochet (h : SliceCyclicallyMonotone v f) (a : Profile T) :
    IsDSIC (.ofPrivate v) (rochet v f a) := by
  rw [isDSIC_ofPrivate_iff]
  intro i r t
  have he := (h i r).walkPotential_sub_le (a i) (r i) t
  have hr := payment_rochet v f a i r
  rw [payment_rochet_update, hr, outcome_rochet]
  rw [misreportLoss, Function.update_eq_self] at he
  linarith

/-- Rochet payments vanish when an agent reports its anchor type. -/
theorem payment_rochet_update_anchor (h : SliceCyclicallyMonotone v f) (a r : Profile T)
    (i : I) : (rochet v f a).payment i (Function.update r i (a i)) = 0 := by
  rw [payment_rochet_update]
  exact (h i r).walkPotential_self (a i)

/-- The return-edge and direct-edge bounds on Rochet payments, on each slice. -/
theorem payment_rochet_bounds (h : SliceCyclicallyMonotone v f) (a r : Profile T) (i : I) :
    -misreportLoss (v i) (fun t ↦ f (Function.update r i t)) (r i) (a i) ≤
        (rochet v f a).payment i r ∧
      (rochet v f a).payment i r ≤
        misreportLoss (v i) (fun t ↦ f (Function.update r i t)) (a i) (r i) := by
  rw [payment_rochet]
  exact ⟨(h i r).neg_le_walkPotential (a i) (r i), (h i r).walkPotential_le (a i) (r i)⟩

/-- Rochet payments are the largest implementing payments that vanish at the anchor: any DSIC
mechanism whose payments vanish whenever an agent reports its anchor type charges no more than
the Rochet transfers for its own outcome rule. -/
theorem IsDSIC.payment_le_payment_rochet {M : DirectMechanism I T O}
    (hM : IsDSIC (.ofPrivate v) M) (a : Profile T)
    (h₀ : ∀ i (r : Profile T), M.payment i (Function.update r i (a i)) = 0)
    (i : I) (r : Profile T) :
    M.payment i r ≤ (rochet v M.outcome a).payment i r := by
  have hφ := (truthful_iff_sub_le_misreportLoss (v i)
    (fun t ↦ M.outcome (Function.update r i t))
    (fun t ↦ M.payment i (Function.update r i t))).1 (hM.slice i r)
  have hle := le_walkPotential hφ (a i) (r i)
  rw [payment_rochet]
  simp only [Function.update_eq_self, h₀, sub_zero] at hle
  exact hle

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

end DirectMechanism

end MathEconLib.Mechanism

end
