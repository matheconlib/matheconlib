/-
Copyright (c) 2026 Arthur Freitas Ramos, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Bo Cowgill
-/
module

public import MathEconLib.Matching.Contracts.ManyToOne
public import MathEconLib.Mechanism.Core.OrdinalGroupStrategyProofness

/-!
# Proposer-side group strategy-proofness

Sellers are the unit-demand proposers, as in `MathEconLib.Matching.Contracts.ManyToOne`. A
proposer mechanism fixes contract endpoints and accepting-side (buyer) choices and maps every
profile of strict seller reports to a set of contracts. A report is a strict preference over the
seller's own contracts and the outside option, in the representation used by
`Market.ofSellerPreferences`; `ProposerMechanism.market` is the market at a report profile.

A seller's assignment is her contract in the outcome, or the outside option `none` if she has no
contract there. On a many-to-one feasible outcome this contract is unique.

## Incentive conventions

All comparisons are restricted to a stated domain `D` of admissible report profiles. Fix a true
profile `P ∈ D`, a coalition `T` of sellers and a deviation `P' ∈ D` agreeing with `P` outside `T`.
Members of `T` may keep their true reports. Each member compares her assignments at `P` and `P'`
using her true preference `P s`; reports of sellers outside `T` are arbitrary and fixed.

* **Weak group strategy-proofness** (`WeakGroupStrategyProofOn`): no such deviation by a nonempty
  coalition makes every member strictly better off.
* **Strong group strategy-proofness** (`StrongGroupStrategyProofOn`): no such deviation makes every
  member weakly better off and at least one member strictly better off. Some papers call this
  *strict* group strategy-proofness.
* **Strategy-proofness** (`StrategyProofOn`): the unilateral convention of the proposer
  incentive roadmap. The reference profile combines the other sellers' reports with the deviating
  seller's true preference, and a misreport `r` yields `Function.update P s r`.

“Weak” refers to the coalitional requirement; reports remain strict preferences.

## Main definitions

* `SellerPreferenceProfile`: strict seller reports over own contracts and the outside option.
* `Market.sellerAssignment`: a seller's contract in an outcome, or the outside option.
* `ProposerMechanism`, `ProposerMechanism.market`, `ProposerMechanism.assignment`.
* `ProposerMechanism.FeasibleOn`: many-to-one feasibility at every admissible profile.
* `ProposerMechanism.WeakGroupStrategyProofOn`, `ProposerMechanism.StrongGroupStrategyProofOn`,
  `ProposerMechanism.StrategyProofOn`.

## Main statements

* `Market.sellerAssignment_injOn`: seller assignments determine a many-to-one feasible outcome.
* `ProposerMechanism.StrongGroupStrategyProofOn.weakGroupStrategyProofOn`: strong group
  strategy-proofness implies weak group strategy-proofness.
* `ProposerMechanism.StrongGroupStrategyProofOn.outcome_eq_of_unilateral`: in a feasible,
  strongly group strategy-proof mechanism, a unilateral report change that preserves the
  reporting seller's assignment preserves the entire outcome.
* `ProposerMechanism.strategyProofOn_iff_singleton`: strategy-proofness is the singleton-coalition
  case of the coalitional deviation convention.
* `ProposerMechanism.WeakGroupStrategyProofOn.strategyProofOn`: weak group strategy-proofness
  implies strategy-proofness.

`MathEconLibExamples.Matching.WeakGroupStrategyProofness` gives a feasible two-seller mechanism
that is weakly group strategy-proof on all strict report profiles but not strongly group
strategy-proof. The Hatfield–Kojima theorem for the seller-optimal stable mechanism is not
formalized here.

## References

John William Hatfield and Fuhito Kojima (2009), *Group incentive compatibility for matching with
contracts*, Games and Economic Behavior **67**(2), 745–749.
https://doi.org/10.1016/j.geb.2009.01.007
-/

@[expose] public section

namespace MathEconLib.Matching

open MathEconLib.Choice

variable {B S X : Type*}

/-- A profile of strict seller reports. Seller `s` ranks her own contracts and the outside option
`none`; higher alternatives are better. -/
abbrev SellerPreferenceProfile (seller : X → S) : Type _ :=
  ∀ s, LinearOrder (Option {x : X // seller x = s})

namespace Market

open Classical in
/-- Seller `s`'s **assignment** in `A`: one of her contracts in `A`, or the outside option `none`
if she has none. On a many-to-one feasible outcome the contract is unique
(`sellerAssignment_eq_some`). -/
noncomputable def sellerAssignment (seller : X → S) (A : Set X) (s : S) :
    Option {x : X // seller x = s} :=
  if h : ∃ x ∈ A, seller x = s then some ⟨h.choose, h.choose_spec.2⟩ else none

/-- A seller is unassigned exactly when the outcome contains none of her contracts. -/
theorem sellerAssignment_eq_none_iff (seller : X → S) (A : Set X) (s : S) :
    sellerAssignment seller A s = none ↔ ∀ x ∈ A, seller x ≠ s := by
  unfold sellerAssignment
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    obtain ⟨x, hx, hxs⟩ := h
    exact ⟨x, hx, hxs⟩
  · simpa using h

/-- On a feasible outcome, a seller's assignment is her unique contract there. -/
theorem sellerAssignment_eq_some {seller : X → S} {A : Set X} (hA : Set.InjOn seller A)
    {s : S} (x : {x : X // seller x = s}) (hx : (x : X) ∈ A) :
    sellerAssignment seller A s = some x := by
  have h : ∃ y ∈ A, seller y = s := ⟨x, hx, x.property⟩
  unfold sellerAssignment
  simp only [h, ↓reduceDIte]
  exact congrArg some (Subtype.ext (hA h.choose_spec.1 hx
    (h.choose_spec.2.trans x.property.symm)))

private theorem mem_of_sellerAssignment_eq_some {seller : X → S} {A : Set X} {s : S}
    {x : {x : X // seller x = s}} (h : sellerAssignment seller A s = some x) :
    (x : X) ∈ A := by
  classical
  unfold sellerAssignment at h
  split_ifs at h with hA
  have hx := congrArg Subtype.val (Option.some.inj h)
  rw [← hx]
  exact hA.choose_spec.1

/-- Seller assignments determine the contract set when each seller has at most one contract. -/
theorem sellerAssignment_injOn (seller : X → S) :
    Set.InjOn (sellerAssignment seller) {A : Set X | Set.InjOn seller A} := by
  intro A hA B hB h
  have subset {U V : Set X} (hU : Set.InjOn seller U)
      (he : sellerAssignment seller U = sellerAssignment seller V) : U ⊆ V := by
    intro x hx
    let c : {y : X // seller y = seller x} := ⟨x, rfl⟩
    have hsome := sellerAssignment_eq_some hU c hx
    rw [he] at hsome
    exact mem_of_sellerAssignment_eq_some hsome
  exact le_antisymm (subset hA h) (subset hB h.symm)

end Market

/-- A **proposer mechanism**: fixed contract endpoints and buyer choices, and an outcome for
every profile of strict seller reports. The buyer choices are those of `market P`; the outcome
need not be stable. -/
structure ProposerMechanism (B S X : Type*) where
  /-- The buyer of a contract. -/
  buyer : X → B
  /-- The seller (proposer) of a contract. -/
  seller : X → S
  /-- Buyer `b`'s fixed choice function on contracts. -/
  choiceB : B → ChoiceFunction X
  /-- Support: buyers choose only contracts they buy. -/
  buyer_eq_of_mem : ∀ ⦃b Y x⦄, x ∈ choiceB b Y → buyer x = b
  /-- The contracts selected at a seller report profile. -/
  outcome : SellerPreferenceProfile seller → Set X

namespace ProposerMechanism

variable (Φ : ProposerMechanism B S X)

/-- The market with the fixed buyer choices and seller choices induced by the profile `P`. -/
def market (P : SellerPreferenceProfile Φ.seller) : Market B S X :=
  Market.ofSellerPreferences Φ.buyer Φ.seller Φ.choiceB Φ.buyer_eq_of_mem P

/-- Seller `s`'s assignment at the report profile `P`. -/
noncomputable def assignment (P : SellerPreferenceProfile Φ.seller) (s : S) :
    Option {x : X // Φ.seller x = s} :=
  Market.sellerAssignment Φ.seller (Φ.outcome P) s

/-- The mechanism returns a many-to-one feasible outcome at every admissible profile.

The incentive predicates below do not include feasibility. When stating incentive results for a
matching mechanism, establish `FeasibleOn D` separately. Without it, `assignment` picks one of a
seller's contracts, so a constant outcome that gives a seller two contracts satisfies all three
predicates. Feasibility makes the picked contract her unique assignment. -/
def FeasibleOn (D : Set (SellerPreferenceProfile Φ.seller)) : Prop :=
  ∀ P ∈ D, (Φ.market P).ManyToOneFeasible (Φ.outcome P)

/-- **Weak group strategy-proofness** on `D`. For every admissible true profile `P`, nonempty
coalition `T` and admissible `P'` agreeing with `P` outside `T`, some member of `T` does not
strictly prefer her assignment at `P'` to that at `P`, by her true preference `P s`. -/
def WeakGroupStrategyProofOn (D : Set (SellerPreferenceProfile Φ.seller)) : Prop :=
  ∀ P ∈ D, ∀ T : Set S, T.Nonempty → ∀ P' ∈ D, (∀ s ∉ T, P' s = P s) →
    ¬ ∀ s ∈ T, (P s).lt (Φ.assignment P s) (Φ.assignment P' s)

/-- **Strong group strategy-proofness** on `D`. No admissible deviation by a coalition `T`
makes every member weakly better off, by her true preference `P s`, and some member strictly
better off. Members may keep their reports, so an unchanged assignment is a weak improvement. -/
def StrongGroupStrategyProofOn (D : Set (SellerPreferenceProfile Φ.seller)) : Prop :=
  ∀ P ∈ D, ∀ T : Set S, ∀ P' ∈ D, (∀ s ∉ T, P' s = P s) →
    ¬ ((∀ s ∈ T, (P s).le (Φ.assignment P s) (Φ.assignment P' s)) ∧
      ∃ s ∈ T, (P s).lt (Φ.assignment P s) (Φ.assignment P' s))

/-- **Strategy-proofness** on `D`. Fixing the other sellers' reports, no admissible misreport
`r` gives seller `s` an assignment she strictly prefers by her true preference `P s`. -/
def StrategyProofOn [DecidableEq S] (D : Set (SellerPreferenceProfile Φ.seller)) : Prop :=
  ∀ P ∈ D, ∀ s (r : LinearOrder (Option {x : X // Φ.seller x = s})),
    Function.update P s r ∈ D →
      ¬ (P s).lt (Φ.assignment P s) (Φ.assignment (Function.update P s r) s)

variable {Φ} {D : Set (SellerPreferenceProfile Φ.seller)}

/-- Express the weak incentive condition using admissible coalitional deviations. -/
theorem weakGroupStrategyProofOn_iff_coalitionalDeviation :
    Φ.WeakGroupStrategyProofOn D ↔
      ∀ (P P' : SellerPreferenceProfile Φ.seller) (T : Set S), T.Nonempty →
        Mechanism.IsCoalitionalDeviationOn D T P P' →
          ¬ ∀ s ∈ T, (P s).lt (Φ.assignment P s) (Φ.assignment P' s) := by
  constructor
  · intro h P P' T hT hdev
    exact h P hdev.1 T hT P' hdev.2.1 hdev.2.2
  · intro h P hP T hT P' hP' hout
    exact h P P' T hT ⟨hP, hP', hout⟩

/-- Express the strong incentive condition using admissible coalitional deviations. -/
theorem strongGroupStrategyProofOn_iff_coalitionalDeviation :
    Φ.StrongGroupStrategyProofOn D ↔
      ∀ (P P' : SellerPreferenceProfile Φ.seller) (T : Set S),
        Mechanism.IsCoalitionalDeviationOn D T P P' →
          ¬ ((∀ s ∈ T, (P s).le (Φ.assignment P s) (Φ.assignment P' s)) ∧
            ∃ s ∈ T, (P s).lt (Φ.assignment P s) (Φ.assignment P' s)) := by
  constructor
  · intro h P P' T hdev
    exact h P hdev.1 T P' hdev.2.1 hdev.2.2
  · intro h P hP T P' hP' hout
    exact h P P' T ⟨hP, hP', hout⟩

/-- The contracts weak incentive condition is the ordinal condition for seller assignments. -/
theorem weakGroupStrategyProofOn_iff_ordinal :
    Φ.WeakGroupStrategyProofOn D ↔
      Mechanism.WeakGroupStrategyProofOn D Φ.assignment (fun P s ↦ (P s).toPreorder) :=
  weakGroupStrategyProofOn_iff_coalitionalDeviation

/-- The contracts strong incentive condition is the ordinal condition for seller assignments. -/
theorem strongGroupStrategyProofOn_iff_ordinal :
    Φ.StrongGroupStrategyProofOn D ↔
      Mechanism.StrongGroupStrategyProofOn D Φ.assignment (fun P s ↦ (P s).toPreorder) :=
  strongGroupStrategyProofOn_iff_coalitionalDeviation

/-- Strong group strategy-proofness implies weak group strategy-proofness. -/
theorem StrongGroupStrategyProofOn.weakGroupStrategyProofOn
    (h : Φ.StrongGroupStrategyProofOn D) : Φ.WeakGroupStrategyProofOn D :=
  weakGroupStrategyProofOn_iff_ordinal.mpr
    (strongGroupStrategyProofOn_iff_ordinal.mp h).weakGroupStrategyProofOn

private theorem not_lt_of_unchanged_deviator_assignment
    (h : Φ.StrongGroupStrategyProofOn D) {P P' : SellerPreferenceProfile Φ.seller} {s t : S}
    (hdev : Mechanism.IsCoalitionalDeviationOn D {s} P P')
    (hs : Φ.assignment P s = Φ.assignment P' s) :
    ¬ (P t).lt (Φ.assignment P t) (Φ.assignment P' t) := by
  intro hgain
  have hpair : Mechanism.IsCoalitionalDeviationOn D {s, t} P P' := by
    refine ⟨hdev.1, hdev.2.1, fun i hi ↦ hdev.2.2 i ?_⟩
    intro his
    exact hi (Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp his)))
  refine strongGroupStrategyProofOn_iff_coalitionalDeviation.mp h P P' {s, t} hpair
    ⟨?_, t, by simp, hgain⟩
  intro i hi
  have hmem : i = s ∨ i = t := by simpa using hi
  rcases hmem with hs' | ht'
  · subst i
    rw [hs]
    exact @le_refl _ (P s).toPreorder _
  · subst i
    exact @le_of_lt _ (P t).toPreorder _ _ hgain

/-- Seller assignments satisfy nonbossiness under strong group strategy-proofness. An admissible
unilateral report change that preserves the reporting seller's assignment preserves every seller's
assignment. -/
theorem StrongGroupStrategyProofOn.assignment_eq_of_unilateral
    (h : Φ.StrongGroupStrategyProofOn D) {P P' : SellerPreferenceProfile Φ.seller} {s : S}
    (hdev : Mechanism.IsCoalitionalDeviationOn D {s} P P')
    (hs : Φ.assignment P s = Φ.assignment P' s) : Φ.assignment P = Φ.assignment P' := by
  have hrev : Mechanism.IsCoalitionalDeviationOn D {s} P' P :=
    ⟨hdev.2.1, hdev.1, fun i hi ↦ (hdev.2.2 i hi).symm⟩
  funext t
  by_cases ht : t = s
  · subst t
    exact hs
  · have hf := not_lt_of_unchanged_deviator_assignment (t := t) h hdev hs
    have hr := not_lt_of_unchanged_deviator_assignment (t := t) h hrev hs.symm
    rw [hdev.2.2 t (Set.mem_singleton_iff.not.mpr ht)] at hr
    exact @le_antisymm _ (P t).toPartialOrder _ _
      (@le_of_not_gt _ (P t) _ _ hr) (@le_of_not_gt _ (P t) _ _ hf)

/-- In a feasible, strongly group strategy-proof mechanism, an admissible unilateral report
change that preserves the reporting seller's assignment preserves the whole contract set. -/
theorem StrongGroupStrategyProofOn.outcome_eq_of_unilateral
    (h : Φ.StrongGroupStrategyProofOn D) (hfeas : Φ.FeasibleOn D)
    {P P' : SellerPreferenceProfile Φ.seller} {s : S}
    (hdev : Mechanism.IsCoalitionalDeviationOn D {s} P P')
    (hs : Φ.assignment P s = Φ.assignment P' s) : Φ.outcome P = Φ.outcome P' :=
  Market.sellerAssignment_injOn Φ.seller (hfeas P hdev.1) (hfeas P' hdev.2.1)
    (h.assignment_eq_of_unilateral hdev hs)

variable [DecidableEq S]

/-- The contracts strategy-proofness condition is the ordinal condition for singleton
deviations. -/
theorem strategyProofOn_iff_ordinal :
    Φ.StrategyProofOn D ↔
      Mechanism.SingletonStrategyProofOn D Φ.assignment (fun P s ↦ (P s).toPreorder) :=
  Mechanism.singletonStrategyProofOn_iff_update.symm

/-- Strategy-proofness is the singleton-coalition case of the coalitional convention: a
deviation by `{s}` is exactly a unilateral misreport by `s`. -/
theorem strategyProofOn_iff_singleton :
    Φ.StrategyProofOn D ↔
      ∀ P ∈ D, ∀ s, ∀ P' ∈ D, (∀ t ∉ ({s} : Set S), P' t = P t) →
        ¬ (P s).lt (Φ.assignment P s) (Φ.assignment P' s) := by
  rw [strategyProofOn_iff_ordinal]
  constructor
  · intro h P hP s P' hP' hout
    exact h P P' s ⟨hP, hP', hout⟩
  · intro h P P' s hdev
    exact h P hdev.1 s P' hdev.2.1 hdev.2.2

/-- Weak group strategy-proofness implies strategy-proofness, through singleton coalitions. -/
theorem WeakGroupStrategyProofOn.strategyProofOn (h : Φ.WeakGroupStrategyProofOn D) :
    Φ.StrategyProofOn D :=
  strategyProofOn_iff_ordinal.mpr
    (weakGroupStrategyProofOn_iff_ordinal.mp h).singletonStrategyProofOn

/-- Strong group strategy-proofness implies strategy-proofness. -/
theorem StrongGroupStrategyProofOn.strategyProofOn (h : Φ.StrongGroupStrategyProofOn D) :
    Φ.StrategyProofOn D :=
  h.weakGroupStrategyProofOn.strategyProofOn

end ProposerMechanism

end MathEconLib.Matching
