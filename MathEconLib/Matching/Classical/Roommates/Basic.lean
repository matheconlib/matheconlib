/-
Copyright (c) 2026 Frederik Glitzner, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frederik Glitzner, Yuanhongde Wang
-/
module

public import MathEconLib.Preferences.Complete
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.Basic

/-!
# Roommates markets, matchings, and stability

The stable roommates problem is one-sided: a single population `A` of agents,
any two of whom may be matched with each other.

## Scope and conventions

* Each agent `a` has a strict linear order over **all** agents, including `a`
  itself. Larger agents are preferred. The position of `a` in its own order is
  its outside option: agents ranked above `a` are acceptable, agents ranked
  below `a` are unacceptable.
* Acceptability need not be mutual. Individual rationality rules out matching
  an agent to an unacceptable partner. At an individually rational matching,
  a blocking pair consists of agents who find each other acceptable.
* A matching is an involution `μ : A → A`. `μ a = a` means that `a` is
  unmatched; otherwise `μ a` is `a`'s partner, and `μ (μ a) = a` makes the
  partnership mutual.
* Preferences are strict: ties between distinct agents are out of scope.

The classical problem of Gale and Shapley (1962), with complete preference
lists, is the special case in which every agent finds every other agent
acceptable.

This differs from `MarriageMarket`, which represents being single by `none`.
A translation between the two models is not yet formalized.

## Main definitions

* `RoommatesMarket A`: preferences of every agent over all agents.
* `RoommatesMatching A`: involutions on `A`.
* `RoommatesMarket.IsStableMatching`: individual rationality and no blocking
  pair of two distinct agents.
* `RoommatesMarket.preference`: an agent's preference as a shared
  `CompletePreference`.

## References

* David Gale and Lloyd S. Shapley (1962), *College Admissions and the Stability
  of Marriage*, *The American Mathematical Monthly* **69**(1), 9–15.
  [DOI: 10.1080/00029890.1962.11989827](https://doi.org/10.1080/00029890.1962.11989827).
* Jimmy J. M. Tan (1991), *A necessary and sufficient condition for the existence
  of a complete stable matching*, *Journal of Algorithms* **12**(1), 154–178.
  [DOI: 10.1016/0196-6774(91)90028-W](https://doi.org/10.1016/0196-6774(91)90028-W).
* Dan Gusfield and Robert W. Irving (1989), *The Stable Marriage Problem:
  Structure and Algorithms*, MIT Press.
-/

@[expose] public section

namespace MathEconLib.Matching

open Preferences

universe u

/-- A roommates market. Each agent has a strict linear order over all agents,
including itself; "larger" agents are preferred, and the agent's own position is
its outside option of remaining unmatched. -/
structure RoommatesMarket (A : Type u) where
  /-- Agent `a`'s preference over potential roommates (and itself). -/
  pref : A → LinearOrder A

/-- A roommates matching: each agent is assigned a partner (or itself), and
partnerships are mutual. `μ a = a` means that `a` is unmatched. -/
structure RoommatesMatching (A : Type u) where
  /-- The assignment of each agent. -/
  toFun : A → A
  /-- Partnerships are mutual. -/
  involutive : Function.Involutive toFun

namespace RoommatesMatching

variable {A : Type u}

instance : FunLike (RoommatesMatching A) A A where
  coe := toFun
  coe_injective := by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    congr

@[simp] theorem apply_apply (μ : RoommatesMatching A) (a : A) : μ (μ a) = a :=
  μ.involutive a

/-- Two matchings are equal when they assign the same agents. -/
@[ext] theorem ext {μ ν : RoommatesMatching A} (h : ∀ a, μ a = ν a) : μ = ν :=
  DFunLike.ext _ _ h

end RoommatesMatching

namespace RoommatesMarket

variable {A : Type u}
variable (mkt : RoommatesMarket A)


/-! ## Preference relations as data -/

/-- Strict preference of agent `a`: `a` prefers `z` to `y`. -/
def lt (a : A) (y z : A) : Prop :=
  letI := mkt.pref a
  y < z

/-- Weak preference of agent `a`: `a` weakly prefers `z` to `y`. -/
def le (a : A) (y z : A) : Prop :=
  letI := mkt.pref a
  y ≤ z

/-- `b` is acceptable to `a`: `a` prefers `b` to remaining unmatched. -/
def Acceptable (a b : A) : Prop :=
  mkt.lt a a b


/-! ## Stability -/

/-- Individual rationality for agent `a`: its assignment is no worse than
remaining unmatched. -/
def IndividuallyRationalFor (μ : RoommatesMatching A) (a : A) : Prop :=
  mkt.le a a (μ a)

/-- Individual rationality for every agent. -/
def IndividuallyRational (μ : RoommatesMatching A) : Prop :=
  ∀ a, mkt.IndividuallyRationalFor μ a

/-- Agent `a` strictly prefers `b` to its current assignment.

This is only `a`'s condition for blocking; it does not require that `b`
reciprocates. -/
def Blocks (μ : RoommatesMatching A) (a b : A) : Prop :=
  mkt.lt a (μ a) b

/-- Two distinct agents block `μ` if each strictly prefers the other to its
current assignment.
Distinctness is part of the definition: with `a = b` the condition would say
that `a` prefers being single to `μ a`, which is a failure of individual
rationality rather than a blocking pair. See `blocks_self_iff`. -/
def IsBlockingPair (μ : RoommatesMatching A) (a b : A) : Prop :=
  a ≠ b ∧ mkt.Blocks μ a b ∧ mkt.Blocks μ b a

/-- The matching has no blocking pair. -/
def Unblocked (μ : RoommatesMatching A) : Prop :=
  ∀ a b, ¬mkt.IsBlockingPair μ a b

/-- Classical stability: individual rationality and no blocking pair. -/
def IsStableMatching (μ : RoommatesMatching A) : Prop :=
  mkt.IndividuallyRational μ ∧ mkt.Unblocked μ


/-! ### Elementary interfaces -/

/-- Individual rationality in words: the agent is unmatched or matched to an
acceptable partner. -/
theorem individuallyRationalFor_iff_eq_or_acceptable (μ : RoommatesMatching A) (a : A) :
    mkt.IndividuallyRationalFor μ a ↔ μ a = a ∨ mkt.Acceptable a (μ a) := by
  let := mkt.pref a
  exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)

/-- A stable matching is individually rational for every agent. -/
theorem IsStableMatching.individuallyRationalFor {μ : RoommatesMatching A}
    (h : mkt.IsStableMatching μ) (a : A) : mkt.IndividuallyRationalFor μ a :=
  h.1 a

/-- A stable matching has no blocking pair. -/
theorem IsStableMatching.not_isBlockingPair {μ : RoommatesMatching A}
    (h : mkt.IsStableMatching μ) (a b : A) : ¬mkt.IsBlockingPair μ a b :=
  h.2 a b

/-- Blocking is symmetric in the two agents. -/
theorem isBlockingPair_comm {μ : RoommatesMatching A} {a b : A} :
    mkt.IsBlockingPair μ a b ↔ mkt.IsBlockingPair μ b a := by
  constructor <;> exact fun ⟨hne, hab, hba⟩ ↦ ⟨hne.symm, hba, hab⟩

/-- An agent never blocks with its own partner. -/
theorem not_isBlockingPair_apply (μ : RoommatesMatching A) (a : A) :
    ¬mkt.IsBlockingPair μ a (μ a) := by
  let := mkt.pref a
  exact fun ⟨_, h, _⟩ ↦ lt_irrefl (μ a) h

/-- An agent "blocks with itself" exactly when individual rationality fails. -/
theorem blocks_self_iff (μ : RoommatesMatching A) (a : A) :
    mkt.Blocks μ a a ↔ ¬mkt.IndividuallyRationalFor μ a := by
  let := mkt.pref a
  exact not_le.symm


/-! ## Shared preference interface

Bridges are stated for single agents and pairs; matching-level notions follow
by quantifying over them. -/

/-- Agent `a`'s preference over potential roommates (and itself), viewed as a
complete preference of the shared preference API. It has no ties between
distinct agents. -/
def preference (a : A) : CompletePreference A :=
  CompletePreference.ofLinearOrder (mkt.pref a)

/-- An agent's preference has no ties between distinct agents. -/
instance (a : A) : Std.Antisymm (mkt.preference a).le :=
  inferInstanceAs (Std.Antisymm (CompletePreference.ofLinearOrder (mkt.pref a)).le)

/-- Agent `a`'s weak preference is the weak comparison of its shared preference. -/
theorem le_iff_preference_le (a y z : A) :
    mkt.le a y z ↔ y ≼[mkt.preference a] z :=
  Iff.rfl

/-- Agent `a`'s strict preference is the strict comparison of its shared preference. -/
theorem lt_iff_preference_lt (a y z : A) :
    mkt.lt a y z ↔ y ≺[mkt.preference a] z := by
  let := mkt.pref a
  exact lt_iff_le_not_ge

/-- `b` is acceptable to `a` exactly when `a` strictly prefers `b` to remaining
unmatched. -/
theorem acceptable_iff_preference_lt (a b : A) :
    mkt.Acceptable a b ↔ a ≺[mkt.preference a] b :=
  mkt.lt_iff_preference_lt a a b

/-- Individual rationality for `a`: `a` weakly prefers its assignment to remaining
unmatched. -/
theorem individuallyRationalFor_iff_preference_le (μ : RoommatesMatching A) (a : A) :
    mkt.IndividuallyRationalFor μ a ↔ a ≼[mkt.preference a] μ a :=
  mkt.le_iff_preference_le a a (μ a)

/-- `a`'s blocking condition: `a` strictly prefers `b` to its assignment. -/
theorem blocks_iff_preference_lt (μ : RoommatesMatching A) (a b : A) :
    mkt.Blocks μ a b ↔ μ a ≺[mkt.preference a] b :=
  mkt.lt_iff_preference_lt a (μ a) b

/-- A blocking pair: two distinct agents who each strictly prefer the other to
their assignments. -/
theorem isBlockingPair_iff_ne_and_preference_lt (μ : RoommatesMatching A) (a b : A) :
    mkt.IsBlockingPair μ a b ↔
      a ≠ b ∧ μ a ≺[mkt.preference a] b ∧ μ b ≺[mkt.preference b] a :=
  and_congr_right' (and_congr (mkt.blocks_iff_preference_lt μ a b)
    (mkt.blocks_iff_preference_lt μ b a))


/-! ## Decidability -/

section Decide

variable [Fintype A] [DecidableEq A]

instance : DecidablePred mkt.IsStableMatching := by
  intro μ
  unfold IsStableMatching IndividuallyRational IndividuallyRationalFor
  unfold Unblocked IsBlockingPair Blocks
  unfold le lt
  infer_instance

end Decide

/-! ## Symmetric pair priorities

For the finite symmetric-utility motivation, see José Alvaro Rodrigues Neto (2006),
*Representing Roommates' Preferences with Symmetric Utilities*, Banco Central do Brasil
[Working Paper 105](https://bcb.gov.br/content/publicacoes/WorkingPaperSeries/wps105.pdf),
§§2–3 and footnote 4. We use well-founded priorities on mutually acceptable pairs
instead of representing the whole profile. We do not prove a representation theorem.
-/

-- A pair is selected if it is eligible and neither endpoint has a better selected
-- partner. The rank bounds in the recursion can be dropped on eligible pairs.
private theorem existsUnique_pairSelection {R : Type*} [LT R] [WellFoundedLT R]
    (eligible : A → A → Prop) (hs : ∀ a b, eligible a b → eligible b a)
    (rank : A → A → R) (hsymm : ∀ a b, eligible a b → rank a b = rank b a)
    (hbetter : ∀ a b c, eligible a b → eligible a c → mkt.lt a b c → rank a c < rank a b) :
    ∃! S : A → A → Prop, ∀ a b, S a b ↔ eligible a b ∧
      (∀ c, mkt.lt a b c → ¬S a c) ∧ (∀ c, mkt.lt b a c → ¬S b c) := by
  let r := InvImage (· < ·) (fun p : A × A ↦ rank p.1 p.2)
  have wf : WellFounded r := InvImage.wf _ wellFounded_lt
  let step (p : A × A) (prev : ∀ q, r q p → Prop) : Prop :=
    eligible p.1 p.2 ∧
      (∀ c, mkt.lt p.1 p.2 c → ∀ h : r (p.1, c) p, ¬prev (p.1, c) h) ∧
      (∀ c, mkt.lt p.2 p.1 c → ∀ h : r (p.2, c) p, ¬prev (p.2, c) h)
  let S (a b : A) := wf.fix (C := fun _ ↦ Prop) step (a, b)
  have eqn (a b : A) : S a b ↔ eligible a b ∧
      (∀ c, mkt.lt a b c → r (a, c) (a, b) → ¬S a c) ∧
      (∀ c, mkt.lt b a c → r (b, c) (a, b) → ¬S b c) :=
    Iff.of_eq (wf.fix_eq (C := fun _ ↦ Prop) step (a, b))
  have left (a b c : A) (hab : eligible a b) (hac : eligible a c) (h : mkt.lt a b c) :
      r (a, c) (a, b) := hbetter a b c hab hac h
  have right (a b c : A) (hab : eligible a b) (hbc : eligible b c) (h : mkt.lt b a c) :
      r (b, c) (a, b) := by
    change rank b c < rank a b
    rw [hsymm a b hab]
    exact hbetter b a c (hs a b hab) hbc h
  refine ⟨S, ?_, ?_⟩
  · intro a b
    rw [eqn a b]
    constructor
    · rintro ⟨hab, ha, hb⟩
      exact ⟨hab, fun c h hc ↦ ha c h (left a b c hab ((eqn a c).mp hc).1 h) hc,
        fun c h hc ↦ hb c h (right a b c hab ((eqn b c).mp hc).1 h) hc⟩
    · exact fun ⟨hab, ha, hb⟩ ↦ ⟨hab, fun c h _ ↦ ha c h, fun c h _ ↦ hb c h⟩
  · intro T hT
    have agree (p : A × A) : T p.1 p.2 ↔ S p.1 p.2 := by
      induction p using wf.induction with
      | h p ih =>
        obtain ⟨a, b⟩ := p
        change T a b ↔ S a b
        rw [hT a b, eqn a b]
        constructor
        · rintro ⟨hab, ha, hb⟩
          exact ⟨hab, fun c h hr hc ↦ ha c h ((ih (a, c) hr).mpr hc),
            fun c h hr hc ↦ hb c h ((ih (b, c) hr).mpr hc)⟩
        · rintro ⟨hab, ha, hb⟩
          refine ⟨hab, ?_, ?_⟩
          · intro c h hc
            have hr := left a b c hab ((hT a c).mp hc).1 h
            exact ha c h hr ((ih (a, c) hr).mp hc)
          · intro c h hc
            have hr := right a b c hab ((hT b c).mp hc).1 h
            exact hb c h hr ((ih (b, c) hr).mp hc)
    exact funext fun a ↦ funext fun b ↦ propext (agree (a, b))

-- Every stable matching satisfies the selection rule on its non-single pairs.
private theorem IsStableMatching.pair_iff {ν : RoommatesMatching A}
    (hν : mkt.IsStableMatching ν) (a b : A) :
    (ν a = b ∧ b ≠ a) ↔ (mkt.Acceptable a b ∧ mkt.Acceptable b a) ∧
      (∀ c, mkt.lt a b c → ¬(ν a = c ∧ c ≠ a)) ∧
      (∀ c, mkt.lt b a c → ¬(ν b = c ∧ c ≠ b)) := by
  constructor
  · rintro ⟨he, hne⟩
    have endpoint {x y : A} (h : ν x = y) (hn : y ≠ x) :
        mkt.Acceptable x y ∧ ∀ c, mkt.lt x y c → ¬(ν x = c ∧ c ≠ x) := by
      let := mkt.pref x
      subst y
      exact ⟨lt_of_le_of_ne (hν.1 x) hn.symm, fun _ hc ht ↦ (ne_of_lt hc) ht.1⟩
    have ha := endpoint he hne
    have hb := endpoint (show ν b = a from he ▸ ν.apply_apply a) hne.symm
    exact ⟨⟨ha.1, hb.1⟩, ha.2, hb.2⟩
  · rintro ⟨⟨hab, hba⟩, ha, hb⟩
    have wants {x y : A} (h : mkt.Acceptable x y)
        (free : ∀ c, mkt.lt x y c → ¬(ν x = c ∧ c ≠ x)) (hne : ν x ≠ y) :
        mkt.Blocks ν x y := by
      let := mkt.pref x
      exact (lt_or_gt_of_ne hne).resolve_right fun k ↦
        free (ν x) k ⟨rfl, (ne_of_lt (lt_trans h k)).symm⟩
    let := mkt.pref a
    have hne : a ≠ b := ne_of_lt hab
    refine ⟨?_, hne.symm⟩
    by_contra h
    have h' : ν b ≠ a := fun e ↦ h (by rw [← e, ν.apply_apply])
    exact hν.2 a b ⟨hne, wants hab ha h, wants hba hb h'⟩

/-- A symmetric priority giving strictly smaller values to better mutually acceptable
partners guarantees exactly one stable roommates matching. Only the priority order
must be well-founded: the population need not be finite, and comparisons involving
being single or an unreciprocated offer impose no ranking constraints. -/
theorem existsUnique_stableMatching_of_symmetric_priority {R : Type*} [LT R] [WellFoundedLT R]
    (rank : A → A → R)
    (hsymm : ∀ a b, mkt.Acceptable a b → mkt.Acceptable b a → rank a b = rank b a)
    (hbetter : ∀ a b c, mkt.Acceptable a b → mkt.Acceptable b a →
      mkt.Acceptable a c → mkt.Acceptable c a → mkt.lt a b c → rank a c < rank a b) :
    ∃! μ : RoommatesMatching A, mkt.IsStableMatching μ := by
  let eligible (a b : A) := mkt.Acceptable a b ∧ mkt.Acceptable b a
  obtain ⟨S, hS, unique⟩ := mkt.existsUnique_pairSelection eligible
    (fun _ _ h ↦ h.symm) rank (fun a b h ↦ hsymm a b h.1 h.2)
    (fun a b c h k ↦ hbetter a b c h.1 h.2 k.1 k.2)
  have symm {a b : A} (h : S a b) : S b a := by
    obtain ⟨hab, ha, hb⟩ := (hS a b).mp h
    exact (hS b a).mpr ⟨hab.symm, hb, ha⟩
  have single {a b c : A} (hb : S a b) (hc : S a c) : b = c := by
    let := mkt.pref a
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact ((hS a b).mp hb).2.1 c hlt hc
    · exact ((hS a c).mp hc).2.1 b hgt hb
  -- Complete the disjoint selected pairs by leaving all other agents single.
  have total (a : A) : ∃ b, S a b ∨ (b = a ∧ ∀ c, ¬S a c) := by
    by_cases h : ∃ b, S a b
    · exact ⟨h.choose, .inl h.choose_spec⟩
    · exact ⟨a, .inr ⟨rfl, fun c hc ↦ h ⟨c, hc⟩⟩⟩
  choose f hf using total
  have assigned {a b : A} (h : S a b) : f a = b :=
    (hf a).elim (fun k ↦ single k h) (fun k ↦ (k.2 b h).elim)
  have inv : Function.Involutive f := by
    intro a
    rcases hf a with h | ⟨h, _⟩
    · exact assigned (symm h)
    · exact (congrArg f h).trans h
  let μ : RoommatesMatching A := ⟨f, inv⟩
  have ir : mkt.IndividuallyRational μ := by
    intro a
    apply (mkt.individuallyRationalFor_iff_eq_or_acceptable μ a).mpr
    exact (hf a).elim (fun h ↦ .inr ((hS a (f a)).mp h).1.1) (fun h ↦ .inl h.1)
  refine ⟨μ, ⟨ir, ?_⟩, ?_⟩
  · have willing {a b : A} (h : mkt.Blocks μ a b) :
        mkt.Acceptable a b ∧ ∀ c, mkt.lt a b c → ¬S a c := by
      let := mkt.pref a
      refine ⟨lt_of_le_of_lt (ir a) h, ?_⟩
      intro c hc hs
      exact (ne_of_lt (lt_trans h hc)) (assigned hs)
    rintro a b ⟨_, ha, hb⟩
    let := mkt.pref a
    exact (ne_of_lt ha) (assigned ((hS a b).mpr
      ⟨⟨(willing ha).1, (willing hb).1⟩, (willing ha).2, (willing hb).2⟩))
  · intro ν hν
    have eq : (fun a b ↦ ν a = b ∧ b ≠ a) = S := unique _ (hν.pair_iff mkt)
    apply RoommatesMatching.ext
    intro a
    by_cases h : ν a = a
    · rcases hf a with hs | ⟨he, _⟩
      · rw [← eq] at hs
        exact hs.1
      · exact h.trans he.symm
    · apply Eq.symm
      apply assigned
      rw [← eq]
      exact ⟨rfl, h⟩

end RoommatesMarket

end MathEconLib.Matching
