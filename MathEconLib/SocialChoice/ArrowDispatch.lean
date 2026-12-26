/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.SocialChoice.ArrowNonimposition
public import MathEconLib.SocialChoice.ArrowRepresentation
public import MathEconLib.SocialChoice.ArrowSerial

/-!
# Selecting an Arrow theorem from the stated axioms

`arrow hab hac hbc h₁ h₂` uses the types of both supplied proofs and the profile domain.
The output is inferred, so replacing Pareto by pairwise nonimposition cannot silently
exclude an inverse dictator. Typeclass inference only selects a proof transformation.
The caller proves each economic assumption explicitly.

For finite electorates on strict, weak or mixed profiles, supply Pareto followed by IIA
or binary choice independence. For strict pairwise nonimposition, supply IIA, pairwise
positive association, or global positive association together with IIA. For weak
nonimposition, supply IIA and optionally nonnullity to rule out universal indifference.
On the full weak domain strong Pareto and IIA
determine a priority order with a terminal tie break.

Without a finiteness proof, Pareto and IIA give an equivalence between dictatorship and
a finite winning split. Supplying a winning split works regardless of electorate size.

The named results in the imported modules can also be used independently of this interface.
-/

@[expose] public section
namespace MathEconLib.SocialChoice
open MathEconLib.Preferences

/-- A proof transformation indexed by a triple of alternatives and two explicit premises.
The conclusion is computed from the inputs. No instance supplies a voting axiom. -/
class ArrowMethod {X : Type*} (a b c : X) (H K : Prop) (R : outParam Prop) : Prop where
  /-- Apply the theorem to three distinct alternatives. -/
  apply : a ≠ b → a ≠ c → b ≠ c → H → K → R

variable {N X : Type*} {D : Set (Profile N fun _ => X)} {a b c : X}

/-- Invoke the Arrow theorem matching the two supplied hypotheses. -/
theorem arrow {H K R : Prop} [m : ArrowMethod a b c H K R]
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h₁ : H) (h₂ : K) : R :=
  m.apply hab hac hbc h₁ h₂

section Finite
variable [Finite N] [TripleRich D] {F : SocialWelfareFunction D}

/-- Pareto and pairwise independence, including the mixed strictness domains. -/
instance arrowPreference : ArrowMethod a b c (IsPareto F) (IsIIA F) (IsDictatorial F) where
  apply := TripleRich.isDictatorial

/-- Pairwise maximizer sets convey both directions of the weak comparison. -/
instance arrowChoice : ArrowMethod a b c (IsPareto F) (IsBinaryChoiceIndependent F)
    (IsDictatorial F) where
  apply hab hac hbc hp hi :=
    TripleRich.isDictatorial hab hac hbc hp (isBinaryChoiceIndependent_iff_isIIA.mp hi)

/-- Nonimposition alone leaves open which sign of dictatorship applies. -/
instance arrowNonimposition : ArrowMethod a b c (IsPairwiseNonimposed F) (IsIIA F)
    (IsDictatorial F ∨ IsInverselyDictatorial F) where
  apply hab hac hbc hn hi :=
    isDictatorial_or_isInverselyDictatorial_of_isIIA_of_pairwiseNonimposed hab hac hbc hi hn

/-- With only weak comparisons attainable the rule can also tie every pair. -/
instance arrowWeak [PairAmalgamation D] : ArrowMethod a b c (IsWeaklyNonimposed F) (IsIIA F)
    (IsUniversallyIndifferent F ∨ IsDictatorial F ∨ IsInverselyDictatorial F) where
  apply := indifferent_or_dictatorial_or_inverselyDictatorial_of_weaklyNonimposed_of_isIIA

/-- Attaining each weak comparison suffices if some social comparison is strict. -/
instance arrowWeakNonimposition [PairAmalgamation D] : ArrowMethod a b c (IsWeaklyNonimposed F)
    (IsNonNull F ∧ IsIIA F) (IsDictatorial F ∨ IsInverselyDictatorial F) where
  apply hab hac hbc hn h :=
    isDictatorial_or_isInverselyDictatorial_of_isIIA_of_weaklyNonimposed_of_nonNull
      hab hac hbc h.2 hn h.1

/-- Pairwise positive association already supplies independence. -/
instance arrowPairwise : ArrowMethod a b c (IsPairwiseNonimposed F)
    (IsPairwisePositiveAssociation F) (IsDictatorial F) where
  apply := isDictatorial_of_nonimposition_of_pairwisePositiveAssociation

/-- With global raising, independence is a separate premise. -/
instance arrowRaising [TopRaisingRich D] : ArrowMethod a b c (IsPairwiseNonimposed F)
    (IsPositiveAssociation F ∧ IsIIA F) (IsDictatorial F) where
  apply hab hac hbc hn h :=
    isDictatorial_of_nonimposition_of_positiveAssociation_of_isIIA hab hac hbc hn h.1 h.2

end Finite

/-- A finite winning split on this pair suffices for an arbitrary electorate. -/
instance arrowFiniteWitness [TripleRich D] {F : SocialWelfareFunction D} :
    ArrowMethod a b c (IsPareto F) (IsIIA F ∧ HasFiniteWinningSplit F a b)
      (IsDictatorial F) where
  apply hab hac hbc hp h := (isDictatorial_iff_hasFiniteWinningSplit hab hac hbc hp h.1).2 h.2

/-- When finiteness is unavailable, give the exact criterion. The finite method has
priority whenever the caller has a proof of finiteness. -/
instance (priority := low) arrowCriterion [TripleRich D] {F : SocialWelfareFunction D} :
    ArrowMethod a b c (IsPareto F) (IsIIA F)
      (IsDictatorial F ↔ HasFiniteWinningSplit F a b) where
  apply := isDictatorial_iff_hasFiniteWinningSplit

section Serial
variable [Finite N] {F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X))}

/-- The first voter with a strict ranking decides. A fixed preference resolves universal ties. -/
instance arrowPriority : ArrowMethod a b c (IsStrongPareto F) (IsIIA F)
    (IsSeriallyDictatorialWithTieBreak F) where
  apply := isSeriallyDictatorialWithTieBreak_of_isStrongPareto_of_isIIA

/-- With unanimous indifference, universal ties remain ties. -/
instance arrowSerial : ArrowMethod a b c (IsStrongPareto F)
    (PreservesUnanimousIndifference F ∧ IsIIA F) (IsSeriallyDictatorial F) where
  apply hab hac hbc hs h :=
    isSeriallyDictatorial_of_isStrongPareto_of_indifference_of_isIIA hab hac hbc hs h.1 h.2

end Serial
end MathEconLib.SocialChoice
