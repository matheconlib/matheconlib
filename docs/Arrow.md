# Arrow’s theorem for different electorates, domains and axioms

Consider a committee deciding how to rank projects. Some members must submit a strict order.
Others can report ties. Can a complete, transitive social ranking respect unanimous strict
preferences, satisfy independence of irrelevant alternatives (IIA) and avoid a dictator?

**With at least two alternatives, this is possible exactly when the committee has at least
two voters and either there are only two alternatives or the electorate is infinite.**
This statement assumes every profile consistent with the specified voters’ tie permissions
is available. The proof also works for other domains containing all strict profiles and
satisfying the local condition `TripleRich`. An example below shows why that condition matters.

The formal statement is
[`exists_nondictatorial_iff_infinite_or_binary`](../MathEconLib/SocialChoice/ArrowBoundary.lean).
It includes the cases of no voters and one voter. With no voters, strict unanimity is vacuous
even on a comparison of an alternative with itself. With one voter, strict unanimity makes
that voter a dictator. With two alternatives and at least two finite voters, majority rule
is also anonymous. For an infinite electorate the witness uses classical choice and can
ignore every finite change in votes. It makes no claim of anonymity under all permutations
or of being a computable voting algorithm.

## Calling the theorem

```lean
import MathEconLib.SocialChoice

open MathEconLib.Preferences MathEconLib.SocialChoice

variable {N X : Type*} {S : Set N} {a b c : X}

example [Finite N] {F : SocialWelfareFunction (mixedProfiles S X)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : IsPareto F) (hI : IsIIA F) : IsDictatorial F := by
  have answer := arrow hab hac hbc hP hI
  exact answer
```

The members of `S` rank strictly. Everyone else may tie. The choices `S = ∅` and
`S = Set.univ` give the unrestricted weak and strict domains, respectively. The two
domains requiring just voter 1 or just voter 2 to rank strictly are incomparable.
Lean proves richness for both with the same construction. The set of alternatives
can be infinite. The three inequalities exhibit distinct alternatives explicitly.

The analogy to Julia’s multiple dispatch is at **elaboration time**. The type of the rule
records the domain. [`ArrowMethod`](../MathEconLib/SocialChoice/ArrowDispatch.lean)
uses the types of both supplied proofs, the domain instances and the electorate size
to infer the conclusion. For Pareto and IIA the finite method has priority. The general
criterion applies when a proof of finiteness is unavailable. The caller supplies the voting axioms.
Lean checks the proof selected for that combination. There is no runtime search through preference profiles.

The table lists the two inputs after `hab hac hbc`. A row with two assumptions in
one column takes a single conjunction, for example `And.intro hT hI`. The common
finite rows use `TripleRich`. Strict, unrestricted weak and mixed domains supply it.

| Electorate and domain | First proof | Second proof | Conclusion |
|---|---|---|---|
| Finite | Pareto | IIA | Dictator |
| Finite | Pareto | Independence of binary choice sets | Dictator |
| Finite | Strict pairwise nonimposition | IIA | Dictator or inverse dictator |
| Finite, pair amalgamation | Weak nonimposition | IIA | Universal indifference, dictator or inverse dictator |
| Finite, pair amalgamation | Weak nonimposition | Nonnullity and IIA | Dictator or inverse dictator |
| Finite | Strict pairwise nonimposition | Pairwise positive association | Dictator |
| Finite, top raising | Strict pairwise nonimposition | Global positive association and IIA | Dictator |
| Finite, all weak profiles | Strong Pareto | IIA | Priority order with a fixed final ranking |
| Finite, all weak profiles | Strong Pareto | Preservation of unanimous ties and IIA | Priority order preserving unanimous ties |
| Size unspecified or infinite | Pareto | IIA | Dictator if and only if there is a finite winning split on the specified pair |
| Any size | Pareto | IIA and a finite winning split | Dictator |

[The client tests](../MathEconLibTest/SocialChoice/ArrowDispatch.lean) exercise every
row through the public import. They include a negative check that the conclusion from
nonimposition and IIA cannot be used as a proof of ordinary dictatorship.

## What the assumptions buy

A social welfare function already returns a complete, transitive weak order.
In Lean, `x ≺[P i] y` means voter `i` prefers **y** to **x**.
Pareto transfers unanimous strict preferences to society. IIA retains both
directions of the weak comparison, so it distinguishes a tie from either strict ranking.
Equivalently, retain the **whole** set of maximizers of each two-element menu.
A single observed choice with an unknown tie breaker can lose this information.

* **Strict rankings.** A dictator determines the entire social ranking.
* **Ties.** A dictator’s strict comparisons must prevail. When that voter is indifferent,
  another voter can decide. On a finite triple-rich domain, Pareto and IIA hold exactly
  when there is a dictator and the rule satisfies independence on the dictator’s ties.
  The theorem `isPareto_isIIA_iff_dictator_with_independent_ties` applies to an existing
  social welfare function. Arbitrary pairwise tie breaking can violate transitivity.
* **Strong Pareto.** If all weakly prefer y and at least one strictly prefers y, society
  must strictly prefer y. On the full weak domain, remove the first dictator by holding
  that voter indifferent everywhere. Apply the argument again to the remaining voters.
  The result is a fixed list containing each voter once. The first strict comparison
  decides. If everyone ties, the terminal ranking equals the social ranking at the
  all-indifferent profile. Preserving unanimous indifference makes that ranking indifferent.
  [Both characterizations are equivalences](../MathEconLib/SocialChoice/ArrowSerial.lean).
* **Nonimposition.** Strict pairwise nonimposition permits each ordered strict social
  comparison somewhere. It does not prescribe the direction of social responsiveness.
  An inverse dictator reverses the strict preferences of one fixed voter.
  Weak nonimposition only requires each weak comparison somewhere. The constant tie rule
  then qualifies. Given IIA, one strict social comparison anywhere excludes this case
  if the domain can combine individual comparisons from two overlapping pairs.
* **Positive association.** Pairwise monotonicity preserves a strict social victory when
  all weak and strict individual support for that comparison is retained. This implies
  IIA for complete social orders. Global raising holds rankings among the other alternatives
  fixed, so the corresponding method takes IIA separately and needs admissible top raises.

Nested implications are ordinary lemmas. For example, `IsPairwisePositiveAssociation.isIIA`
and `IsStrongPareto.isPareto` with a nonempty electorate derive the weaker hypotheses.
The methods expose the useful conclusions without duplicating the proofs.

## Why one split vote is enough

Fix any pair a and b in an agenda with a third alternative. Suppose every member of a
coalition S strictly prefers b to a and every outsider strictly prefers a to b.
Under Pareto, IIA and `TripleRich`, the following are equivalent.

1. Society ranks b at least as high as a at this profile.
2. Whenever everyone in S strictly prefers one alternative to another, society does too,
   for **every pair**, whatever the other voters do.

The first statement allows a social tie. The [proof](../MathEconLib/SocialChoice/ArrowUltrafilter.lean)
uses the third alternative to transfer comparisons and derive strict decisiveness.
Decisive coalitions are closed under supersets and finite intersections. Exactly one of
each coalition and its complement is decisive. These are the properties of an ultrafilter.

A finite decisive coalition forces a decisive singleton. Conversely, a dictator wins a
split as a singleton. Thus even for an infinite electorate, a single such split won by a
finite side certifies dictatorship **conditional on the axioms and the domain**. A finite
sample with no such observation cannot refute dictatorship unless it rules out all the
relevant witnesses.

The [representation result](../MathEconLib/SocialChoice/ArrowRepresentation.lean)
is stronger than existence of a decisive coalition. Any Pareto, independent rule has a
unique decisive ultrafilter. On strict profiles it gives the whole social ordering.
With ties, society must preserve the ultrafilter rule’s strict comparisons, and IIA on
the remaining ties completes the characterization. The converse construction
[`ultrafilterRule`](../MathEconLib/SocialChoice/UltrafilterRule.lean) ranks b weakly
above a when the voters doing so form a set in the ultrafilter.

## A domain check that changes the answer

Take every strict profile of two voters over three alternatives. Social choice follows
voter 0 at each of these 36 profiles. Now add just one profile. Read this table from best
to worst.

| Voter 0 | Voter 1 | Society |
|---|---|---|
| 2 > 1 > 0 | 2 > 1 ∼ 0 | 2 > 0 > 1 |

Both voters strictly prefer 2 to either other option. Society respects both comparisons.
On the pair 0 and 1, the second voter’s tie has never occurred in the original domain.
IIA therefore permits society to reverse voter 0 on that pair. Voter 0 loses dictatorial
power at this profile and voter 1 already lacked it on the strict domain.

[The example](../MathEconLibExamples/SocialChoice/ArrowRestricted.lean) verifies Pareto,
IIA, absence of a dictator and failure of `TripleRich` for this precise domain.
Adding all profiles in which voter 1 may tie while voter 0 remains strict restores
the theorem. The availability of other profiles with the same pairwise information
is what makes the difference.

## Reusing the proof for a new domain

1. Define a set of admissible profiles `D`. In
   [`TripleRich`](../MathEconLib/SocialChoice/TripleRich.lean) each voter receives three
   scores encoding comparisons. All strict patterns must be realizable simultaneously.
   If a pattern with ties on the first pair already occurs in the domain, it must be
   possible to place the third alternative in every consistent position strictly
   relative to the first two. Rankings outside the triple are free.
2. For weak nonimposition, also show [`PairAmalgamation`](../MathEconLib/SocialChoice/ArrowNonimposition.lean).
   It combines the comparison of a and b in one profile with that of b and c in another,
   including ties. For global raising, show [`TopRaisingRich`](../MathEconLib/SocialChoice/ArrowAxioms.lean)
   instead. The [mixed-domain instances](../MathEconLib/SocialChoice/MixedProfiles.lean)
   illustrate the constructions.
3. Reuse `arrow` with the proofs furnished by the application. For an abstract electorate
   without a size assumption, use `isDictatorial_iff_hasFiniteWinningSplit` or
   `isPareto_isIIA_iff_unique_ultrafilter_refinement` directly. Add a new method only
   when the inputs determine a distinct, useful conclusion.

The interface concerns ordinal social welfare functions. It does not cover randomized
rules, approximate independence, strategic implementation or every restricted domain.

## Checking the development

Use the pinned Lean toolchain and the repository’s normal dependency setup.

```sh
lake build MathEconLibTest.SocialChoice.ArrowDispatch MathEconLibExamples.SocialChoice.ArrowRestricted
bash scripts/update-imports.sh --check
bash scripts/check-headers.sh
```

For the repository-wide build, lint and full source audit, use the standard commands.

```sh
python3 scripts/check-proof-integrity.py --build-only
lake lint
python3 scripts/check-proof-integrity.py --audit-only --jobs 2 --report /tmp/arrow-audit.json
```

## Provenance and related work

This development builds on Ritik Jain’s [strict-ranking contribution](https://github.com/matheconlib/matheconlib/pull/286)
and Bo Cowgill’s [weak-ranking extension](https://github.com/matheconlib/matheconlib/pull/675).
Victor H. Aguiar proposed a common multiple-dispatch interface. AI assistance was used for
proof design, implementation, client tests and verification. The goal is reusable formal
infrastructure for classical results. No claim of priority is made.

* [Arrow’s theorem and its formulations](https://plato.stanford.edu/entries/arrows-theorem/)
  gives background on the axiom choices.
* [Fishburn (1970)](https://doi.org/10.1016/0022-0531(70)90015-3) and
  [Kirman and Sondermann (1972)](https://doi.org/10.1016/0022-0531(72)90106-8)
  motivate the infinite-electorate and decisive-coalition results.
* [Wilson (1972)](https://doi.org/10.1016/0022-0531(72)90051-8) and
  [Holliday and Kelley (2020)](https://doi.org/10.1007/s00355-020-01238-2)
  give context for nonimposition and reversed rankings. The exact domain and
  nonimposition hypotheses here are specified above.
* [Ou-Yang (2015)](https://doi.org/10.1016/j.econlet.2015.09.033) studies hierarchy
  and strong Pareto. The two Lean equivalences distinguish the fixed final ranking
  from a requirement that unanimous ties stay ties.
* For another Lean development, see [CSLib Frontier on weak orders](https://www.cslib.io/cslib-frontier/CslibFrontier/GameTheory/SocialChoice/WeakOrder.html).
