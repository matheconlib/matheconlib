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

## Why multiple dispatch for Arrow?

Suppose two committees use the same three projects and the same two voters. In the
first committee only Alice must rank strictly. In the second only Bob must rank
strictly. A profile in which Bob is indifferent among all projects and Alice ranks
strictly is admissible in the first committee alone. Exchanging their ballots gives
the reverse example. **Neither domain contains the other.** The last
[client test](../MathEconLibTest/SocialChoice/ArrowDispatch.lean) proves both
directions. A rule on either domain need only be defined on its admissible profiles.

The question an economist asks in either case is the same. Given the ballots the
committee accepts and the axioms its rule satisfies, what can we conclude about
who decides? Arrow's theorem is a useful test of how a library should organize
[a result with several formulations](https://plato.stanford.edu/entries/arrows-theorem/).

* **For nested assumptions, prove the implication once.** On a nonempty electorate
  with the full weak domain, `IsStrongPareto.isPareto` derives ordinary Pareto.
  A client that only needs ordinary Pareto can use that lemma directly.
* **For incomparable domains, isolate the common argument.** Both committees allow
  the three-alternative comparisons required by `TripleRich`. Each domain supplies
  this property. The same decisive-coalition proof then works within either domain.
  The [restricted-domain example](#a-domain-check-that-changes-the-answer) shows
  what breaks when those comparisons are missing.
* **When the premises change the conclusion, make that visible to the caller.**
  Under IIA, strict pairwise nonimposition allows a voter whose strict preferences
  society systematically reverses. Pareto rules out that reversal on these domains.
  The caller can use `arrow` in both cases. The conclusion records the difference.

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

example [Finite N] {F : SocialWelfareFunction (mixedProfiles S X)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hN : IsPairwiseNonimposed F) (hI : IsIIA F) :
    IsDictatorial F ∨ IsInverselyDictatorial F := by
  have answer := arrow hab hac hbc hN hI
  exact answer
```

The members of `S` rank strictly. Everyone else may tie. The choices `S = ∅` and
`S = Set.univ` give the unrestricted weak and strict domains, respectively. Both
calls work for either committee above. The three inequalities exhibit distinct
alternatives explicitly. The set of alternatives can be infinite.

[Julia’s multiple dispatch](https://docs.julialang.org/en/v1/manual/methods/)
selects a method using the types of several arguments. Here Lean performs
[instance synthesis](https://lean-lang.org/doc/reference/latest/Type-Classes/Instance-Synthesis/)
while elaborating the proof. The rule carries its domain in its type. The two
premise types select an [`ArrowMethod`](../MathEconLib/SocialChoice/ArrowDispatch.lean),
subject to the available domain and electorate instances. Its conclusion is an
`outParam`. In each example, Lean infers the type of `answer` before `exact` checks
it against the goal. The caller still supplies the proofs of the voting axioms.

For Pareto and IIA, Lean gives priority to dictatorship when it can synthesize
`Finite N`. Otherwise the lower-priority method gives the finite winning split
criterion. An unknown electorate size can therefore be left open. To use the
criterion even in a finite electorate, call `isDictatorial_iff_hasFiniteWinningSplit`
directly. Named theorems remain available independently of dispatch.

The table lists the two inputs after `hab hac hbc`. A row with two assumptions in
one column takes a single conjunction, for example `And.intro hT hI`. The common
finite rows and both arbitrary-electorate rows require `TripleRich`. Strict,
unrestricted weak and mixed domains supply it. The two strong Pareto rows
specialize directly to the unrestricted weak domain.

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
3. Call `arrow` with the application's proofs. A new domain that supplies the required
   properties already works with the existing methods. A named theorem such as
   `isPareto_isIIA_iff_unique_ultrafilter_refinement` can give additional structure.
4. Add a method only when the premises warrant a distinct conclusion. Prove a named
   theorem first, then make the instance a short application of that theorem. Test
   that the public import infers the result without a type annotation. If methods
   overlap, document the priority and test both cases. If the same inputs support
   two equally useful conclusions, keep separately named theorems so the caller
   can choose.

The interface concerns ordinal social welfare functions. It does not cover randomized
rules, approximate independence, strategic implementation or every restricted domain.

## Limited consideration and incomplete social preferences

On complete individual rankings, Arrow’s theorem yields a dictator. When each agent has
**limited consideration**—ranking alternatives inside a finite consideration set while leaving
pairs involving unconsidered alternatives **incomparable** (rather than ranked at the bottom)—the
outcome changes sharply. The modules
[`LimitedConsideration.lean`](../MathEconLib/SocialChoice/LimitedConsideration.lean) and
[`ArrowLimitedConsideration.lean`](../MathEconLib/SocialChoice/ArrowLimitedConsideration.lean)
formalize three regimes:

* **No complete social welfare function (total impossibility).** Whenever a domain contains
  unanimous pairwise comparisons on a triple `{a, b, c}` that leave the third alternative
  incomparable (`PairOmissionRich`), **no** complete, transitive social welfare function satisfies
  unanimous weak Pareto and IIA—not even a dictatorship, and even with one voter. By a
  tournament-parity argument on the omitted-pair default relation, this holds for
  `boundedConsiderationProfiles N X k` (`k ≥ 2`), for `exactCapacityLinearProfiles N X k`
  (`2 ≤ k < |X|`), and for all incomplete preference profiles `Set.univ`.
* **Informed (active-voter) Pareto fails even without social completeness.** If society may output
  an incomplete `Preference X` but must respect unanimity among the agents who actually compare a
  pair (`IsInformedPareto`), impossibility persists: three distinct voters generate a Sen-style
  consideration cycle without IIA (`not_isInformedPareto_of_three_voters`), and two voters with IIA
  contradict transitivity (`not_isInformedPareto_of_isIncompleteIIA`).
* **Incomplete social rules with majority allowing (possibility).** Allowing an incomplete
  transitive social preference under unanimous weak Pareto restores anonymous, neutral, IIA,
  nondictatorial rules. At capacity `2`, each voter strictly supports at most one ordered pair,
  so the supporter sets of distinct ordered pairs are pairwise disjoint. Every quota rule with
  `2 * q > |N|`—in particular **simple majority** (`capacityTwoMajorityRule`)—is therefore
  automatically a transitive, antisymmetric `Preference X` for arbitrary agendas `X`
  (`exists_majority_incompleteRule_capacityTwo`). More generally, a finite directed edge set `E`
  is the exact `q`-quota strict graph of some capacity-2 profile (`q > 0`) if and only if `E` is
  loopless and `q * |E| ≤ |N|` (`exists_profile_quotaStrict_iff_of_capacity_two`). This
  edge-conservation law gives sharp arbitrary `r`-cycle thresholds (`q * r ≤ |N|`,
  `exists_simple_cycle_quotaStrict_iff_of_capacity_two`), shows `3 * q > |N|` eliminates all
  simple directed cycles of length at least three independent of `|X|`
  (`not_simple_cycle_quotaStrict_of_capacity_two`), and establishes that `|N| < 2 * q` is
  necessary as well as sufficient for universal transitivity of the reflexive `q`-quota relation
  whenever `|X| ≥ 3` (`forall_transitive_quotaRefl_iff_of_capacity_two`). For any capacity
  `k ≥ 2`, unanimity (`unanimityIncompleteRule`) also satisfies all five properties.

Concrete finite applications are checked in
[`ArrowLimitedConsideration.lean`](../MathEconLibExamples/SocialChoice/ArrowLimitedConsideration.lean)
and public-import regression tests live in
[`MathEconLibTest/SocialChoice/ArrowLimitedConsideration.lean`](../MathEconLibTest/SocialChoice/ArrowLimitedConsideration.lean).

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
* Murakami (1968) studies dictatorship or inverse dictatorship under strict
  nonimposition. See [Holliday and Kelley (2020)](https://doi.org/10.1007/s00355-020-01238-2)
  for the distinction between strict nonimposition and the nonimposition and
  nonnullity hypotheses in [Wilson (1972)](https://doi.org/10.1016/0022-0531(72)90051-8).
  The Lean results assume complete and transitive social preferences throughout.
* [Ou-Yang (2015)](https://doi.org/10.1016/j.econlet.2015.09.033) studies hierarchy
  and strong Pareto. The two Lean equivalences distinguish the fixed final ranking
  from a requirement that unanimous ties stay ties.
* For another Lean development, see [CSLib Frontier on weak orders](https://www.cslib.io/cslib-frontier/CslibFrontier/GameTheory/SocialChoice/WeakOrder.html).
