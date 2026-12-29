# Choice and matching architecture

The public roots are `MathEconLib.Choice` and `MathEconLib.Matching`.
Both are exported by `MathEconLib`. Independent clients can import only
choice theory; its compile-time client check rejects a transitive dependency
on the matching-market layer (`MathEconLib.Matching`).

## Layers

| Layer | Responsibility |
| --- | --- |
| `MathEconLib.ForMathlib.Data` and `.Order` submodules | Generic graph, fiber-counting, fixed-point and iteration mathematics |
| `MathEconLib.Choice` | Abstract choices, optional conditions, preference-induced choice, mapping, hulls, repairs and completion |
| `MathEconLib.Matching.Contracts` submodules | Market data, stability, order, counting, fixed-point convergence and many-to-one completion reduction |
| `MathEconLib.Matching.Classical` submodules | Marriage preferences, contracts embedding, proposal algorithms and executable refinement |
| `MathEconLibTest.Choice` and `.Matching` | Counterexamples, dependency checks and public API clients |

The `Contracts` and `Classical` entries denote module families, not separate
umbrella files. Generic support preserves natural Mathlib declaration
namespaces. Economic declarations use `MathEconLib.Choice` or
`MathEconLib.Matching`.

## Choice interfaces

`Choice.Basic` contains the choice-function structure, pointwise inclusion
order and rejection primitives. Optional conditions and their relationships live in `Choice.Conditions`.
Topic sections cover consistency, substitutability, the law of aggregate demand,
unit demand, finite-valuedness, path independence and Chernoff's condition.
Matching terminology is explained beside the canonical definitions: for example,
irrelevance of rejected alternatives becomes irrelevance of rejected contracts
when the alternatives are contracts.
Canonical declaration names are unchanged; importing the public `Choice` root
exposes the complete development. The unused historical completion namespace
has been removed; its replacement map is recorded in
[PR103ReviewChanges.md](PR103ReviewChanges.md).

This development was built with reference to matching with contracts, but
these definitions and results apply to general choice functions. Matching
markets and preference orders are additional structures, not part of the
definition of a choice function. The conditions involving a map from
alternatives to partners are a separate extension; even those need no market.

`ChoiceFunction.substituteHullClosure` packages the existing explicit hull as
a closure operator on choice functions ordered by pointwise inclusion. Its
closed elements are exactly the substitutable rules. IRC preservation and
completion remain separate economic theorems.

`ChoiceFunction.mapOrderEmbedding` packages mapping along an embedding.
The existing pointwise map and its economic property-preservation lemmas
remain public.

`ChoiceFunction.optionMenu` and `bestOption` supply the common finite selector.
The marriage-level menu and best-partner names wrap this interface. Structural
choice on arbitrary sets remains independent of finite enumeration. The new
`IsGreatest` interfaces include feasibility and use the explicitly supplied
preference order. Cardinal utilities are not needed. A menu without a greatest
represented feasible bundle retains the existing empty fallback.

## Module organization

There are fourteen substantive modules beneath `Choice/`, exported by the public
`MathEconLib.Choice` root. General results are in the parent folder. The
`Matching` subfolder holds constructions and conditions that additionally use
a map from alternatives to matching partners; it does not require a market.

| Module under `Choice` | Contents |
| --- | --- |
| `Basic` | Choice functions, inclusion and rejection |
| `Conditions` | General conditions and their relationships, organized by topic sections |
| `Map` | Mapping choice functions and preservation results |
| `Induced` | General preference-induced choice |
| `FiniteOption` | Finite option selection |
| `SubstituteHull` | Hull construction, closure and IRC properties, accumulating repairs, terminal endpoints and finite convergence |
| `Matching.WeakSubstitutability` | Freshness and unilateral/bilateral substitutability |
| `Matching.Completion` | Completion, substitutable completability, the joint IRC-completion condition and elementary facts |
| `Matching.Relationships` | Contraction, hull characterizations and completion implications |
| `Matching.SubstituteEnvelope` | Feasible-menu rejection bound, greatest substitutable completion, and hull–envelope sandwich |
| `PathIndependentMinorant` | Greatest path-independent minorant on arbitrary alternative types |
| `Matching.PathIndependentEnvelope` | Greatest consistent substitutable completion and path-independent sandwich |
| `Matching.CompletionEvidence` | Rejection-evidence characterization and obstruction theorem |
| `Matching.Preferences` | Feasible-bundle constructors and preference-induced completion results |

The shared predicates are defined once in `Conditions`; matching vocabulary
does not introduce parallel import-only modules. General preference-induced
choice remains independent of the matching-specific extension. The matching
folder's declarations still live in `MathEconLib.Choice.ChoiceFunction`, and
choice theory never imports the market layer `MathEconLib.Matching`.

`Completion` includes the definitions of substitutable completability.
`Relationships` connects weak substitutability, completion and the hull.
Bare substitutable completability and having one completion that satisfies
both substitutability and IRC remain separate predicates. `Preferences`
combines the feasible-bundle representation with its completion corollaries.

The five preference-completion corollaries produce choice-function completions
that can be supplied to the many-to-one market reduction in
`Matching.Contracts.Completion`. Unilateral substitutability remains a
hypothesis for the bundle results; finite preference maximization supplies IRC.
Specific applications such as cadet–branch matching remain on the
[#38 roadmap](https://github.com/matheconlib/matheconlib/issues/38).

`SubstituteHull` develops the construction and its repair characterization in
one file. Hull and terminal-endpoint results allow arbitrary alternative types;
existence and termination of strict repair sequences require a finite type.
The section headings separate these scopes without introducing another module.

| Matching-market module | Contents |
| --- | --- |
| `Matching.Contracts.ManyToOne` | Seller unit demand, buyer counterparty feasibility, outcome feasibility and construction from seller preferences |
| `Matching.Contracts.Completion` | Completed markets, stability transfer, stable existence and unilateral-substitutes corollaries |
| `Matching.Contracts.ContractAssignments` | Assignments on a fixed set of doctors, the doctors' order and improvement menus |
| `Matching.Contracts.CutoffCompletion` | Cutoff rules and the conditions that make them completions |
| `Matching.Contracts.SingleHospitalStability` | Employment at stable outcomes, favourite assignments and stability under every completion |
| `Matching.Contracts.UniformPreservation` | Uniform stable-set preservation and the greatest preserving completion under term-independent hiring |
| `Matching.Contracts.SingleHospitalStableSets` | Exact realization of target families at a fixed ranking profile |
| `Matching.Contracts.SingleHospitalSupermodular` | Meet closure and exact realization from supermodular hospital payoffs |
| `Matching.Classical.Marriage.Preferences` | Market preference data, relabeling, acceptability, induced choice functions and finite maximization |
| `Matching.Classical.Marriage.RankPreferences` | Deterministic finite rankings, the existing preference adapter, side exchange and ordinal-rank statistics |
| `Matching.Classical.Marriage.Basic` | Matching, individual rationality, blocking, stability and optimality specifications |
| `Matching.Classical.Marriage.ToContracts` | Embedding the marriage model into contracts, graph/reconstruction and the preference dictionary |
| `Matching.Classical.Marriage.Existence` | The stable-matching existence theorem |
| `Matching.Contracts.FixedPointConvergence` and `Matching.Classical.Marriage.FixedPointConvergence` | General finite convergence and its marriage specialization |
| `Matching.Classical.Marriage.DeferredAcceptance`, `.DeferredAcceptanceFixedPoints`, `.DeferredAcceptanceComputable` | Proposal algorithm, fixed-point correctness route and executable refinement |
| `Matching.PartnerComparisons` | Shared comparisons over optional partners and bilateral blocking |
| `Matching.Continuum.Basic` | Balanced measured populations, matching maps and measures, marginals and side exchange |
| `Matching.Continuum.Stability` | Pointwise and distributional stability, outside options and the graph-measure stability bridge |
| `Matching.Continuum.ToClassical` | Agreement with classical stability under an explicit utility representation |
| `Matching.Classical.Marriage.RankPreferencesDA` | Deterministic short-side DA completeness and rank optimality, without probability |
| `Matching.Classical.Marriage.RandomPreferences` | Arbitrary joint profile laws, explicit-law expectations and independent individual-law specialization |
| `Matching.Classical.Marriage.RandomPreferencesUniform` | Independent uniform rankings, their product law, marginals and finite expectation formula |

Marriage preferences and their induced choices belong together. The embedding
into the contracts model lives in `ToContracts`, with the explicit constructor
name `toContractsMarket`; this avoids suggesting a newly induced choice
correspondence. `Existence` holds the existence theorem, while `FixedPointConvergence` holds
the iteration results previously in `GeneralizedDA`. The embedding module
depends only on the basic contracts model; existence introduces fixed-point
theory. Marriage `Preferences` and `Basic` remain independent of Contracts.

`RankPreferences` depends on marriage preference data and Mathlib finite orders and averages;
it imports neither probability nor DA. Its two population sizes vary independently. Average
proposer rank includes unmatched agents at the outside-option rank; receiver statistics reuse
the same definitions after side exchange. Weak preference comparisons connect the statistics
to existing matching optimality.

`RankPreferencesDA` combines those rankings with the existing executable proposer DA, keeping
short-side completeness and rank optimality independent of probability. The shared `PEquiv`
cardinality lemma supports completeness under no blocking pairs and the optional
`MarriageMarket.NoUnacceptablePartners` condition; balanced stable matchings are a corollary.

`RandomPreferences` accepts any joint `PMF (RankProfile m n)`, including correlated rankings.
Expected average rank takes the law and outcome rule explicitly, with separate population sizes.
`independentProfile` specializes to arbitrary independent individual laws, and
`RandomPreferencesUniform` specializes further to independent uniform rankings. Its product-law
and expectation formulas use the shared lemmas in `ForMathlib.Uniform`.
`RankProfile.equivAgentRanks` identifies profiles with one unrestricted family of rankings across
both populations; the product law gives marginals and Mathlib's `iIndepFun`, including empty and
unequal populations. Discrete measurable structures stay in the probability layer.
`Probability.FinDist` also connects its uniform law to the same PMF and finite-average identity.

Sampling preference relations directly, constructing rankings sequentially, and drawing random
primitives are distinct procedures. The present `RankProfile` API requires strict rankings with
all partners above `none`; this is a restriction of the representation, not of sampling itself.
The underlying `MarriageMarket` permits incomplete acceptable lists by placing unacceptable
partners below `none`, but random laws on those lists need a separate extension. Ties remain
under [#200](https://github.com/matheconlib/matheconlib/issues/200); a sampling procedure that
breaks ties must specify that rule. The induced joint laws are the common interface: `PMF.map`
handles discrete sources, or `Measure.map` and `Measure.toPMF` handle general measurable sources.
Comparing procedures requires proving equality of those laws rather than assuming equivalence.

`MarriageMarket.relabel` transports optional-partner orders along population equivalences;
`PEquiv.relabel` composes partial assignments with those equivalences. Identity, composition,
side exchange, and stability preservation hold without finite-population or acceptability
restrictions. `MathEconLibExamples.Matching.NamedMarriage` applies this interface to a stable
DA outcome with named participants. The wrappers compose Mathlib's existing equivalences and
order lifts. This transports outcomes and does not assert correspondence between algorithm
execution states. Reverse rank encodings and stable-outcome counting bridges
remain follow-ups in [#192](https://github.com/matheconlib/matheconlib/issues/192).

The canonical `MathEconLibExamples.Matching.RandomPreferences` example proves the exact `5/4`
proposer DA expectation and explains the two equally likely first-choice cases. Tests import that
example; a correlated law with the same individual uniform marginals gives expectation `3/2`.
Its checked marginals and dependence witness illustrate why the joint law matters. The core
contains the reusable statistics and laws. These benchmarks concern ordinal
positions, not cardinal welfare. Proposal bounds,
asymptotics, and matched-agent imbalance results remain later milestones under
[#166](https://github.com/matheconlib/matheconlib/issues/166). Weak preferences
([#200](https://github.com/matheconlib/matheconlib/issues/200)) and relabeling the full contracts
framework are separate follow-ups.

Use `map` for the choice-function operation along an embedding, and reserve
“transport” for transferring structure along an equivalence. A specialization
should retain its general operation's name or expose an explicit bridge lemma.
Public names use `ofOptionLinearOrder` for the optional-partner constructor,
`galeShapleyRoundBound` for the uniform round bound, and explicit
`deferredAcceptanceOperator`/`deferredAcceptanceOrderHom` names.
`DeferredAcceptanceComputable` contains the executable refinement. None of these
organizational steps removes finiteness assumptions. The many-to-one completion
reduction below is a separate mathematical extension.

## Two-sided continuum foundations

`Matching.Continuum` is the entry point for [#197](https://github.com/matheconlib/matheconlib/issues/197).
Both populations have mass one and all agents are matched. `MatchingMap` uses a Mathlib
measure-preserving measurable equivalence; `MatchingMeasure` records a probability measure on
matched types with the prescribed marginals; one type’s mass may be split among partners.
The graph construction connects them and commutes with side exchange. Assignments that agree
almost everywhere give the same matching measure.

Classical preferences and utilities supply adapters to `PartnerComparisons`, which defines
bilateral blocking once. This is comparison data, with no choice-correspondence framework.
The pointwise/classical stability bridge requires the adapters to agree, including outside options.

`PartnerUtilities` records both populations' partner and outside-option utilities.
`MatchingMap.graphMap` sends `a` to `(a, f a)`; pushing the left population forward along it
produces the matching measure. Left/right label the populations without assigning proposal or
buyer/seller roles; both atomic and atomless populations are allowed. `MatchingMeasure.product`
packages Mathlib's independent product and marginal identities as an optional feasible matching.
Its stability is a separate question. `PartnerUtilities.symm` exchanges partner utilities and
outside options along with the population labels.

`PointwiseStable` checks every agent and potential blocking pair. `DistributionallyStable`
checks individual rationality almost everywhere and blocking under the product of the matching
measure with itself. A pointwise-stable map gives a stable measure when utilities are measurable.
The uniform-interval example is in `MathEconLibExamples/Matching/Continuum.lean`.

The atomless-circle regression in `MathEconLibTest/Matching/Continuum/Antipodal.lean` matches each
point to itself and awards utility one only to its antipode (zero otherwise, outside option −1).
Every agent has a blocking partner, yet the blocking graph has product measure zero. The test
also proves that arbitrary full-measure subsets of the two populations still contain a blocking
pair. Thus product-a.e. stability does not imply pointwise stability after deleting null sets of
agents. The older finite null-type test establishes only the weaker distinction from pointwise
stability. Both cases are retained.

### Source comparison and regularity

[Greinecker–Kah (2021), §2](https://onlinelibrary.wiley.com/doi/full/10.3982/ECTA16228)
define blocking to have zero measure under the matching's self-product. Our `Unblocked`
uses one oriented cross-pair; exchanging the two couples gives the other orientation, so their
union is null exactly when ours is null. Their balanced model assumes universal acceptability;
we additionally check outside options.

Their §2 assumes Polish type spaces, Borel probability populations, acyclic strict preferences,
and open strict-comparison sets in the corresponding triple products. Jointly continuous
partner utilities suffice for the preference conditions. Our elementary bridges need only
measurability, so this layer extends the criterion beyond those hypotheses. The antipodal spike
utilities are measurable but violate openness: moving a preferred antipode even slightly destroys
strict improvement. The example therefore does not refute their existence or approximation results.

Their general §3 model further uses Polish contract spaces and a continuous, nonempty,
compact-valued feasible-contract correspondence. Those hypotheses and the relevant preference
conditions must be supplied when formalizing Theorem 1 (existence) or Theorem 2 (approximation).
Neither theorem, nor a converse deleting agent-null sets, is proved here.

Existence, approximation, unmatched mass and the separate admissions-cutoff model in
[#167](https://github.com/matheconlib/matheconlib/issues/167) remain later work.

## Many-to-one completion reduction

`Matching.Contracts.ManyToOne` specializes the existing `Market` and
`Stable` definitions. Sellers are unit-demand proposers; buyers are accepting
institutions. `SellersUnitDemand`, `BuyersCounterpartyFeasible` and
`ManyToOneFeasible` state separate restrictions. The constructor
`ofSellerPreferences` uses strict orders over each seller's own contracts
and the outside option. Its seller choices are unit demand on arbitrary types.
The IRC theorem for this constructor assumes finite contracts.

`Matching.Contracts.Completion` constructs `withBuyerCompletions` using
the existing support-preservation theorem. Suppose buyers have substitutable
completions. On an outcome with at most one contract per buyer–seller pair,
each completed buyer chooses from its own feasible set of contracts, so
individual rationality agrees. A seller may work for several buyers.

With substitutable sellers, `stable_of_withBuyerCompletions_of_oneContractPerPair`
transfers each such stable outcome of the completed market back to the original.
Suppose a set of new contracts blocked the original outcome. Any new contract
accepted by a completed buyer alongside that set would block on its own, since
both parties still accept it when the other new offers are removed. So completed
buyers can choose only incumbent contracts. Their choices are then feasible
by the pair condition and must agree with the original choices. This contradicts
the proposed block.

This is an outcome-specific result. The whole completed stable set transfers
if seller choices contain at most one contract per buyer, in particular under
seller unit demand. Transfer requires no IRC. The shared-seller regression
in `MathEconLibTest/Matching/Completion.lean` uses two buyers and one seller.
A second example has two contracts for the same pair. The completed buyer
and seller both take the two terms, violating original buyer rationality.

For existence, `exists_stable_of_buyerCompletions_of_sellerFeasibility` assumes
substitutable IRC sellers choosing at most one contract per buyer, and one
substitutable IRC completion per buyer. These assumptions give a stable outcome
in the completed market. Seller individual rationality ensures the pair condition.
`exists_stable_of_buyerCompletions` specializes to unit-demand sellers.

The results allow arbitrary agent and contract types. They require neither
original buyer IRC, pointwise enlargement nor the law of aggregate demand.
The unilateral-substitutes corollaries use original buyer IRC, counterparty
feasibility and finite-valued buyer choices to construct the completions.
There is also a finite-contract specialization. The public-API regression client
`MathEconLibTest/Matching/Completion.lean` applies the general reduction to
a non-unilaterally-substitutable buyer and transfers a concrete stable outcome.
Completion independence and agreement with cumulative offers remain follow-up
work in [#138](https://github.com/matheconlib/matheconlib/issues/138) and
[#139](https://github.com/matheconlib/matheconlib/issues/139).

## Uniform preservation under term-independent hiring

The transfer theorem gives one inclusion of stable sets. To get the reverse
inclusion, the completion must avoid creating blocks against the original
assignments. This section studies that problem with one hospital and doctors
who can each sign at most one contract.

**The model.** A contract specifies a doctor and terms such as pay and shifts.
A menu is a set of available contracts. The hospital uses a staffing rule `R`
to decide whom to hire from the set of doctors with offers. Its rule `C` can
choose terms jointly, so the presence of one doctor can affect another's pay.
Doctors strictly rank their own contracts and prefer each to unemployment.
A doctor chooses the greatest available term if it exists, and nothing otherwise.

Write `d(Y)` for the doctors with contracts in `Y`. Under
`TermIndependentHiring`, menus representing the same doctors lead to the
same hires. Equivalently, `d(C(Y)) = R(d(Y))` for some choice function `R`.
To construct it on a set of doctors, offer all their contracts. This
determines `R` uniquely on subsets of the range of the doctor map.

Let `W = d(C(X))` be the doctors hired when all contracts are available.
A menu **covers** `W` if every member has an offer. It may contain offers to
other doctors as well. A **feasible** set contains at most one term per
doctor. A menu covering `W` can be infeasible.

A completion agrees with the original hospital whenever the completed *choice*
is feasible. It can choose two terms of one doctor when both are offered. Such
a choice can matter for a deviation even though a doctor cannot sign both.

### A change on just one menu

In `MathEconLibExamples.Matching.UniformPreservation` the hospital
hires every represented doctor. A has two terms, `a` and `a'`. B has only `b`.
When both of A's terms are offered, B's presence determines which the hospital
chooses. The table shows the only two menus with a repeated doctor.

| Offers | Original hospital | Accept all terms | Uniformly preserving completion |
| --- | --- | --- | --- |
| `{a, a', b}` | `{a, b}` | `{a, a', b}` | `{a, b}` |
| `{a, a'}` | `{a'}` | `{a, a'}` | `{a, a'}` |

Removing `b` makes the hospital drop `a`. Substitutability requires retaining
it. Taking `a` alone on the smaller menu would be feasible and disagree with
the original hospital, so the completion takes both terms.

The larger menu matters for blocking. Suppose A prefers `a'`. The hospital rejects
`a'` when offered alongside `{a, b}`, so that assignment is stable. Accepting
all offers would let A and the hospital block with `a'` alone. The example proves
this in `alt_blocks_ab_allTermsOfChosenDoctors`. Keeping the larger choice protects that
assignment. The smaller menu omits B, so it can never arise when testing a
block against a stable assignment. In this market the preserving completion
is unique.

### What all completions have in common

In `Matching.Contracts.SingleHospitalStability`, staffing IRC suffices to pin down
the set of employed doctors under every completion. If a stable assignment omitted
any doctors in W, they could offer one term apiece. The enlarged
menu would be feasible and cover W, so all completions would agree with the
hospital and accept all of these offers. This would be a block.

Even without a staffing rule, an assignment survives every completion
exactly when it is originally stable and gives each employed doctor a
greatest term. A better term would block under the greatest unrestricted
completion, which accepts every offer on menus with repeated doctors.
Conversely, any block could involve only unemployed doctors, who each accept
at most one term. All completions agree on the resulting feasible menu.

With staffing IRC, `singleHospitalMarket_stable_under_all_completions_iff` therefore
identifies the intersection with the favourite assignments of W. It is empty if a doctor in W lacks a greatest term and is
a singleton for finite contract types.

### Realizing a family at one ranking profile

First hold every doctor's ranking fixed. We can choose a completion knowing
these rankings and specify exactly which assignments we want to remain stable.
With finite contracts, substitutable IRC staffing and a hospital that satisfies
IRC and chooses feasibly, the answer has a simple form. Take any family of
original stable assignments that contains the doctors' favourite and is closed
under giving each doctor the worse of their terms in any two members. These
are exactly the families a substitutable IRC completion can realize.

Two complications arise when we drop restrictions on the hospital and allow
infinitely many contracts. Original stability may be too weak, and binary
meets may miss a required minimum. The interval and cutoff conditions below address these issues.

The improvement menu of an assignment contains the incumbents, every
better term and every unemployed doctor's offers. `FixedOnImprovementInterval`
means that adding any subset of these offers leaves the assignment chosen.
This suffices for stability. It is also necessary for a chosen
assignment to be stable under a substitutable completion. Stability rules
out any new term on the interval, so the completion has a feasible choice
and agrees with the hospital. The largest menu represents every doctor with
a contract, so staffing forces the hospital to keep all the incumbents.
Substitutability retains their terms as the menu shrinks. No IRC is needed.

Under hospital IRC, the interval test reduces to its largest menu. If the
newly chosen terms there contain at most one term per doctor, then original
stability implies that the test passes. If the set of new terms were
nonempty, it would form a block.

### Exact realization at one profile

Still assuming substitutable IRC staffing, a family of assignments on W is
exactly the stable set of a substitutable IRC completion if and only if
three conditions hold (`singleHospital_attainable_stable_sets_iff_hasLeastAvailable`).

- The original hospital keeps each target throughout its improvement interval.
- The family includes the doctors' favourite assignment if one exists.
- Each menu containing a target has a least available target in the doctors'
  order (`ContractAssignment.HasLeastAvailable`).

A target is eligible on a menu if every one of its terms is on offer.
The last condition says that each doctor's worst term among the eligible
targets is attained and that these terms together form an eligible target.
To see necessity, take the union of those targets' improvement menus. A
substitutable completion preserving the targets cannot choose a term that
strictly improves on any of them. Every chosen term must therefore be an
incumbent term in some target and weakly worse than all the other terms
for that doctor. The choice is feasible, so staffing fills the set of employed doctors.
This assignment's improvement menu is exactly the union. IRC makes the
assignment stable, so exact realization puts it in the target family.

Conversely, the cutoff rule takes all offers of selected doctors when the menu
contains no target. Otherwise it keeps their offers weakly below the least
eligible target. Better terms would create blocks. Keeping worse terms makes
a difference when we check the definition of completion. If the rule chooses
feasibly, no doctor can have a worse offer alongside the cutoff term. The menu
therefore lies in the least target's improvement interval, where the hospital
is required to agree.

On a target's improvement menu the rule chooses exactly that target. To see
why there are no extra stable assignments, test a candidate on its improvement
menu. If some target is eligible, the choice contains the least one's terms,
so a stable candidate must equal that target. Otherwise the rule accepts every
offer of each doctor in W. Only a favourite assignment could survive that
test, and the family already includes it. If there is no favourite assignment,
even the empty stable set is attainable.

For a finite family of targets the cutoff condition is equivalent to
closure under doctorwise meets. For an infinite family, binary meets can
miss a limit. For example, one doctor who prefers smaller natural numbers
has a favourite term, 0, but no worst term on the covering menu. All assignments
together are meet-closed and have no cutoff there.

The original stable set already includes any favourite. With covering-menu
IRC, a substitutable completion preserving all original stable assignments
can be replaced by an exact substitutable IRC completion. This holds for
infinite menus too. The original hospital need not make feasible choices.

For an IRC hospital with a supermodular payoff, suppose the hospital always
chooses a strict maximizer over assignments weakly above the incumbent
assignment in the doctors' rankings. Payoffs may be partially ordered.
The fixed points of this maximization are precisely the stable assignments
and are meet-closed. With finite contracts this gives exact realization,
since the maximizers supply feasibility on the improvement menus.

### Preserving the whole stable set across profiles

Now fix the hospital and vary the doctors' rankings. We want the entire
original stable set at each profile. The completion that works at one
profile might depend on those rankings. The result below identifies when
the hospital can commit to one rule before the doctors report.

Substitutability on covering menus requires each chosen term to stay chosen on every
smaller covering menu containing it. The general choice predicates `SubstitutableOn` and
`ConsistentOn` compare nested menus in a specified domain. Here the domain
is `Covers seller W`. Since coverage survives adding offers, IRC on this
domain applies to all deletions of rejected offers
leaving a covering menu. It implies that every covering menu hires exactly the
set of doctors chosen from all contracts. Restore every offer of each represented doctor. This retains
the choice from the universe, and staffing sees the same doctors as before.

Assume IRC on covering menus and feasibility of choices on covering menus. The following
are equivalent.

- Each profile admits a substitutable completion preserving all its original
  stable assignments. The completion may depend on the profile.
- One substitutable completion gives exactly the original stable set at
  every profile.
- A substitutable completion exists and substitutability on covering menus holds.
- The canonical rule `uniformCompletion` is substitutable. In that
  case it is the greatest uniformly preserving substitutable completion.

**Why agreement suffices.** Every stable assignment represents W. Every menu testing a block adds offers to that assignment, so it
also represents W. A rule agreeing with the hospital on covering
menus gives the same answers to all these tests. On a partial menu the
canonical rule can therefore accept every term of every selected doctor.

**Why preservation forces contraction.** Take covering menus `U ⊆ V` and a term
`x` chosen from `V` that is still in `U`. Rank `x` first, then the rest of
`U`, then the rest of `V`, then everything else. Restrict that order to each
doctor. Any potential block against `C(U)` must use terms in `U` since each
hired doctor already holds a term there and outsiders cannot be hired on a
covering menu. IRC on covering menus rules out such a block. The same argument applies
to `C(V)`.

A single completion at this profile must preserve both assignments. Consider
the **union of the two assignments**. A term chosen from it cannot improve
on either incumbent term of its doctor, since it would then block by itself.
Thus at most one term per doctor is chosen. Completion forces agreement on
the union, and IRC identifies that choice with `C(V)`. In particular `x` is
chosen. Since its doctor ranks it first, `x` would block `C(U)` unless already
there. This argument uses only exact hiring, feasibility and IRC on covering menus.

**Adding IRC.** If preservation is possible, a preserving completion can
satisfy IRC exactly when staffing satisfies IRC on sets of doctors who have
contracts. Global hospital IRC implies both IRC on covering menus and this staffing
condition. See `uniform_preservation_with_irc_iff` and
`profilewise_preservation_iff_uniform_preservation`.

### Testing contraction on covering menus

A pair menu offers two terms to one doctor in W, one to each other
doctor in W and nothing else. Suppose covering menus hire exactly W. Then the following two conditions are equivalent, with no restriction
on hiring from partial menus.

- Substitutability on covering menus holds and choices on pair menus are feasible.
- IRC on covering menus holds and each doctor's chosen term depends only on that
  doctor's offers on covering menus (`OwnOffersDetermineTerm`).

Under contraction a double hire would survive on a pair menu, so choices
are feasible on all covering menus. To compare a doctor's terms across two
menus, contract their union to each menu. In the reverse direction,
own-term independence applied twice to the same menu gives feasibility.
If a chosen term survives a menu reduction as an offer, restore all the
larger menu's chosen terms. IRC restores the original choice, and the
doctor's own offers have stayed the same. Thus that term was already
chosen on the smaller menu.

### Comparing completions

The comparison is by inclusion of chosen contracts on each menu. A greater
rule may admit more blocks. This ordering says nothing about which assignment
doctors prefer or which one an algorithm selects.

| Comparison class | Greatest rule | Existence condition |
| --- | --- | --- |
| All completions | `unrestrictedCompletion` keeps the hospital choice on feasible menus and takes everything elsewhere | Always |
| Substitutable completions | `allTermsOfChosenDoctors` takes every term of every selected doctor and equals the substitute envelope | Staffing is substitutable on sets of doctors with contracts |
| Uniformly preserving substitutable completions | `uniformCompletion` keeps the hospital choice on covering menus and uses `allTermsOfChosenDoctors` elsewhere | Under exact hiring on covering menus and pair-menu feasibility, substitutable completability and substitutability on covering menus |

For a fixed substitutable completion assume only that covering menus hire exactly
W and the original hospital chooses feasibly on pair menus.
Preservation at every ranking is equivalent to agreement on covering menus,
even if hiring on partial menus depends on the terms offered. Agreement
transfers contraction to the hospital, forcing feasibility and IRC on
all covering menus. With the staffing identity on all menus, preservation is
also equivalent to lying below the canonical rule pointwise. A single
preserving rule then exists exactly when the canonical rule is substitutable.

Even without assuming which doctors covering menus hire, pair-menu feasibility
suffices for `uniform_preservation_with_irc_iff_of_pairMenus`.
If one substitutable completion works at every profile, one can require IRC
exactly when staffing satisfies IRC on sets of doctors with contracts.

`PreservationCycle` gives two cycles with profilewise but no uniform
preservation. One violates IRC
and the other satisfies IRC but takes all three terms on the triple.
`PartialMenu` gives two preserving substitutable IRC completions
differing on just one of sixteen menus, where only the canonical rule
retains doctor B. `HiringIRC` separates a reversal in a hired doctor's
terms from a change in the hired set after a rejected offer is deleted.
Only the second rules out every IRC completion.

## Stability and locality

`Market.FixedPointStates hsub` is the raw Knaster–Tarski lattice. It requires
substitutability but no IRC. Raw state projections, finite convergence and
conditional ambient-lattice comparisons retain that boundary.

`Market.StableOutcomes hsub hcons` exposes the economic interpretation and
requests IRC. It is a reducible abbreviation of the raw carrier, not a distinct
proof-carrying type. In particular, clients should not rely on its extra
parameter to make the raw carrier inaccessible. Named optimal outcomes also
request IRC; their proofs and `stableEquivFixedPoints` supply the actual
stability guarantees.

`Market.Local` expresses absence of menu externalities separately from support.
`Market.Consistent.local` derives it from IRC. The base `Market` remains
support-only, so existing results without IRC retain their scope.
`MarriageMarket.local_toContractsMarket` proves locality directly for arbitrary partner
types, independently of finiteness or global IRC.

## Public-name migration

The associated constructor/operator lemma families follow these same names.
The stage changes identifiers and file locations; it does not strengthen or
weaken their mathematical hypotheses.

| Previous name | Current name |
| --- | --- |
| `ChoiceFunction.ofLinearOrder` | `ChoiceFunction.ofOptionLinearOrder` |
| `MarriageMarket.toMarket` | `MarriageMarket.toContractsMarket` |
| `Market.daFun` | `Market.deferredAcceptanceOperator` |
| `Market.daHom` | `Market.deferredAcceptanceOrderHom` |
| `MarriageMarket.gsStoppingTime` | `MarriageMarket.galeShapleyRoundBound` |
| `MarriageMarket.gs_stoppingTime_terminal` | `MarriageMarket.galeShapleyRoundBound_terminal` |
| `MarriageMarket.StableMatching.contractsEquiv` | `MarriageMarket.StableMatching.fixedPointEquiv` |
| `MarriageMarket.StableMatching.contractsOrderIso` | `MarriageMarket.StableMatching.fixedPointOrderIso` |

The proposal-algorithm correctness lemmas use `_via_fixedPoints` for the
fixed-point proof route. The separate economic-order translation theorem keeps
`_via_contracts`, which describes that theorem's proof route accurately.
The endpoint aliases `deferredAcceptance` and `womanProposingDeferredAcceptance`
remain documented aliases of the canonical optimal matchings; the actual
proposal algorithms are `galeShapley` and `galeShapleyComputable`.

## Canonical theorem names

| Removed compatibility wrapper | Use instead |
| --- | --- |
| `Market.outcomeOf_daFun_of_stable` | `Market.outcomeOf_stateOf_of_stable` |
| `Market.outcomeOf_stateOf` | `Market.outcomeOf_stateOf_of_stable` |
| `Market.eq_of_isFixedPt_of_outcomeOf_eq` | `Market.eq_of_isFixedPt_of_outcomeOf_eq_state` |

The direct classical correctness proof, contracts-derived proof and executable
refinement remain public: they relate different mathematical objects.

## Verification

With Lean 4.35.0 and the locked dependencies available, run the repository's
normal import checks and `lake build`. The default targets already include the
production root, API pins and test root. The namespace guard therefore covers
the new production modules; both counterexample modules and the new client
checks are compiled through `MathEconLibTest`.

Preserve the explicit `Fintype.card (M × W)` rejection-update bound. Generic
eventual stationarity does not replace this executable step budget. The
arbitrary-fuel function may stop before stationarity.

The existing pull-request CI performs the compiled checks. Its result must be
associated with the actual checked-out commit; source inspection and structural
checks alone are not a successful Lean build.

The edition-specific reference map is in [MatchingReferences.md](MatchingReferences.md).
The review-to-commit record is in [PR103ReviewChanges.md](PR103ReviewChanges.md).

## Completion follow-on

`Matching.SubstituteEnvelope` extends the existing hull characterization to arbitrary
substitutable completions. See [SubstitutableCompletionFollowup.md](SubstitutableCompletionFollowup.md)
for the precise scope, proofs, and remaining finite-certificate and
law-of-aggregate-demand formalization tasks.
