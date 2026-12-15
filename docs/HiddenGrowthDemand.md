# Hidden Growth: quantitative counterfactual demand identification

**Status:** AI-assisted, fork-local research prototype. Written proof and candidate Lean source; no compiler exit or axiom audit has yet been observed. No upstream implementation or review request. Base revision: `15571b466fc0b383e2f978376601c715198670bc`; Lean/Mathlib v4.36.0.

## Economic contract and exact scope

A nonempty finite set S of prices and exact quantities q(s) describes a single product in fixed market conditions. A model is a real-valued nonnegative schedule D with a supplied L ≥ 0 and
D(x) ≤ D(y) + L max(y-x,0) for all real x,y.
For x≤y, reversing the arguments gives nonincreasing demand and the forward inequality bounds the decline by L(y-x). Conversely those two restrictions imply the directed inequality by cases. This is deterministic partial identification, not statistical inference or structural demand rationalization. Only nonnegative prices are interpreted as revenue. Demand is quantity, not a purchase probability, and may exceed one.

## HG-01: sharp extension and attainability

Pairwise data consistency means q≥0 on S and the directed inequality for all pairs in S. The lower envelope is max(0, max_s(q(s)-L max(p-s,0))); the upper envelope is min_s(q(s)+L max(s-p,0)). Triangle inequality proves the directed bound for each envelope; diagonal terms and pairwise consistency prove interpolation. Every admissible D is between them. For any v in the identified interval at p, clamp the constant v between the envelopes at every x. Pointwise min/max preserve the directed inequality, giving an admissible witness attaining v at p, including collapsed intervals. Thus existence is equivalent to consistency, and the identified set is exactly the closed interval. Empty S is excluded; without data, arbitrary nonnegative constant schedules are possible. No new core API is introduced.

## HG-02: exact local width

For adjacent observations a≤p≤b, with no observation strictly inside (a,b), other data are redundant. The endpoints are max(q(b), q(a)-L(p-a)) and min(q(a), q(b)+L(b-p)). Let Δ=q(a)-q(b), t=L(p-a), u=L(b-p). The width is min(Δ,t+u-Δ,t,u). It vanishes when Δ=0 or Δ=L(b-a); otherwise its largest value in the gap is min(Δ,L(b-a)-Δ), attained at the midpoint. The latter maximum follows from the identity; not separately encoded in the current Lean file.

## HG-03: sharp fixed-grid bound

Two compatible models that agree at bracket endpoints differ by at most L(b-a)/2 at every intermediate p. For any gap (a,b), define δ=L(b-a)/2 and
- early(x)=max(0, δ-L max(x-a,0));
- late(x)=min(δ,L max(b-x,0)).
Both schedules are nonnegative and meet the slope bound. They equal δ on x≤a and zero on x≥b. At the midpoint early=0 and late=δ. Choosing data from early shows sharpness for ANY fixed grid with no observation inside that gap, not just the two-observation grid. Thus for a grid with maximum gap H the worst-case identified width over all consistent data is LH/2. With n≥2 distinct prices including endpoints of [a,b], H≥(b-a)/(n-1) by telescoping; equally spaced prices attain it. The optimal absolute-error prediction is the midpoint of the interval, with worst-case error LH/4. The current Lean file encodes the bracket bound and sharp witness; the sorted-grid telescoping and midpoint minimax corollaries are written-only pending a separate small proof.

## Concrete economic client

At prices 1 and 3, observe quantities 8 and 4, with L=4. At price 2, demand can be any value in [4,8]. The candidate Lean theorem constructs two explicit schedules, each agreeing with both observations and satisfying the constraints, with opposite strict revenue rankings for prices 2 and 3. This is a two-price decision comparison, not a claim about an optimal price on a continuum.

## Next gate: joint counterfactual regret

For finite menu P, all prices ≥ marginal cost c, the lower envelope is itself admissible so it gives the worst-case profit of every price simultaneously. The next distinct result should optimize pairwise revenue differences over jointly feasible demand values. For a pair p≤r, the joint feasible set of (x,y) is precisely the intersection of the two sharp marginal intervals with 0≤x-y≤L(r-p): necessity is immediate; sufficiency follows from adding the pair to the original observations, with care if either is observed or p=r, and applying the finite extension theorem. This is a proposed next theorem, not yet implemented. Pairwise sufficiency is enough for exact pure worst-case regret on a finite menu; randomized regret requires the joint constraints over the whole menu. No prior probability or generic robust-choice hierarchy.

## Prior art and coordination

- McShane and Whitney classical extension construction; asymmetric/semi-Lipschitz extensions are also established (see [Absolutely minimal semi-Lipschitz extensions](https://pmc.ncbi.nlm.nih.gov/articles/PMC12528290/)). This is an economic specialization, not a claim of novel extension theory.
- Dirk Bergemann and Karl Schlag (2011), [Robust monopoly pricing](https://doi.org/10.1016/j.jet.2011.10.018).
- Benjamin R. Handel, Kanishka Misra, James W. Roberts (2013), [Robust firm pricing with panel data](https://doi.org/10.1016/j.jeconom.2013.02.007). Their statistical/structural setting is different; do not claim novelty of pricing with partially identified demand.
- The original Erdős 514 cardinal classification inspired the question, not the proof. No dependency or application claim for that theorem.
- Repo paths and APIs inspected at the fork base and upstream tree: ValueDistribution/Demand, UniformPricingGrid, Choice/Maximizers, existing BoundedExclusion example. Purchase-probability demand and known-objective grid discretization differ from this ambiguity result; no identical filename found in the upstream tree. This is not an exhaustive declaration-level duplicate or literature audit.
- Related upstream designs: #234, #193, #400, #455, #519, #457, #273. Bo's explicit request in [PR #419](https://github.com/matheconlib/matheconlib/pull/419#issuecomment-7393910486) to defer new econometrics PRs remains controlling. This work stays in the Svyable fork until coordinated approval.

## Verification gate

Run `lake env lean MathEconLibExamples/Econometrics/CounterfactualDemand.lean` and `lake build MathEconLibExamples` at exact head. Audit #print axioms for identifiedSet_eq_Icc, adjacent_width, grid_disagreement, grid_gap_sharp, two_price_ranking_reversal. Accept only standard axioms (propext, Classical.choice, Quot.sound), exit 0 and zero sorry/axiom placeholders. CI must be observed at exact head; a draft or source text is not certification. Boundary regression targets: L=0, coincident bracket endpoints, inconsistent data, singleton and empty observation sets, flat and saturated observed drops, all intermediate quantities. Review import style and warnings before any upstream request.
