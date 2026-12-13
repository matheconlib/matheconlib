# The exact contract-count gap in stable markets

Sven Hardy Benson, with ChatGPT assistance. Research draft, not an upstream or registry submission.

Let X be a finite stable outcome; let Y be any finite individually rational outcome.
Contracts are counted, not weighted welfare or quantities of goods. On the common menu
X∪Y, write P and Q for the contracts accepted by their respective buyers and sellers.
Write I=X∩Y, D=(Y\X)\(P∪Q) and J=(P∩Q)\X. Under only P,Q⊆X∪Y, the exact signed identity is

    2|X| + |J| = |Y| + |I| + |D| + |X\P| + |X\Q| + (|P|−|Y|) + (|Q|−|Y|).

Proof: count each accepted incumbent on each side, and then count new contracts
accepted by at least one side, adding a second count just for J. Partition Y into the
common contracts I and the new contracts. Substitutes transfer joint full-menu acceptance
of a new contract down to its singleton offer against X, so stability forces J to be empty.
Aggregate demand and individual rationality of Y give |P|,|Q|≥|Y|, by summing separately
over buyer and seller fibers. Thus the overlap bound holds and equality occurs exactly
when both demand increments, both incumbent abandonment counts, and joint refusals vanish.
The proof works for arbitrary agent and contract types; only the two compared outcomes
must be finite. No rationalization, IRC, strict rankings or finite-agent assumptions are introduced.

The overlap inequality alone is already on fork main in `MathEconLib/Matching/Contracts/StableSizeBound.lean` (#37, regression fix #38). This package adds the exact decomposition and equality test; it is not a second implementation of the base bound.

### Exact Lean endpoints

The proof modules are `MathEconLib.Matching.Contracts.StableContractSlack` and
`MathEconLib.Matching.Contracts.StableContractMarket`. The audit imports the
latter and asks Lean to print all seven transitive axiom sets.

- `ContractSlack.signed_balance`: the assumption-free accounting law for feasible selections.
- `Market.stable_contract_slack`: nonnegative decomposition on MathEconLib's existing `Market`.
- `Market.stable_contract_overlap_bound`: contracts extension of the overlap bound.
- `Market.stable_contract_overlap_eq_iff`: exact equality diagnosis.

The Python replay checks 28,561 signed controls, the known sharp half-size example,
and five feasible markets isolating the five slack terms. Necessity controls are not Lean claims.
Without aggregate demand, both sides may choose the incumbent whenever offered and
all new contracts otherwise. This is substitutable, but leaves one stable incumbent
against an arbitrarily large individually rational new set.
Without substitutes, use one buyer and one seller with one incumbent a and m fresh contracts.
Both sides strictly prefer a-containing bundles when offered. Among such bundles, with
fresh set T, rank by |T|+(-1)^|T| on one side and |T|−(-1)^|T| on the other,
using a fixed strict tie-break. Without a choose the entire menu.
From any nonempty new offer, the first side rejects one fresh contract at odd offer size,
and the second rejects one at positive even size. Choice sizes are monotone across menus:
with a, the size is k or k+1 for k fresh offers, and without a the size is k.
Thus X={a} is stable even against setwise offers, but the set of all m fresh contracts
is individually rational. No finite test is used as proof of this parametric argument.

### Provenance and replay

Gutin, Neary and Yeo, [arXiv:2505.24637, Theorem 3](https://arxiv.org/pdf/2505.24637#page=13)
already prove the overlap bound in one-to-one matching and discuss richer settings.
[Hatfield and Kominers (2017)](https://doi.org/10.1016/j.geb.2016.01.002) provide the
contract-choice setting and analyze two stable outcomes. This work uses Scott Duke
Kominers's existing MathEconLib definitions and the existing set-fiber counting API,
without copying or modifying them. The exact contracts gap decomposition was not found
in the sources inspected; historical priority is not asserted.

```sh
lake exe cache get
lake build MathEconLib.Matching.Contracts.StableContractMarket
lake env bash research/stable-contract-slack/check.sh
```

Local source-interface replay used Lean 4.33.1 with Mathlib 0df444a and unchanged
MathEconLib source modules from the fork's pinned base. Dedicated CI targets the
fork's native Lean 4.36.0. Configuration is not evidence of a passing run. For a native receipt, check that the workflow's `Source HEAD` matches the PR head, and that the final job logs contain both `7 named transitive axiom audits: standard only` and `STABLE_CONTRACT_SLACK_EXIT=0`.

The fork-wide gate also checks environment lints in the inherited Shapley module.
