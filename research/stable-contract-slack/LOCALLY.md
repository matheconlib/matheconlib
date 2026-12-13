# Local refusal budgets

Extension of the stable-contract gap note, by Sven Hardy Benson with AI assistance.
For any particular agent, take any collection of comparison contracts absent from
the stable outcome that the agent rejects when offered one at a time. The number
of those contracts cannot exceed the number of *that agent's own* incumbent contracts
absent from the comparison. Other agents' slack cannot fund this agent's refusals.

Proof: let R be the refusal set and I the agent's contracts common to the outcomes.
Choose from the menu consisting of the incumbent outcome plus R. Substitutes keep
all of R rejected, so all chosen contracts must be incumbent and within the agent's
support. On the smaller menu I∪R the agent accepts everything by comparison
individual rationality and substitutes. Aggregate demand implies
|I|+|R| is at most the number of her incumbents. Subtract |I|.
Pairwise stability ensures each new comparison contract has at least one
refusing endpoint. The general finite-set theorem also gives a distinct-incumbent
embedding, not just a count.

Repro: `lake env bash research/stable-contract-slack/check.sh`.
The scope is about contract counts, not social welfare. Lean does not establish priority.
