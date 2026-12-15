# Fewest blocking contracts is a minimum vertex cover

**Author:** Sven Hardy Benson, 2026-12-13.
**Label:** candidate-novel; priority not independently refereed.
**Audit update 2026-12-15:** deep audit in `docs/EconPriorityAudit.md`
(adds Biró–Manlove–Mittal and Aizerman–Malishevski distinctions);
label unchanged, NP-hardness remains written-only.
**Status:** equivalence proved in Lean
(`MathEconLib/Matching/Contracts/BlockingVertexCover.lean`), triangle example
in `MathEconLibTest/Matching/BlockingVertexCover.lean`, checker
`scripts/tests/check_blocking_vertex_cover.py`. The NP-hardness consequence
below is **written, not formalized in Lean**. Palomar package prepared
below; **not submitted** — submission requires Sven's explicit approval.
Upstream MathEconLib PR likewise not opened.

## Theorem

One firm, one incumbent contract, and contracts whose workers always
accept, so a contract blocks the incumbent outcome exactly when the firm
chooses it from the menu consisting of the incumbent and that contract.
The analyst observes individually rational pair outcomes: for each observed
pair, the firm accepts both contracts together.

If the firm's choice function is substitutable and satisfies the law of
aggregate demand and is consistent with the observed pairs, then its set of
blocking contracts is a vertex cover of the observed pairs. Conversely,
every vertex cover is realized exactly as the blocking set of such a choice
function. Hence the achievable blocking-set cardinalities are exactly the
vertex-cover cardinalities: **the fewest possible blocking contracts is a
minimum vertex cover.**

**Necessity.** If neither contract of an observed pair blocked,
substitutability would keep both unchosen from the menu containing the
incumbent and the pair, so at most one contract is chosen there; but the
law of aggregate demand and acceptance of the pair together force at least
two.

**Sufficiency.** Given a cover `K`, let the incumbent have priority over
contracts outside `K`: contracts in `K` and the incumbent are always
chosen, and a contract outside `K` is chosen only when the incumbent is
absent and it is the least outside contract on the menu. The last clause is
forced by the law of aggregate demand (a menu of outside contracts must
still yield a choice), and it is exactly what makes each observed pair —
which contains a cover contract — accepted together while no outside
contract blocks. Both hypotheses are necessary: dropping aggregate demand
or substitutability admits consistent choice with zero blockers on a pair
(checker falsifiers).

**Triangle.** Three observed pairs forming a triangle force two blockers,
although each pair alone forces only one (Lean test file).

## Complexity consequence (written)

Deciding, given observed pairs and `k`, whether some substitutable,
aggregate-demand choice function consistent with the observations has at
most `k` blocking contracts is NP-hard, by the identity reduction from
vertex cover via the equivalence above — even with one firm, one incumbent
contract, and workers who always accept. This paragraph is a written
consequence of the Lean equivalence plus classical NP-hardness of vertex
cover; no complexity theory is formalized in Lean here.

## Prior-art audit (2026-12-13)

- Lehmann, *Revealed Preferences for Matching with Contracts*,
  arXiv:1908.08823 (2019, rev. 2020): many-to-many matching with contracts
  in a revealed-preference framework, stable agreements, lattice structure,
  Gale–Shapley-type algorithm. It studies stable agreements; it does not
  ask what individually rational pair observations alone force about the
  number of blocking contracts, and contains no vertex-cover equivalence.
- Demuynck–Salman, *On the revealed preference analysis of stable
  aggregate matchings*, Theoretical Economics 17 (2022) 1651–1682:
  rationalizability of an observed aggregate matching, minimum matches /
  types to remove (latter NP-complete). Different object (type preferences,
  given aggregate matching) from pair observations constraining one firm's
  substitutable aggregate-demand choice against a fixed incumbent; closest
  NP-hardness-in-revealed-preference-matching relative, cite and distinguish.
- Searches run: vertex cover + blocking contracts + substitutable +
  aggregate demand + observed outcomes; minimum blocking set + revealed
  preference + matching with contracts + NP-hard. No statement of this
  equivalence was found. Closest relatives are revealed-preference
  rationalizability/minimum-deletion NP-completeness results in allocation
  settings, which ask a different question (restoring rationalizability by
  deletions, not forced blockers). Label stays candidate-novel until
  refereed.

## Palomar package (prepared, not submitted)

Palomar accepts new economics results without an open-problem source; the
statement file may import only Mathlib, so definitions are restated there,
while the proof may depend on MathEconLib.

- Metadata: `docs/blocking-vertex-cover/formalization.yaml` (added
  2026-12-15; previously missing), mirroring the stable-bound package.
- Statement (Mathlib-only restatement):
  `docs/blocking-vertex-cover/Statement.lean.txt` — choice function,
  substitutability, aggregate demand, observed pairs, vertex cover,
  blocking set, consistency, and the exact equivalence/cardinality
  statements. Kept outside the lake libraries so its placeholder proof is
  never built by CI; at submission time it becomes the Palomar statement
  file verbatim.
- Proof: `MathEconLib.Matching.BlockingVertexCover` in this repository.
- Suggested title: "Fewest blocking contracts is a minimum vertex cover".
- Suggested description: theorem above, triangle example, both hypotheses
  necessary, NP-hardness consequence labelled written, Lehmann
  revealed-preference predecessor disclosed.
