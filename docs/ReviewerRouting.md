# Reviewer routing

This document describes how an LLM-based routing system would use a
maintainer-curated directory to match new design issues and PRs to reviewers
with the right expertise and spread requests across the roster.

## What to recommend

Use the title and description for both design issues and PRs. For PRs, also
use the changed paths and relevant diff. Recommend one topic reviewer or
manual triage. Flag architecture review when warranted and give a short
reason for each recommendation.

| Proposed change | What to recommend |
| --- | --- |
| A documentation, theorem, or example change within an existing interface | Suggest a reviewer for that area. Use the affected modules and the proposed change to identify the topic. |
| A new shared abstraction, a change to a shared API, a second public representation of an existing concept, or a new import between layers | Suggest a topic reviewer and flag architecture review. Cite the declaration or import that triggered the flag and point to the design issue if one exists. |
| No clear primary area, an unclear scope, or no eligible reviewer | Send the contribution to manual triage with the reason. Include any architecture concern supported by the proposed change. |

Use the maintainer-curated [reviewer directory](ReviewerExpertise.md) to find
reviewers for the relevant subject areas, then check current availability.
Rank eligible topic reviewers by subject fit. Among equally suitable reviewers,
prefer the person least recently recommended. Break any remaining tie at random.

For a PR, also suggest one eligible roster member chosen at random from
outside the primary subject area, if one is available. Exclude the author
from every role and deduplicate reviewers across roles.

Recommend architecture reviewers from the directory's
[Architecture list](ReviewerExpertise.md#architecture). Check that the
maintainers have designated the reviewer for the affected APIs or layers.
If no designated reviewer is eligible, send the architecture review to a
maintainer for manual triage.

## When to request review

Send topic, architecture, and outside-area recommendations to maintainers
for follow-up. When a PR implements a linked design issue, also request
review automatically from eligible reviewers a maintainer recorded in the
issue description's `Reviewers` list. Skip anyone already requested on the PR.

Keep individual availability and reviewer feedback in the maintainers'
private notes. Use the existing [design-first guidance](../CONTRIBUTING.md#design-first-for-core-layers),
[design principles](../DESIGN.md), and [reviewing guide](REVIEWING.md) to assess
scope.
