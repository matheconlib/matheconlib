# Design Doc and Pull request reviewer routing 

This doc contains guidlines for routing new PRs. Our goal is to route pull requests to 
someone with the right expertise. These will be implemented by an LLM-driven automated 
assignment system based on a human-maintained directory of expertise. We also aim to avoid 
concentrating reviews into a small group of reviewers' hands. 

## What to recommend

Use the PR title, description, changed paths, and relevant diff. Return a
topic reviewer or a manual-triage recommendation, an architecture-review
recommendation when warranted, and a short reason for each.

| What the PR changes | What to recommend |
| --- | --- |
| A documentation, theorem, or example change within an existing interface | Suggest a reviewer for that area. Use paths to identify the topic and the diff to check the scope. |
| A new shared abstraction, a change to a shared API, a second public representation of an existing concept, or a new import between layers | Suggest a topic reviewer and flag architecture review. Cite the declaration or import that triggered the flag and point to the design issue if one exists. |
| No clear primary area, an unclear scope, or no eligible reviewer | Send the PR to manual triage with the reason. Include any architecture concern supported by the diff. |

Use an opt-in roster of subject areas, architecture coverage, and availability.
Exclude the PR author. When eligible reviewers are equally suitable and
available, prefer the person least recently recommended in the pilot. Keep
individual availability and reviewer feedback in the maintainers' private
notes. Use the existing [design-first guidance](../CONTRIBUTING.md#design-first-for-core-layers),
[design principles](../DESIGN.md), and [reviewing guide](REVIEWING.md) to assess
scope.

## Proposed merge guidance

We recommend getting approval from at least two reviewers before merging.
Maintainers may make exceptions.

## First deliverable

Start with the decision table above and run it offline on about ten merged
PRs. Include the [bidder-problem docstring in #389](https://github.com/matheconlib/matheconlib/pull/389)
as a routine change in a core area, the [equilibrium API change in #333](https://github.com/matheconlib/matheconlib/pull/333)
as an architecture case, and at least one case where the pilot roster gives
no obvious match.

Ask a maintainer to record the expected topic, architecture flag, and need for
manual triage before comparing results. For each PR, record the recommendation,
the evidence, and where the maintainer would route it differently. Summarize
missed architecture changes, unnecessary flags, and unsuitable reviewer
matches. Use those cases to revise the table and decide whether to try
recommendations on live PRs.
