# Reviewer routing 

This doc contains guidlines for routing new design issues and PRs. Our 
goal is to route new contributions to someone with related expertise. 
We aim to avoid concentrating reviews into a small group of reviewers' 
hands. These review assignments will be implemented by an LLM-driven 
automated assignment system based on a human-maintained directory 
of expertise. 

## What to recommend

Use the title, description, changed paths, and relevant diff. Return one
topic reviewer or a manual-triage recommendation, an architecture-review 
recommendation when warranted, and a short reason for each. If the review is for a 
PR implementation of a design issue, automatically ask the reviewers of that design 
issue to also review the PR. Also suggest one other randomly-selected reviewer from 
another subject area, to get an outside view. 

| What the PR/issue changes | What to recommend |
| --- | --- |
| A documentation, theorem, or example change within an existing interface | Suggest a reviewer for that area. Use paths to identify the topic and the diff to check the scope. |
| A new shared abstraction, a change to a shared API, a second public representation of an existing concept, or a new import between layers | Suggest a topic reviewer and flag architecture review. Cite the declaration or import that triggered the flag and point to the design issue if one exists. |
| No clear primary area, an unclear scope, or no eligible reviewer | Send the PR to manual triage with the reason. Include any architecture concern supported by the diff. |

Use the maintainer-curated [reviewer directory](ReviewerExpertise.md) to find
reviewers for the relevant subject areas, then check current availability.
Exclude the PR author.

Recommend architecture reviewers from the directory's
[Architecture list](ReviewerExpertise.md#architecture). Check that the
maintainers have designated the reviewer for the affected APIs or layers.
If no designated reviewer is eligible, send the architecture review to a
maintainer for manual triage.

When eligible reviewers are equally suitable and available, prefer the 
person least recently recommended. Otherwise randomize. 
Keep individual availability and reviewer feedback in the maintainers' private notes. Use the existing [design-first guidance](../CONTRIBUTING.md#design-first-for-core-layers),
[design principles](../DESIGN.md), and [reviewing guide](REVIEWING.md) to assess
scope.
