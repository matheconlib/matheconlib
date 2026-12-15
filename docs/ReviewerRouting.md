# Reviewer routing

These rules match MathEconLib design issues and PRs with reviewers from a
maintainer-curated roster.

## When routing runs

Route a PR when it opens ready for review or when a draft PR is marked ready.
Later pushes, edits to the title or description, comments, and CI updates
belong to the existing review round.

Route a design issue when it receives the `ready for review` label. Draft and
backlog items get no automated reviewer requests or assignments.

## Classification and routing records

The LLM classifier uses the title and description for both design issues and PRs,
plus the changed paths and diff for PRs. It suggests the primary subject and
cites one or two relevant paths or declarations, with a brief rationale.
For design issues, this evidence can refer to proposed paths or declarations.
The classifier also identifies material secondary subject areas for
outside-area reviewer selection.
Selection rules then choose reviewers from the maintainer-approved roster on
the PR's base branch, or on `main` for a design issue.

Keep a routing record visible to maintainers. Key each PR record to the PR
number and exact head SHA, and each design issue record to the issue ID and
revision assessed. Refresh the evidence when the PR head, title, or description
changes or the design issue is revised. Record the subject and its evidence,
material secondary subjects, reviewer selections, and carryover or triage
decisions. Keep raw diffs out of the record.

## Reviewer requests

- **Subject-area review — always.** Normally choose one available reviewer
  from the [reviewer directory](ReviewerExpertise.md) whose expertise best fits
  the contribution's primary subject. Among equally suitable reviewers, prefer
  the person least recently requested. Break any remaining tie at random.
- **Second reader.** Start with available roster members. Exclude the author
  and anyone already reviewing the item or already asked to review it. Use
  the pool whose listed expertise falls entirely outside the contribution's
  material subject areas, including secondary areas, when at least two eligible
  reviewers meet that condition. Otherwise, use the full available roster
  subject to the same exclusions. Choose the least recently requested
  reviewer in the resulting pool, breaking ties at random. If nobody is
  eligible, send the slot to a maintainer for triage. The second reader gives
  the contribution a fresh read, especially its assumptions, main claim,
  and exposition.
- **Architecture review — at maintainer discretion.** Flag the change for
  manual triage if it introduces a cross-cutting or potentially shared
  abstraction, changes a shared API, adds a second representation or a new
  dependency across layers, or leaves a genuine decision about where a
  definition or abstraction belongs. Record the specific trigger. A maintainer
  decides whether to request architecture review and whom to choose from the
  [Architecture list](ReviewerExpertise.md#architecture). Paths may support
  subject classification. Architecture ownership requires maintainer judgment.

When a PR implements a maintainer-confirmed linked design issue, carry over
its confirmed subject-area reviewer into the PR's subject slot if the PR still
fits the design topic and the reviewer remains eligible and available. If
carryover does not apply, record why and use the normal subject selection
rules. The PR's second reader can differ from the design issue's.

### Core process documents

For any PR that changes a document or template covered by
[Core Docs and Contributor Process](ReviewerExpertise.md#core-docs-and-contributor-process),
request a review from every reviewer listed in that area except the PR author.
If core process docs are the primary subject, these requests fill the
subject-area slot, including any eligible reviewer carried over from a linked
design issue. If another area is primary, apply its usual subject-review rule
as well. Include Core Docs and Contributor Process among the material areas
when determining who is outside the material areas for the second read.

## How requests are sent

The router sends GitHub review requests directly on PRs. On design issues,
it posts a `Reviewers` comment naming and @mentioning
the selected reviewers by role. Architecture requests follow the
maintainer's decision.

Exclude the author and send each reviewer one request, recording all roles
they cover. Keep a record of decisions and requests so reruns avoid repeating
design-issue mentions or PR requests that are pending, completed, or
deliberately removed. If the subject is unclear or a reviewer slot cannot be
filled, send it to a maintainer for manual triage with the reason.

Keep individual availability and reviewer feedback in the maintainers'
private notes. Use the existing [design-first guidance](../CONTRIBUTING.md#design-first-for-core-layers),
[design principles](../DESIGN.md), and [reviewing guide](REVIEWING.md) to assess
scope.

## Merge discretion

Maintainers decide when to merge. They may request additional reviews or
proceed with fewer under the repository's existing merge rules.
