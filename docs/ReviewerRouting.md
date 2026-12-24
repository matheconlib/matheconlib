# Reviewer routing

These rules match MathEconLib design issues and PRs with reviewers from a
maintainer-curated roster.

## When routing runs

Route a PR when it opens ready for review or when a draft is marked ready.
An open, ready PR outside the backlog with no routing record can also start
its first review round on a push, an edit to its title or description, a
change to its base branch, a review submission or dismissal, a reopen, or
removal of the `backlog` label.

If the PR already has a routing record, these events continue the existing
round with the recorded reviewer selections.

Route a design issue when it receives the `ready for review` label. Draft and
backlog items get no automated reviewer requests or assignments.

## Classification and routing records

The LLM classifier uses the title and description for both design issues and PRs,
plus the changed paths and diff for PRs. It suggests the primary subject and
cites one or two relevant paths or declarations, with a brief rationale.
For design issues, this evidence can refer to proposed paths or declarations.
The classifier also identifies material secondary subject areas for
outside-area reviewer selection.

Use the PR's actual base branch for the diff, including for stacked PRs.
Select reviewers from the [reviewer roster](ReviewerExpertise.md) on `main`
unless a maintainer explicitly approves another revision.

Keep a routing record visible to maintainers. For a PR, record the PR number,
base branch and SHA, head SHA, roster commit, and the version of the title
and description used for classification. For a design issue, record the
issue ID and the revision assessed.

Record the proposed subject, the paths or declarations and rationale that
support it, any material secondary subjects, reviewer selections, and
carryover or triage decisions. Keep raw diffs out of the record.

Reassess the classification and update its citations and rationale when a
design issue is revised or a PR's head, target branch, title, or description
changes.

## Reviewer requests

Apply any topic limits listed in the roster to every automated review role,
including carryover. A reviewer with a topic limit is eligible only when the
requested review covers a material topic within their listed scope.

- **Subject-area review — always.** Normally choose one available reviewer
  from the [reviewer directory](ReviewerExpertise.md) whose expertise best fits
  the contribution's primary subject. Among equally suitable reviewers, prefer
  the person least recently requested. Break any remaining tie at random.
- **Second reader.** Start with eligible, available roster members. Exclude
  the author and anyone already reviewing the item or already asked to review it.
  Use the pool whose listed expertise falls entirely outside the contribution's
  material subject areas, including secondary areas, when at least two eligible
  reviewers meet that condition. Otherwise, use the full pool of eligible,
  available roster members subject to the same exclusions. Choose the least
  recently requested reviewer in the resulting pool, breaking ties at random.
  If nobody is eligible, send the slot to a maintainer for triage. The second
  reader gives the contribution a fresh read, especially its assumptions, main
  claim, and exposition.
- **Architecture review — when a trigger matches.** Check for new imports
  across layers, changes to shared public signatures, a second representation
  of an existing concept, and cross-cutting abstractions or placement decisions.
  For design issues, use the proposed interface and its intended clients.
  Record the affected path, import, or declaration and link an example caller
  where available. Treat stability-pin changes as evidence to inspect, since a
  new pin may simply add test coverage.

  Automatically request review from an eligible, available reviewer on the
  [Architecture list](ReviewerExpertise.md#architecture) whose approved scope
  covers a clear trigger. Use the usual rotation among equally suitable reviewers. Send ambiguous triggers or triggers with
  no eligible reviewer to a maintainer with the evidence. Use the existing
  design-first process to decide where the abstraction belongs and which way
  imports should run.

When a PR implements a maintainer-confirmed linked design issue, carry over
its confirmed subject-area reviewer into the PR's subject slot if the PR still
fits the design topic and the reviewer remains eligible and available. If
carryover does not apply, record why and use the normal subject selection
rules. The PR's second reader can differ from the design issue's.

### Core process documents

Request the full [Core Docs and Contributor Process](ReviewerExpertise.md#core-docs-and-contributor-process)
group only when a change to a covered document or template alters repository
policy, key guidance (such as how to cite the library or contribute original
research), how contributors or maintainers work, or what a template asks
contributors to provide. Request every eligible, available member of the group
except the PR author.

Subject reviewers cover incidental edits, such as a README sentence summarizing
a result in the PR.

For changes that qualify for full-group review, the group's requests fill the
subject-area slot if core process is the primary subject, including any eligible
reviewer carried over from a linked design issue. If another area is primary,
apply its usual subject-review rule as well. Count Core Docs and Contributor
Process as a material area for second-reader selection.

## How requests are sent

On PRs, the router uses GitHub's built-in review requests. It keeps one
editable routing comment listing who was asked to review, which roles they
cover, and any roles that need maintainer attention.

On design issues, keep one editable `Reviewers` comment with a checklist
showing each reviewer’s roles and whether their review is outstanding.
@mention each reviewer when requesting their review and add them as an issue
assignee where GitHub allows it. Update the checklist when a review finishes.
Remove the assignment only if the router added it solely for review and the
reviewer has no remaining review roles. Preserve implementation assignments.

Architecture requests follow the same [readiness rules](#when-routing-runs)
and use the same delivery channels.

Record **Approve** and **Request changes** as completed verdicts for the
current review round. When a reviewer submits partial feedback using
**Comment**, keep the role marked as awaiting that reviewer in the routing
record, even if GitHub clears the review request.

Exclude the author. For design issues, also exclude anyone responsible for
implementing the design from independent review, even if someone else opened
the issue.

Send each reviewer one request per round, recording all roles they cover.
Before filling an open role, account for any existing manual or `CODEOWNERS`
requests that cover it.

On a rerun, refresh the evidence if the item changed. Preserve the recorded
reviewer selections for each role and honor deliberate removals. A rerun on an
unchanged item or after a cosmetic edit adds no reviewers.

After a substantive revision to an item that is ready for review, a maintainer
can reopen a review role. In the routing record, note the role, the current PR
head or design issue revision, and what needs another look. Rerun routing for
that role only. Keep the recorded reviewer if still eligible and available,
and reuse any outstanding request. Use the usual selection rules for that
role if a replacement is needed.

Manual workflow runs, including re-runs, require a merge maintainer and the
default branch. The routing script checks the triggering user's GitHub ID
against the human bypass actors in the [main merge ruleset](https://github.com/matheconlib/matheconlib/rules/26805968).
When that allowlist changes, update `MERGE_MAINTAINER_IDS` in
`scripts/reviewer_assign.py` as well. Automatic routing on PR and issue events
continues for all contributors.

If the subject is unclear or a reviewer slot cannot be filled, send it to a
maintainer for manual triage with the reason.

Keep individual availability and reviewer feedback in the maintainers'
private notes. Use the existing [design-first guidance](../CONTRIBUTING.md#design-first-for-core-layers),
[design principles](../DESIGN.md), and [reviewing guide](REVIEWING.md) to assess
scope.

## Merge discretion

Maintainers decide when to merge. They may request additional reviews or
proceed with fewer under the repository's existing merge rules.
