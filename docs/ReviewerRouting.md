# Reviewer routing

These rules match MathEconLib design issues and PRs with reviewers from a
maintainer-curated roster.

## When routing runs

Route a PR when it opens ready for review or when a draft PR is marked ready.
Later pushes, edits to the title or description, comments, and CI updates
belong to the existing review round. When a PR reopens, carry forward the
selections in its existing routing record and refresh the evidence as needed.

Route a design issue when it receives the `ready for review` label. Draft and
backlog items get no automated reviewer requests or assignments.

## Classification and routing records

The LLM classifier uses the title and description for both design issues and PRs,
plus the changed paths and diff for PRs. It suggests the primary subject and
cites one or two relevant paths or declarations, with a brief rationale.
For design issues, this evidence can refer to proposed paths or declarations.
The classifier also identifies material secondary subject areas for
outside-area reviewer selection. For each secondary area, explain which
assumption, declaration, or part of the proposed interface calls for that
area's expertise.

Use the PR diff against its actual target branch, including for stacked PRs.
For both PRs and design issues, select reviewers from a pinned,
maintainer-approved roster revision from `main`. A maintainer can explicitly
approve a different revision.

Keep a routing record visible to maintainers. For a PR, record its number,
base branch and SHA, head SHA, title and description revision, and roster
commit. For a design issue, record its ID, assessed revision, and roster
commit. Refresh the evidence when the PR is retargeted, its base or head
changes, its title or description is edited, or the design issue is revised.
Record the subject and its evidence, material secondary subjects and their
rationales, reviewer selections, and carryover or triage decisions. Keep raw
diffs out of the record.

## Reviewer requests

- **Subject-area review — always.** Normally choose one available reviewer
  from the [reviewer directory](ReviewerExpertise.md) whose expertise best fits
  the contribution's primary subject. Among equally suitable reviewers, prefer
  the person least recently requested. Break any remaining tie at random.
- **Second reader.** Start with available roster members. Exclude the author
  and anyone already reviewing the item or already asked to review it. Use
  the pool whose listed expertise falls entirely outside the contribution's
  material subject areas, including secondary areas, when at least two
  eligible reviewers meet that condition. In the pilot baseline, use the
  broader available roster subject to the same exclusions when fewer than
  two outsiders are eligible. Choose the least recently requested reviewer
  in the resulting pool, breaking ties at random. If nobody is eligible,
  send the slot to a maintainer for triage. The second reader gives the
  contribution a fresh read, especially its assumptions, main claim, and
  exposition.
- **Architecture review — when a trigger matches.** Check for new imports
  across layers, changes to shared public signatures, a second representation
  of an existing concept, and cross-cutting abstractions or placement decisions.
  For design issues, use the proposed interface and its intended clients.
  Record the affected path, import, or declaration and link an example caller
  where available. Treat stability-pin changes as evidence to inspect, since a
  new pin may simply add test coverage.

  Automatically request review from an eligible, available reviewer on the
  [Architecture list](ReviewerExpertise.md#architecture) whose approved scope
  covers a clear trigger. Use the usual rotation among equally suitable
  reviewers. Send ambiguous triggers or triggers with no eligible reviewer
  to a maintainer with the evidence. Use the existing design-first process to
  decide where the abstraction belongs and which way imports should run.

For carryover, record the linked design issue, the confirmed subject-area
reviewer, and the maintainer's confirmation of both, such as a link to their
comment on the PR. Carry that reviewer into the PR's subject slot if the PR
still fits the design topic and the reviewer remains eligible and available.
If carryover does not apply, record why and use the normal subject selection
rules. The PR's second reader can differ from the design issue's.

### Core process documents

For substantive changes to policy, contributor process, or a covered template,
request a review from every eligible, available reviewer in
[Core Docs and Contributor Process](ReviewerExpertise.md#core-docs-and-contributor-process).
If core process docs are the primary subject, these requests fill the
subject-area slot, including any eligible reviewer carried over from a linked
design issue. If another area is primary, apply its usual subject-review rule
as well. In either case, count Core Docs and Contributor Process as a material
area for the second read.

Route incidental edits, such as a README summary of a result proved in the
PR, with the contribution they describe. Send unclear cases to a maintainer
with the evidence.

## How requests are sent

The router sends GitHub review requests directly on PRs.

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

If the subject is unclear or a reviewer slot cannot be filled, send it to a
maintainer for manual triage with the reason.

Keep individual availability and reviewer feedback in the maintainers'
private notes. Use the existing [design-first guidance](../CONTRIBUTING.md#design-first-for-core-layers),
[design principles](../DESIGN.md), and [reviewing guide](REVIEWING.md) to assess
scope.

## Pilot and activation

Start in read-only mode (`dry-run` in the PR workflow). Use a small batch of
new arrivals to check whether maintainers agree with the classifications and
handoffs. Keep named trial results and individual availability with
maintainers. Public Actions summaries omit proposed reviewer names.

Replay recent PRs and design issues in arrival order, linking confirmed
designs to their implementations. Include bursts of related PRs, cross-area
work, cases with zero or one eligible outside reader, and specialists being
unavailable. Use the same arrivals and review durations within each
comparison. When estimating review durations, use separate assumptions for
small edits and foundational changes.

- Compare the broader-roster fallback with an opt-in outside-reader pool
  that hands the slot to a maintainer when fewer than two eligible reviewers
  are under the workload cap.
- Compare least recently requested with fewest outstanding reviews, and
  selection with and without a cap. Repeat random tie-breaks.
- Compare full process-group review on any covered file change with review
  limited to substantive changes.

Report aggregate median and peak outstanding workload per reviewer, workload
on the busiest two reviewers, coverage of both reads, and maintainer handoffs.
Count a reviewer covering multiple roles on the same item once. Check that
repeated events add nobody, partial feedback leaves the review open, and
finishing a design review clears only the router's review-only assignment.

The first implementation evaluates changed paths on PRs targeting `main`.
Use replay to test cases beyond that scope. Before live requests or reviewer
assignments, maintainers choose the routing rules and approve the first
rollout scope. Enable live routing with a separate configuration change.

## Merge discretion

Follow the [existing review rules](../CONTRIBUTING.md#review). The default
recommendation is two approvals, and PRs touching core layers require
maintainer review. An allowlisted maintainer decides whether to enqueue an
approved PR once required checks pass and review requests have been addressed.
