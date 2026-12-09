# Reviewer routing

This document describes how an LLM-based routing system would use a
maintainer-curated directory to match new design issues and PRs to reviewers
with the right expertise and spread requests across the roster.

## Reviewer requests

The router directly assigns reviewers to design issues and PRs. It uses the
title and description for both, plus the changed paths and diff for PRs.

- **Subject-area reviewer — always.** Choose one available reviewer from the
  [reviewer directory](ReviewerExpertise.md) whose expertise best fits the
  contribution's primary subject. Among equally suitable reviewers, prefer
  the person least recently requested. Break any remaining tie at random.
- **Outside-area reviewer — always.** Randomly choose one available reviewer
  from the roster whose listed expertise is outside the contribution's
  primary subject area. Their job is to give the contribution a fresh read,
  especially its assumptions, main claim, and exposition.
- **Architecture reviewer — when needed.** Choose a reviewer from the
  [Architecture list](ReviewerExpertise.md#architecture) whom maintainers
  have designated for the affected APIs or layers. Request this review for
  a new shared abstraction, a change to a shared API, a second public
  representation of an existing concept, or a new dependency between
  layers. Record the change that triggered the request.

## How requests are sent

On PRs, the router sends GitHub review requests directly. On design issues,
it posts a `Reviewers` comment naming and @mentioning the selected reviewers
by role. When a PR implements a linked design issue, the router also
requests the same subject-area expert as on the design issue. The outside
reviewer can be different than the one on the design issue.

Exclude the author, send each selected reviewer one request, and skip anyone
already requested on the PR. If the scope is unclear or an assignment cannot
be filled, send it to a maintainer for manual triage with the reason.

Keep individual availability and reviewer feedback in the maintainers'
private notes. Use the existing [design-first guidance](../CONTRIBUTING.md#design-first-for-core-layers),
[design principles](../DESIGN.md), and [reviewing guide](REVIEWING.md) to assess
scope.

## Merge discretion

Maintainers decide when to merge. They may request additional reviews or
proceed with fewer under the repository's existing merge rules.
