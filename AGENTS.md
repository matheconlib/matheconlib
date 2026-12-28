# Agent notes

## Pull requests

When drafting or opening a pull request, start from
`.github/pull_request_template.md` and fill in the applicable sections.
If you use `gh pr create`, pass the completed Markdown with `--body-file`.
If you use the GitHub API, submit it as the PR body.

## Declaration signatures

The [API reference](https://mathecon.dev/docs/) documents public declarations. The [signature index](https://mathecon.dev/docs/signatures/README.md) links a Markdown file for each top-level module; a module group too large for one file links a nested `README.md` index instead. From the checkout, download the index and every file it reaches into a scratch directory, then search with `rg`:

```sh
scratch=$(mktemp -d)
bash scripts/download-signatures.sh "$scratch"
rg 'declaration_name|signature_pattern' "$scratch"
```

The index's `Source revision:` line identifies the source commit. From the checkout, run `bash scripts/docs-inputs-changed.sh <revision> "$(git rev-parse HEAD)"`: exit 1 means the signatures match the checkout's library sources and documentation inputs; exit 0 means they differ, so read the Lean sources for anything changed; exit 2 means the comparison failed. The Lean sources in the checkout are authoritative.

## Design issues

When drafting or opening a design issue, start from the Markdown in the
**Proposal** field of `.github/ISSUE_TEMPLATE/design-proposal.yml` and fill in
the applicable sections. Pass the completed Markdown to `gh issue create`
with `--body-file`, or submit it as the issue body through the GitHub API.

Apply the `design` label if you have permission. If the issue opens without
the label, ask a maintainer to add it.

When the user asks you to mark a design proposal ready for review, apply
`ready for review` to start reviewer routing. If your GitHub account lacks
triage access, ask a maintainer to apply the label.

## Roadmap issues

When drafting or opening a roadmap issue, start from the Markdown in the
**Roadmap** field of `.github/ISSUE_TEMPLATE/roadmap.yml` and fill in the
applicable sections. Pass the completed Markdown to `gh issue create` with
`--body-file`, or submit it as the issue body through the GitHub API.

Apply the `roadmap` label if you have permission. If the issue opens without
the label, ask a maintainer to add it.
