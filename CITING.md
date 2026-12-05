# Citing MathEconLib results

You can cite a result as soon as it merges into `main`. Give its fully
qualified Lean declaration name and link to the source at the exact Git
commit you used. To document the version MathEconLib accepted, link the
merged pull request and the declaration at its merge commit. Include a link
to passing CI for the cited revision when available.

A DOI is optional. If you use one, cite the DOI for the specific archived
version and include the declaration and merge links in the paper or citation
note.

If a result comes from a paper or book, cite that source for the mathematical
result and MathEconLib for the Lean formalization.

## Citing a set of results

A paper can use one bibliography entry for several Lean results. If one
MathEconLib commit contains every result in the version you used, cite that
commit. In the paper or a linked citation note, list the declarations, their
source permalinks, and the relevant merged pull requests.

If the results come from different snapshots, use one bibliography entry
that links to a versioned citation note. For each result, list its declaration
name, full commit SHA, source permalink, contributor credit, and merged pull
request. Link any CI evidence to the revision it checked.

## BibTeX template

Replace the uppercase placeholders with the details of the formalization.
Use a commit-pinned source URL for a single result or a versioned citation
note URL for a set of results.

```bibtex
@misc{CITATION-KEY,
  author       = {CONTRIBUTOR-NAMES},
  title        = {{Lean} Formalization of RESULT-OR-RESULT-SET in {MathEconLib}},
  year         = {YEAR},
  howpublished = {\url{SOURCE-OR-CITATION-NOTE-URL}},
  note         = {MathEconLib commit \texttt{FULL-COMMIT-SHA}}
}
```

For results cited at several commits, use
`note = {MathEconLib revisions listed in the linked citation note}`.
