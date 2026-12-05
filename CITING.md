# Citing MathEconLib results

## BibTeX template

Replace the uppercase placeholders with the details of the formalization.
For a single result, link to the Lean declaration at the commit you used.
For a set of results, link to a versioned citation note that lists each
declaration’s fully qualified Lean name, commit-pinned source link, and
merged pull request.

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

You can cite a result as soon as it merges into `main`. If a result comes
from a paper or book, cite that source for the mathematical result and
MathEconLib for the Lean formalization.
