# Citing MathEconLib results

You can cite a result as soon as it merges into `main`. If the mathematical
result comes from a paper or book, cite that work for the result and
MathEconLib for the Lean formalization. The Lean module documentation should
give the reference to the original work.

## What to cite

- **A module or area of the library.** Give the relevant module paths and
  link to the source file or directory at the commit on `main` that you used.
  Record the full commit SHA.
- **Specific declarations.** Give each declaration’s fully qualified Lean
  name and a source link pinned to the commit on `main` that you used. For a
  set of results, use one BibTeX entry that links to a versioned citation note.
  The note should list each declaration’s name and pinned source link. If the
  results span multiple commits, record the full commit SHA for each
  declaration in the note.

A versioned citation note is a short document linked at a fixed revision,
such as a file in the paper’s repository linked at a specific commit. Links
to merged PRs are optional and can show where contributions were accepted.
Use the pinned commit to identify the version you cite.

## BibTeX template

Replace the uppercase placeholders with the details of the cited material.
The template uses `\url` from the LaTeX `url` or `hyperref` package.

```bibtex
@misc{CITATION-KEY,
  author = {CONTRIBUTOR-NAMES},
  title  = {{Lean} Formalization of CITED-MATERIAL in {MathEconLib}},
  year   = {YEAR},
  note   = {MathEconLib commit \texttt{FULL-COMMIT-SHA}.
            \url{SOURCE-OR-CITATION-NOTE-URL}}
}
```

For a set of results spanning several commits, use this `note` field.

```bibtex
note = {MathEconLib revisions listed in the citation note.
        \url{CITATION-NOTE-URL}}
```

## Examples

### A module at one commit

To cite the material in `MathEconLib.Topic`, name that module in the text
and use its pinned source in the BibTeX entry.

```bibtex
note = {MathEconLib commit \texttt{FULL-COMMIT-SHA}.
        \url{https://github.com/matheconlib/matheconlib/blob/FULL-COMMIT-SHA/MathEconLib/Topic.lean}}
```

### A set of declarations at two commits

Use one BibTeX entry with the note field for several commits. Its linked
citation note could contain these two records, with the names, revisions,
and line ranges filled in for the declarations used.

```text
MathEconLib.Topic.firstResult
Commit: FIRST-FULL-COMMIT-SHA
Source: https://github.com/matheconlib/matheconlib/blob/FIRST-FULL-COMMIT-SHA/MathEconLib/Topic.lean#L10-L20

MathEconLib.Topic.secondResult
Commit: SECOND-FULL-COMMIT-SHA
Source: https://github.com/matheconlib/matheconlib/blob/SECOND-FULL-COMMIT-SHA/MathEconLib/Topic.lean#L30-L45
```
