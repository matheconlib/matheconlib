# Compare compiled declarations

This optional local command helps a reviewer distinguish an API change, a proof
dependency change, and a new use of an existing declaration. It makes no review
decision. It requires Lean from the project toolchain and Python 3.10 or later.

## Try the regression case

From the project root run `lake env bash scripts/review-evidence/test.sh`. The test builds
two versions of a small Lean module in temporary directories. Strengthening a
hypothesis changes a signature. Renaming a binder does not. A proof that now
uses `source` adds a caller, while mentioning `Other.source` in prose does not.

## Compare two builds

Use trusted inputs only. Lean imports may execute initializers. Never run
untrusted PR code in a privileged job or with credentials. Use isolated clean
worktrees at the reviewed base and head, build the same modules in each with
the project toolchain, and use the same trusted copy of this script for both.
Run the following in Bash, with BASE and HEAD set to absolute worktree paths.

```bash
set -eu
tool="$PWD/scripts/review-evidence/review.py"
out=$(mktemp -d)
modules=(MathEconLib.ContractTheory.HiddenAction MathEconLibExamples.ContractTheory.HiddenAction)
scan() (
  cd "$1"
  lake build "${modules[@]}"
  lake env python3 "$tool" scan "$out/$2.json" "${modules[@]}" > "$out/$2.sha"
)
scan "$BASE" base
scan "$HEAD" head
python3 "$tool" diff "$out/base.json" "$(cat "$out/base.sha")" \
  "$out/head.json" "$(cat "$out/head.sha")" "$out/review"
cat "$out/review.md"
```

Check both revision IDs against the PR. The scan checks Git cleanliness and
HEAD before and after reading. For experiments, `scan --local LABEL` explicitly
marks a snapshot as local and skips Git checks. Receipts check the snapshot
bytes. They cannot prove a build is current or authenticate a producer.
Keep results outside the worktrees and do not change artifacts during a scan.

## Read the evidence

* The JSON keeps both module lists, direct imports with public flags, selected
  artifact hashes and the full changed rows. Markdown shows up to six entries
  per list. Include tests and examples in the module lists to see their callers.
  Adding a module to the sample alone can introduce many apparent additions.
* The reader enumerates public artifact constants except private and internal
  names. Generated declarations may appear. It inspects bodies through the full
  imported environment. A null body list means unavailable. References include
  elaborator output. No callers in scope does not establish nonuse.
* Signatures hash structural expressions without term binder names or metadata.
  Universe names and binder kinds remain significant. This does not decide
  semantic equivalence. Lean's body hash is only a hint and can collide.
* Axiom lists use Lean's collector. Names outside propext, Classical.choice and
  Quot.sound are highlighted in JSON. Continue to run the project's proof
  integrity checks separately. This command does no kernel replay.

See [design discussion #1615](https://github.com/matheconlib/matheconlib/issues/1615).
