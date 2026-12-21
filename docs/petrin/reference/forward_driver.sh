# Source from docs/petrin. Load the exact upstream driver at the comparison commit.
repo=${UNIFIED_REPO:-$PWD/.local/unified_repo}
repo=$(cd "$repo" && pwd)
[[ $(git -C "$repo" rev-parse HEAD) = 6c250494e10d57d15b3abe13a3141ce9a233f605 ]]
git -C "$repo" diff --quiet HEAD -- pyblp
git -C "$repo" show HEAD:benchmarks/petrin.py > reference/petrin_upstream.py
"$PY" -c 'import pyblp; assert pyblp.__version__=="1.3.0"'
