#!/usr/bin/env bash
# Optional timing build for Linux x86-64. This does not verify the executable.
set -euo pipefail

if [[ $# != 3 ]]; then
  echo "Usage: bash $0 RATTLE_EXECUTABLE RATTLE_REPOSITORY OUTPUT" >&2
  exit 2
fi

lib="$2/rattle/library"
here=$(cd "$(dirname "$0")" && pwd)
"$1" build --unproved -O3 --threads 2 --crate-name inverse --output "$3" \
  --library-crates core,os,access,heap,global,alloc,std \
  --edition inverse/2021 --no-debug-assertions inverse \
  "core=$lib/core/src/lib.rt" \
  "os=$lib/os/src/lib.rt,core" \
  "access=$lib/access/src/lib.rt,core,os" \
  "heap=$lib/heap/src/lib.rt,core,access,os" \
  "global=$lib/global/src/lib.rt,core" \
  "alloc=$lib/alloc/src/lib.rt,core,global" \
  "std=$lib/std/src/lib.rt,core,access,alloc,global,heap,os" \
  "inverse=$here/mixed_logit_inverse.rs,core,std"
