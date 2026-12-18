#!/usr/bin/env bash
# Skip API documentation generation only when the live publication matches.
set -euo pipefail

if [[ $# != 1 ]]; then
  echo "Usage: bash scripts/check-published-docs.sh REVISION" >&2
  exit 2
fi

pointer=$(mktemp)
trap 'rm -f "$pointer"' EXIT
skip=false

if [[ -z ${R2_BUCKET:-} || -z ${R2_ENDPOINT_URL:-} ]]; then
  echo "R2 is not configured. Building documentation."
elif ! AWS_DEFAULT_REGION=auto aws s3api get-object \
  --bucket "$R2_BUCKET" --key matheconlib/html/current.json \
  --endpoint-url "$R2_ENDPOINT_URL" "$pointer" >/dev/null; then
  echo "Cannot read the publication pointer. Building documentation."
elif ! published=$(python3 - "$pointer" <<'PY'
import json
import re
import sys

try:
    with open(sys.argv[1]) as source:
        pointer = json.load(source)
    prefix = re.fullmatch(r"matheconlib/html/([0-9a-f]{40})-[0-9]+-[0-9]+/", pointer["prefix"])
    if prefix is None or prefix[1] != pointer["revision"]:
        sys.exit(1)
except (OSError, ValueError, KeyError, TypeError):
    sys.exit(1)
print(prefix[1])
PY
); then
  echo "Cannot parse the publication pointer. Building documentation."
else
  status=0
  bash "$(dirname "$0")/docs-inputs-changed.sh" "$published" "$1" || status=$?
  case $status in
    0) echo "Documentation inputs differ from published revision $published." ;;
    1)
      echo "Documentation inputs match published revision $published. Skipping generation."
      skip=true
      ;;
    *) echo "Cannot compare documentation with published revision $published. Building documentation." ;;
  esac
fi
printf 'skip=%s\n' "$skip" >> "$GITHUB_OUTPUT"
