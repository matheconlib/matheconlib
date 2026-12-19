#!/usr/bin/env bash
# Publish documentation snapshots and the website's API HTML to an existing R2 bucket.
set -euo pipefail

if [[ $# != 1 ]]; then
  echo "Usage: bash scripts/upload-docs.sh OUTPUT_DIR" >&2
  exit 2
fi
release=false
if [[ ${GITHUB_REF:-} == refs/heads/main && (${GITHUB_EVENT_NAME:-} == push || ${GITHUB_EVENT_NAME:-} == workflow_dispatch) ]]; then
  :
elif [[ ${GITHUB_REF:-} == refs/tags/v* && ${GITHUB_EVENT_NAME:-} == push ]]; then
  if [[ ! ${GITHUB_REF_NAME:-} =~ ^v[0-9][0-9A-Za-z.+-]*$ ]]; then
    echo "Invalid release tag name: ${GITHUB_REF_NAME:-}" >&2
    exit 1
  fi
  release=true
else
  echo "R2 publication requires a main-branch push, manual main run, or v* tag push" >&2
  exit 1
fi
: "${R2_BUCKET:?Set the R2_BUCKET docs-production environment variable}"
: "${R2_ENDPOINT_URL:?Set the R2_ENDPOINT_URL docs-production environment variable}"
: "${AWS_ACCESS_KEY_ID:?Set the R2_ACCESS_KEY_ID docs-production environment secret}"
: "${AWS_SECRET_ACCESS_KEY:?Set the R2_SECRET_ACCESS_KEY docs-production environment secret}"
: "${GITHUB_RUN_ID:?Missing GitHub run ID}"
: "${GITHUB_RUN_ATTEMPT:?Missing GitHub run attempt}"

output_dir=$1
revision=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["revision"])' "$output_dir/metadata.json")
if [[ ! $revision =~ ^[a-f0-9]{40}$ || ! $GITHUB_RUN_ID =~ ^[0-9]+$ || ! $GITHUB_RUN_ATTEMPT =~ ^[0-9]+$ ]]; then
  echo "Invalid documentation revision or run identity" >&2
  exit 1
fi
prefix="matheconlib/snapshots/$revision/$GITHUB_RUN_ID-$GITHUB_RUN_ATTEMPT"
if [[ $release == true ]]; then
  prefix="matheconlib/releases/$GITHUB_REF_NAME"
fi
export AWS_DEFAULT_REGION=auto
# R2 needs the classic transfer client with recent AWS CLI releases.
# Keep this configuration out of the user's normal AWS profiles.
config_dir=$(mktemp -d)
trap 'rm -rf "$config_dir"' EXIT
export AWS_CONFIG_FILE="$config_dir/config"
aws configure set default.s3.preferred_transfer_client classic
# An R2 lifecycle rule expires snapshots/ after 90 days; releases/ and html/ have no rule.
for file in api-docs.db.gz lake-manifest.json metadata.json; do
  aws s3 cp "$output_dir/$file" "s3://$R2_BUCKET/$prefix/$file" \
    --endpoint-url "$R2_ENDPOINT_URL" --only-show-errors
done
# Metadata is uploaded last so it denotes a complete snapshot.
if [[ -n ${GITHUB_STEP_SUMMARY:-} ]]; then
  printf 'Database snapshot: `s3://%s/%s/api-docs.db.gz`\n' "$R2_BUCKET" "$prefix" >> "$GITHUB_STEP_SUMMARY"
fi

if [[ $release == true ]]; then
  exit 0
fi

# The website serves the HTML tree named by current.json under /docs/. Each run
# uploads a fresh tree and moves the pointer last, so readers never see a
# partial upload.
html_root="matheconlib/html"
html_prefix="$html_root/$revision-$GITHUB_RUN_ID-$GITHUB_RUN_ATTEMPT/"
# Skip the upload when a newer main commit changes documentation inputs; its own
# run publishes instead, and a re-run of an older commit cannot roll back.
latest=$(git ls-remote origin refs/heads/main | cut -f1)
if [[ $latest != "$revision" ]]; then
  status=0
  bash "$(dirname "$0")/docs-inputs-changed.sh" "$revision" "$latest" || status=$?
  case $status in
    0)
      echo "main is now at $latest with documentation changes; leaving the published HTML unchanged"
      exit 0
      ;;
    1) ;;
    *)
      echo "Cannot compare $revision with main at $latest" >&2
      exit 1
      ;;
  esac
fi
aws configure set default.s3.max_concurrent_requests 32
aws s3 sync "$output_dir/doc" "s3://$R2_BUCKET/$html_prefix" \
  --endpoint-url "$R2_ENDPOINT_URL" --only-show-errors
if aws s3api get-object --bucket "$R2_BUCKET" --key "$html_root/current.json" \
  --endpoint-url "$R2_ENDPOINT_URL" "$config_dir/current.json" >/dev/null 2>"$config_dir/current.err"; then
  if ! previous=$(python3 -c '
import json, re, sys
with open(sys.argv[1]) as pointer:
    prefix = json.load(pointer)["prefix"]
if not isinstance(prefix, str) or re.fullmatch(r"matheconlib/html/[^/]+/", prefix) is None:
    sys.exit(1)
print(prefix)
' "$config_dir/current.json" 2>/dev/null); then
    echo "Cannot parse matheconlib/html/current.json; leaving the published HTML unchanged" >&2
    exit 1
  fi
elif grep -q '(NoSuchKey)' "$config_dir/current.err"; then
  previous=
else
  cat "$config_dir/current.err" >&2
  echo "Cannot read matheconlib/html/current.json; leaving the published HTML unchanged" >&2
  exit 1
fi
printf '{"revision": "%s", "prefix": "%s"}\n' "$revision" "$html_prefix" \
  | aws s3 cp - "s3://$R2_BUCKET/$html_root/current.json" \
    --endpoint-url "$R2_ENDPOINT_URL" --content-type application/json --only-show-errors
# Keep the previous tree for readers who loaded a page before the switch.
aws s3api list-objects-v2 --bucket "$R2_BUCKET" --prefix "$html_root/" --delimiter / \
  --query 'CommonPrefixes[].Prefix' --output text --endpoint-url "$R2_ENDPOINT_URL" \
  | tr '\t' '\n' | while read -r tree; do
    if [[ $tree == "$html_root"/?*/ && $tree != "$html_prefix" && $tree != "$previous" ]]; then
      aws s3 rm --recursive "s3://$R2_BUCKET/$tree" --endpoint-url "$R2_ENDPOINT_URL" --only-show-errors
    fi
  done
if [[ -n ${GITHUB_STEP_SUMMARY:-} ]]; then
  printf 'Published HTML: `s3://%s/%s`\n' "$R2_BUCKET" "$html_prefix" >> "$GITHUB_STEP_SUMMARY"
fi
