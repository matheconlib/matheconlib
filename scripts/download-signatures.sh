#!/usr/bin/env bash
# Download the published signature index and every Markdown file it links into
# DIRECTORY, following the nested README.md index of each split module group.
set -euo pipefail

usage() {
  echo "Usage: bash scripts/download-signatures.sh DIRECTORY [BASE_URL]" >&2
  echo "BASE_URL defaults to https://mathecon.dev/docs/signatures." >&2
}
if [[ ${1-} == -h || ${1-} == --help ]]; then
  usage
  exit 0
fi
if [[ $# -lt 1 || $# -gt 2 || -z $1 ]]; then
  usage
  exit 2
fi
destination=$1
base=${2:-https://mathecon.dev/docs/signatures}
base=${base%/}

queue=(README.md)
seen=$'\nREADME.md\n'
index=0
while ((index < ${#queue[@]})); do
  file=${queue[index]}
  index=$((index + 1))
  mkdir -p "$destination/$(dirname "$file")"
  if ! curl -fsSL --connect-timeout 10 --max-time 120 --retry 2 "$base/$file" -o "$destination/$file"; then
    echo "Could not download $base/$file" >&2
    exit 1
  fi
  [[ $file == README.md || $file == */README.md ]] || continue
  directory=$(dirname "$file")
  while IFS= read -r link; do
    # Links are relative to their index. Refuse anything that could leave DIRECTORY.
    if [[ ! $link =~ ^[A-Za-z0-9_.-]+(/[A-Za-z0-9_.-]+)*\.md$ || /$link/ == */../* || /$link/ == */./* ]]; then
      echo "Refusing unexpected link $link in $file" >&2
      exit 1
    fi
    [[ $directory == . ]] && target=$link || target=$directory/$link
    [[ $seen == *$'\n'"$target"$'\n'* ]] && continue
    seen+="$target"$'\n'
    queue+=("$target")
  done < <(sed -n 's/.*](\([^)]*\.md\)).*/\1/p' "$destination/$file")
done
echo "Downloaded ${#queue[@]} signature files to $destination" >&2
