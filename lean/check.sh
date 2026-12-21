#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
packages="${MATHLIB_PACKAGES:-$PWD/.lake/packages}"
test -d "$packages/mathlib/.lake/build/lib/lean/Mathlib" || {
    echo 'Fetch pinned dependencies in lean/ with lake exe cache get first.' >&2
    exit 1
}
python3 -B dependencies.py
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
if [[ -n "${LEAN_BINARY_MIRROR:-}" ]]; then
    # Only for a separately byte-checked local mirror of the pinned cache.
    export LEAN_PATH="$out:$LEAN_BINARY_MIRROR"
else
    for package in mathlib plausible LeanSearchClient importGraph proofwidgets aesop Qq batteries Cli; do
        dir="$packages/$package/.lake/build/lib/lean"
        if test -d "$dir"; then LEAN_PATH="$LEAN_PATH:$dir"; fi
    done
fi
compiler="${LEAN_BIN:-lean}"
"$compiler" --version | tee "$out/version"
grep -Fq 'version 4.33.1,' "$out/version"
grep -Fq 'commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6' "$out/version"
while read -r name; do
    printf 'Checking %s\n' "$name"
    "$compiler" -DwarningAsError=true -o "$out/${name%.lean}.olean" "$name" | tee "$out/$name.log"
done < modules.txt
cp Routes.lean.in "$out/Routes.lean"
printf 'BEGIN ROUTES\n'
"$compiler" -R "$out" -DwarningAsError=true "$out/Routes.lean" | tee "$out/routes.log"
grep -Fxq 'Proof dependency routes passed.' "$out/routes.log"
printf 'END ROUTES\n'
python3 -B inspect_reports.py "$out"
