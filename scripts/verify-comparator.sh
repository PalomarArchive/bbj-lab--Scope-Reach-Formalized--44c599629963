#!/usr/bin/env bash
# Linux verification with the Palomar pins recorded on 2026-09-21.
# Uses the stable compiler on the same release line for the Comparator tool;
# the submitted development and its exporter remain on Lean 4.33.1.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cache=${PALOMAR_COMPARATOR_CACHE:-"$root/.cache/palomar-comparator"}
for program in git lake elan cargo go python3; do command -v "$program" >/dev/null; done
[ "$(uname -s)" = Linux ] || { echo 'This full sandbox/NanoDa check requires Linux.' >&2; exit 1; }
checkout() {
  local url=$1 directory=$2 revision=$3
  if [ ! -d "$directory/.git" ]; then git clone --filter=blob:none "$url" "$directory"; fi
  git -C "$directory" fetch --depth 1 origin "$revision"
  git -C "$directory" checkout --detach "$revision"
}
mkdir -p "$cache/bin"
checkout https://github.com/leanprover/comparator.git "$cache/comparator" 575674928e239f5bc452aab72d1dd7b0f1326494
checkout https://github.com/leanprover/lean4export.git "$cache/lean4export" 15f6055e299ad5b89345e533cc2192f4cc00f659
checkout https://github.com/robsimmons/nanoda_lib.git "$cache/nanoda" 68d5ca9db226849b41a6fff59d796ff19d0a8840
# Palomar permits the patch-zero exporter source rebuilt with the submitted patch release.
cp "$root/lean-toolchain" "$cache/lean4export/lean-toolchain"
(cd "$cache/lean4export" && lake build lean4export)
(cd "$cache/comparator" && lake +leanprover/lean4:v4.34.0 build comparator)
(cd "$cache/nanoda" && cargo build --release --locked)
GOBIN="$cache/bin" go install github.com/zouuup/landrun/cmd/landrun@811cfff51ceaf3d9843708aa6d22e9b84ccac8b4
cd "$root"
lake exe cache get
python3 - "$cache/comparator-full.json" <<'PY'
import json,sys
c=json.load(open('comparator.json'));c['enable_nanoda']=True
with open(sys.argv[1],'w') as f: json.dump(c,f,indent=2)
PY
export PALOMAR_LANDRUN_BIN="$cache/bin/landrun"
export COMPARATOR_LANDRUN="$root/scripts/landrun-wrapper.sh"
export COMPARATOR_LEAN4EXPORT="$cache/lean4export/.lake/build/bin/lean4export"
export COMPARATOR_NANODA="$cache/nanoda/target/release/nanoda_bin"
lake env "$cache/comparator/.lake/build/bin/comparator" "$cache/comparator-full.json"
