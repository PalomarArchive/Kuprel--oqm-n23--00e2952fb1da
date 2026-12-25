#!/bin/bash
# Build this package with plain lean against a prebuilt Mathlib v4.37.1, without lake.
#   1. Compile every module with warnings as errors. Challenge is compiled without that option,
#      and the script fails if it prints anything other than the warning for its two `sorry`s.
#   2. Print the axioms of the two compared theorems and of `N23.no_state_realizes_box` and
#      `N23.paper_threshold`, and fail unless they are among propext, Classical.choice, Quot.sound.
#   3. Replay every module in the kernel with leanchecker.
# The defaults are paths on the machine where the proof was checked; override LEAN, PKG or EXTRA.
#   LEAN   the lean 4.37.1 binary (leanchecker is taken from the same directory)
#   PKG    a directory whose subdirectories are built lake packages (mathlib, batteries, ...)
#   EXTRA  extra LEAN_PATH entries, each ending in ':'
set -euo pipefail
cd "$(dirname "$0")"
LEAN=${LEAN:-$HOME/.cache/oqm-lean/toolchains/lean-4.37.1-linux/bin/lean}
PKG=${PKG:-$HOME/.cache/oqm-lean/v4.37.1/.lake/packages}
EXTRA=${EXTRA:-}
BIN=$(dirname "$LEAN")
[ -x "$LEAN" ] || { echo "lean not found: $LEAN" >&2; exit 1; }
[ -d "$PKG/mathlib/.lake/build/lib/lean" ] || { echo "no built Mathlib in $PKG" >&2; exit 1; }
if [ "$(tr -d '[:space:]' < "$PKG/mathlib/lean-toolchain")" != "$(tr -d '[:space:]' < lean-toolchain)" ]
then echo "the Mathlib in $PKG was not built for $(cat lean-toolchain)" >&2; exit 1; fi
LEAN_PATH=$PWD/build:${EXTRA}$(ls -d "$PKG"/*/.lake/build/lib/lean | tr '\n' ':')
export LEAN_PATH
MODS="N23.Defs N23.Exclusion N23.Models N23.Main N23.PaperSets Challenge Solution"

for M in $MODS; do
  F=${M//.//}
  mkdir -p "build/$(dirname "$F")"
  if [ "$M" = Challenge ]; then
    if ! OUT=$(nice -n 19 "$LEAN" -j1 -DautoImplicit=false \
        -o "build/$F.olean" -i "build/$F.ilean" "$F.lean" 2>&1); then
      printf '%s\n' "$OUT" >&2; exit 1
    fi
    printf '%s\n' "$OUT"
    OTHER=$(printf '%s\n' "$OUT" | grep -vE "^$|warning: declaration uses ('sorry'|\`sorry\`)\$" || true)
    if [ -n "$OTHER" ]; then echo "Challenge: messages other than the sorry warning" >&2; exit 1; fi
  else
    nice -n 19 "$LEAN" -j1 -DautoImplicit=false -DwarningAsError=true \
      -o "build/$F.olean" -i "build/$F.ilean" "$F.lean"
  fi
  echo "$M: ok"
done

# The axiom check is a temporary file outside the repository: every .lean file of the repository
# must be a module, and this one imports the modules without being one.
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
cat > "$TMP/Axioms.lean" <<'EOF'
import Solution
import N23.PaperSets
#print axioms N23.threshold
#print axioms N23.outsideQuantum
#print axioms N23.no_state_realizes_box
#print axioms N23.paper_threshold
EOF
AX=$(nice -n 19 "$LEAN" -j1 -DautoImplicit=false "$TMP/Axioms.lean")
printf '%s\n' "$AX"
COUNT=$(printf '%s\n' "$AX" | grep -cE 'depends on axioms|does not depend on any axioms' || true)
BAD=$(printf '%s\n' "$AX" | tr '\n' ' ' | grep -o '\[[^]]*\]' | tr -d '[]' | tr -d ' ' \
  | tr ',' '\n' | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
if [ "$COUNT" != 4 ] || [ -n "$BAD" ]; then echo "axioms: unexpected output" >&2; exit 1; fi
echo "axioms: ok"

for M in $MODS; do
  PATH=$BIN:$PATH nice -n 19 "$BIN/leanchecker" "$M"
done
echo "leanchecker: ok"
