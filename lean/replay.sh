#!/bin/sh
# From lean/ after lake build. Replay the transitive closure in an empty kernel.
set -eu
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
tmp=$(mktemp)
trap 'unlink "$tmp"' EXIT
targets=$(awk '/^#print axioms Window\./ {print $3}' Audit.lean)
test -n "$targets"
lake env leanexport Regular -- $targets > "$tmp"
lake env leanchecker --from-export "$tmp"
