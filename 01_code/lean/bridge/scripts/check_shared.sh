#!/bin/bash
# Fail unless every shared DT file in the bridge is byte-identical to DT's own copy.
# Run from anywhere inside the DT repo checkout: YangMillsBridge/scripts/check_shared.sh
set -u
B="$(cd "$(dirname "$0")/.." && pwd)"     # bridge root (YangMillsBridge/)
D="$(cd "$B/.." && pwd)"                  # DT repo root
status=0; n=0
while IFS= read -r f; do
  n=$((n+1))
  if cmp -s "$B/$f" "$D/$f"; then echo "SAME  $f"; else echo "DIFF  $f"; status=1; fi
done < <(cd "$B" && find Layer2 Layer3 -name '*.lean' | sort)
[ "$n" -gt 0 ] || { echo "no shared files found"; exit 1; }
[ $status -eq 0 ] && echo "PASS: $n shared files identical" || echo "FAIL"
exit $status
