#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${NODE:=node}" "${LEAN:=lean}" "${CHECKER:=lrat-trim}"
case "${1:-quick}" in
quick|inputs|joins) mode=${1:-quick} ;;
*) echo 'usage: bash check.sh [quick|inputs|joins]' >&2; exit 2 ;;
esac
export LC_ALL=C
if [[ "$mode" == joins ]]; then
  : "${PROOFS:?Set PROOFS to a dedicated absolute directory on a large volume}"
  [[ "$PROOFS" = /* ]]
  mkdir -p "$PROOFS"
  export PROOFS CHECKER
fi
"$LEAN" --version | grep 'version 4.24.0'
for f in Boxes Forward WingGlue FinalBound; do
  echo "Checking $f.lean"
  "$LEAN" -j 3 -s 65536 "$f.lean"
done
python3 logical.py
"$NODE" logical-audit.cjs
python3 check-counts.py
(cd reproduction && sha256sum -c SHA256SUMS)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 - "$tmp/local.lrat" <<'PY'
import base64,gzip,hashlib,sys
from pathlib import Path
b=gzip.decompress(base64.b64decode(Path('proof.b64').read_bytes()))
if hashlib.sha256(b).hexdigest()!='29fee66af86151d10ba7322735d814d0d94e4bc401b7bdda04e2135a398620cf':
    raise SystemExit("cover proof digest mismatch")
Path(sys.argv[1]).write_bytes(b)
PY
rc=0
"$CHECKER" local.cnf "$tmp/local.lrat" > "$tmp/check" || rc=$?
[[ $rc == 20 ]]
grep '^s VERIFIED' "$tmp/check"
echo 'PASS quick checks. The large row proofs are separate.'
if [[ $mode == quick ]]; then exit 0; fi
mkdir "$tmp/inputs"
for archive in reproduction/*.zip; do
  python3 -m zipfile -e "$archive" "$tmp/inputs"
done
cp two-types-check.cjs FinalBound.lean two-types-inputs.txt "$tmp/inputs/"
(cd "$tmp/inputs/graham-2530/three"
 for f in build groups join; do "$NODE" "$f.cjs"; done)
(cd "$tmp/inputs"; "$NODE" two-types-check.cjs graham-2530)
if [[ $mode == inputs ]]; then exit 0; fi
while read -r hash group; do
  dir="$tmp/inputs/graham-2530/three"
  echo "Replaying $group"
  if [[ -f "$PROOFS/$group.ok" ]]; then
    (cd "$dir"; sha256sum -c "$PROOFS/$group.ok")
    [[ -s "$PROOFS/$group.lrat.gz" ]]
    set +e
    gzip -dc "$PROOFS/$group.lrat.gz" | "$CHECKER" --forward --no-trim "$dir/$group.cnf" - > "$dir/$group.check"
    codes=("${PIPESTATUS[@]}")
    set -e
    [[ "${codes[*]}" == '0 20' ]]
  else
    bash "$dir/run_join.sh" "$group"
    test -s "$PROOFS/$group.ok"
  fi
  grep -q '^s VERIFIED' "$dir/$group.check"
  cp "$dir/$group.check" "$PROOFS/$group.check"
done < two-types-inputs.txt
echo 'PASS 27 join and preprocessing proofs. See REPLAY.md for the remaining finite inputs.'
