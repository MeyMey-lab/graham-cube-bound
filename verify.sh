#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${CHECKER:=lrat-trim}"
: "${LEAN:=lean}"
: "${CXX:=g++}"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp *.cnf *.cjs *.cpp certificates.txt SHA256SUMS "$tmp/"
archive=no
if [[ $# -gt 0 ]]; then
  tar -xf "$1" -C "$tmp" --files-from <(sed 's/$/.lrat.gz/' certificates.txt)
  archive=yes
fi
"$LEAN" -j 4 -s 65536 CrossClasses.lean
cd "$tmp"
if [[ $archive == yes ]]; then sha256sum -c SHA256SUMS
else grep -F '.cnf' SHA256SUMS | sha256sum -c -
fi
while read -r f; do
  if [[ $archive == no ]]; then
    "${SOLVER:-cadical}" --version | grep -q "^3\.1\.0" || { echo "Expected CaDiCaL 3.1.0"; exit 1; }
    rc=0
    "${SOLVER:-cadical}" --lrat "$f.cnf" "$f.lrat" > "$f.solver" || rc=$?
    [[ $rc == 20 ]] || { echo "Solver did not return UNSAT for $f"; exit 1; }
    gzip -1 "$f.lrat"
  fi
  log="$f.check"
  if [[ "$f" = bd* ]]; then log="$f.replay"; fi
  set +e
  gzip -dc "$f.lrat.gz" | "$CHECKER" "$f.cnf" - > "$log"
  rc=("${PIPESTATUS[@]}")
  set -e
  [[ ${rc[0]} == 0 && ${rc[1]} == 20 ]]
  grep -q '^s VERIFIED' "$log"
  echo "Verified $f"
  rm -f -- "$f.lrat.gz"
done < certificates.txt
"${NODE:-node}" gap.cjs
"${NODE:-node}" center_count.cjs
"${NODE:-node}" join_geometry.cjs
for f in full_boxsum full_midpoint_sum; do
  "$CXX" -std=c++17 -O3 "$f.cpp" -o "$f"
  "./$f"
done
cmp boxsum.bin midpoint_sum.bin
"${NODE:-node}" joint.cjs
"${NODE:-node}" joint_check.cjs
"${NODE:-node}" bd_verify.cjs
"${NODE:-node}" single_verify.cjs $(tail -n +6 certificates.txt)
echo 'Verification completed'
