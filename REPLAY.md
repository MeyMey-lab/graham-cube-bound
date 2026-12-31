# Independent verification

Start with the [README](README.md) prerequisites. Use a clean Linux checkout and run `bash check.sh inputs` from its root. Keep assertions enabled and check the exit status. This includes decoding [the small certificate](proof.b64) for [local.cnf](local.cnf). The expected lrat-trim result is status 20 and a line beginning with `s VERIFIED`. Each Lean file is run directly with the version in [lean-toolchain](lean-toolchain). Inspect the printed axiom lists and reject any use of sorryAx.

## The 27 inputs in Section 6

For this stage also install the solver specified below, gzip, util-linux flock and a writable /dev/shm. From the repository root run the following with a dedicated absolute path on a large volume.

```bash
export PROOFS=/absolute/path/to/graham-joins
bash check.sh joins
```

This includes the input checks. Compare [the CNF digests](two-types-inputs.txt) and [the recorded proof inventory](two-types-proof-log.txt). The archived generator checks for more than 30,000,000 KiB free before each new job. This is a minimum guard only. One compressed proof alone occupied 23,854,792,549 bytes. The jobs run sequentially and retain the compressed files. To resume, rerun with the same path. Completed jobs are checked again. Inspect any .partial or .sat file before restarting and never count it as success. Require `PASS 27 join and preprocessing proofs` and exit zero. Then follow all stages below for the other dependencies.

## Counting convention

The two factors scaled by 64 require division by 4096 once per wing. Check the rounded inequalities in both implementations. See the [archived correction notice](https://github.com/MeyMey-lab/graham-cube-bound/blob/f9c65b40237960c6aee2e8d3225917b5f26ca59b/ERRATA.md) for the withdrawn calculations. Only the corrected counts enter the paper.

## Other finite dependencies

Run the blocks in order in one Bash session. The commands below generate large LRAT certificates. Allow substantial time and disk space for both proofs and temporary files. A successful input audit alone leaves the external UNSAT checks outstanding. 

## Prepare a fresh working tree

Use a writable Linux x86-64 checkout with LF line endings, AVX2 and POPCNT, GNU coreutils, findutils, grep, awk, tar, gzip, unzip, g++ with C++17 and Boost.Multiprecision headers, Node.js 24, Lean 4.24.0, CaDiCaL 3.1.0 (revision `e4d9bd93af444c6575a908a24da2c4130cb2a1c7`) and lrat-trim 0.2.1-rc3. Keep C++ assertions enabled. Put all tools on PATH. Use a large executable filesystem supporting FIFOs and set TMPDIR to an absolute directory there before starting. If using elan, ensure the same Lean version is selected outside the checkout.

Start at the repository root. Set ARCHIVES to a directory containing the three named ZIPs if they were downloaded separately.

```bash
set -euo pipefail
repo=$(pwd -P)
archives=${ARCHIVES:-"$repo/reproduction"}
work=$(mktemp -d "${TMPDIR:-/tmp}/graham.XXXXXXXX")
printf 'Keep this work directory for resumption: %s\n' "$work"
export TMPDIR="$work/tmp" BASE="$work/graham-6548"
export PROOF_ROOT="$work/proofs/rows" JOBS=1
mkdir -p "$TMPDIR" "$PROOF_ROOT" "$work/proofs/sector" "$work/proofs/base"
for f in graham-2530 graham-public-base6548 sector-inputs; do
  unzip -q "$archives/$f.zip" -d "$work"
done
rows="$work/graham-2530"
sector="$work/graham-public-sector"
SOLVER=$(command -v cadical)
CHECKER=$(command -v lrat-trim)
NODE=$(command -v node)
CXX=$(command -v g++)
LEAN=$(command -v lean)
export SOLVER CHECKER NODE CXX LEAN
unset CNF_ONLY PROOFS
"$LEAN" --version
```

Use absolute executable paths because the scripts change directories. The ZIP names and extracted directory names differ. The root-level equal-`b` exclusions for `00111` require the root checkout as well as the three ZIPs. In the following command `verify.sh` is the repository script.

```bash
(cd "$repo" && bash verify.sh)
```

## Check the geometry and the tables

```bash
cd "$BASE"
"$NODE" abde.cjs
CNF_ONLY=1 "$NODE" mono_verify.cjs mono00011e2p0r0 mono00011e2p0r1
CNF_ONLY=1 "$NODE" unequal_verify.cjs unequal00111e0p1r0 unequal00111e0p1r1
cd "$sector"
cmp mono00011e2p0r0.cnf "$BASE/mono00011e2p0r0.cnf"
bash check_six.sh
for d in four three moment; do
  cmp "$BASE/otherterms.txt" "$rows/$d/otherterms.txt"
done
cd "$rows"
bash preflight.sh
bash moment/replay.sh
```

The first count is 161 times 72, or 11,592. The two Node auditors reconstruct the rectangle formulas. The six-row script compiles five programs using `g++` directly, compares the independent tables and rebuilds `otherterms.txt`. The preflight regenerates group inputs and checks the bundled `extend` and `core33` proofs. Keep the two extracted directories `five` and `tri` together. The latter reads the former's `case_1076.cnf`, `case_1078.cnf`, `case_1078.runlog` and `coupled70.cnf`. The moment replay compares the two factor tables and two mass computations against one another, checks the stored mass values and runs Lean.

## Generate and validate the missing certificates

The helper reads a CNF in the current directory and stores the compressed proof in its second argument. For a restart, reuse the same extracted tree and paths. Existing certificates are checked again. A failed check requires inspection and replacement of the affected certificate before continuing.

```bash
solve_checked() {
  local tag=$1 dest=$2 stage worker rc=0 statuses
  local proof="$dest/$tag.lrat.gz"
  test -s "$tag.cnf"
  if [[ ! -f "$proof" ]]; then
    stage=$(mktemp -d "$dest/job.XXXXXXXX")
    mkfifo "$stage/channel"
    gzip -1 < "$stage/channel" > "$stage/proof.gz" & worker=$!
    "$SOLVER" --lrat "$tag.cnf" "$stage/channel" > "$stage/solver.log" || rc=$?
    wait "$worker"
    unlink "$stage/channel"
    test "$rc" = 20
    mv -n "$stage/proof.gz" "$proof"
  fi
  set +e
  gzip -dc "$proof" | "$CHECKER" --forward --no-trim "$tag.cnf" - > "$tag.check"
  statuses="${PIPESTATUS[*]}"
  set -e
  test "$statuses" = '0 20'
  grep '^s VERIFIED' "$tag.check"
}
cd "$BASE"
solve_checked mono00011e2p0r1 "$work/proofs/base"
"$NODE" mono_verify.cjs mono00011e2p0r1
for tag in unequal00111e0p1r0 unequal00111e0p1r1; do
  solve_checked "$tag" "$work/proofs/base"
  "$NODE" unequal_verify.cjs "$tag"
done
```

These direct calls bypass the unconditional copy of a missing `terms.txt` in `verify_window.sh`. The two unequal-pair checks use only their CNFs and fresh checker outputs. The other `00011` row root uses the following sector partition.

```bash
cd "$sector"
for tag in center5_excluded left6_excluded right6_excluded; do
  solve_checked "$tag" .
done
mapfile -t reduced < reduced_jobs.txt
test "${#reduced[@]}" = 11
for tag in "${reduced[@]}"; do
  solve_checked "$tag" "$work/proofs/sector"
done
PROOFS="$work/proofs/sector" bash verify_sector.sh --all
```

The sector ZIP omits even the three local certificates. The verifier reads those three from its own directory and the eleven reduced proofs from PROOFS. It reconstructs the sector data, compares the generated inputs and checks every proof again. Keep `--all` to make missing proofs fatal. This route avoids the machine-specific `/mnt/e/GrahamResearch/proofs/sector11`, `../../../work/sat-tools` and `/dev/shm` paths in auxiliary launchers. The joint partition and its `shared_excluded` certificate are unnecessary here.

## Row exclusions

```bash
cd "$rows"
bash regenerate.sh
```

This script generates 21 proofs from `five/resolved.txt`, 28 from `four/case_jobs.txt` and 4 from `tri/tri_jobs.txt`. It then calls the **row archive's** `verify.sh`, including the row Lean checks. To replay existing certificates only, place the three directories `five_row`, `four_row`, `tri_row` under PROOF_ROOT and run `(cd "$rows" && bash verify.sh)`. Each job needs a file named `<tag>.lrat.gz`. The certificates may differ bytewise between solver builds. Require the checker to accept each proof against its own input. Stored solver logs cannot replace this step.

These commands describe a regeneration procedure. They do not certify that a particular run succeeded or that the mathematical reductions to the finite instances have been formalized in Lean.
