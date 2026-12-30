# Two remaining four-row types

**Eiki Suzuki** · Computer-assisted research preprint · Partial Lean formalization

**Theorem.** Write $N^*$ for the least dimension forcing a monochromatic coplanar four-clique for every two-colouring of the pairs of distinct binary cube vertices. Then $N^*<2^{2^{2193}}$.

We keep the [83-candidate cover](COVER.md), [parallel-edge estimate](PARALLEL.md) and [constant-weight construction](LAYER.md). The change is a three-row obstruction for a further orbit. All cases used below have LRAT verification records. In particular, no conclusion about join_case_1076 is required.

## 1. Moving four types to the three-row group

Use the finite inputs of [the previous moment argument](UPDATE.md) and graham-2530 in the [reproduction archives](reproduction/). In the five-axis window the middle three bits represent B,C,D in increasing significance. The type $v$ stores the colours of 03,06,07,12,16,24,25,34 from low to high bit. The other BD diagonals have prescribed colour 1. A three-row collision means a common horizontal frame at all six points with each row pair's record repeated across the two columns.

By the four-row reduction in Base.md the original column roots in such a collision are 1,1,0. Call these rows U,V,W, respectively. Reverse the axes and complement the colours. The horizontal orbit index $k$ is the fifth field computed by three/types.cjs, as explained in three/Result.md §1. In particular the coordinate flips act on the differing bits of a pair after common-bit deletion. The horizontal part of the representative is minimized before the other twelve bits. The orbit split among the six previous exceptions is

| $k$ | $v$ | rows now used |
|---|---|---|
| 78 | 45, 57, 75, 139 | 3 |
| 76 | 61, 203 | 4 |

For orbit 78 the two B cross pairs of U,V are distinct and neither is 00. If 11 appears we may normalize the pair to 11,01. The two-row exclusions in five/resolved.txt leave only row root 0 here. The shared W extension is excluded by join_five_1078. Otherwise normalize to 01,10. After the six local exclusions the two possible row roots are covered by join_case_1078 and join_case_2078. Both are refuted. In particular the new [verification log](join_case_1078.check) concerns the whole group with 31 representative selectors, including all three row pairs with common geometric edges identified. The single fixed witness from the earlier study would not suffice.

For the previous 30 types use the nine orbit indices and 18 join groups in the archived three/Result.md §1. Together the proof uses 6 preprocessing cases, 18 previous joins and 3 joins for orbit 78. The two remaining types still use the four-row prohibition.

## 2. Counting

With the notation in [the moment proof](UPDATE.md#3-incidence-contradiction), the two four-row types have table indices 3503 and 3679. Each has at most 9280735054944 frames and the same norm bound $t=154554225747658512544102747268448256$ from moment/mass.txt. Thus the new constants are
$$H=18561470109888,\qquad M=H+2\lceil\sqrt{t^3}\rceil.$$
The other 34 types have frame bound $C=254669393561640$ and maximum alphabet bound $P=5869938599463350479633165680760$ by three/otherterms.txt. The estimates are upper bounds, including unit padding for the first group.

Use the guaranteed proportion $a/d$ in [the cover proof](COVER.md#2-quantitative-substitution) with $g=52$ unchanged. In the [two centre layers](LAYER.md#3-two-different-centre-layers-for-one-set-of-points) put $n=1407,q=280,b=15,c=21$. Define
$$
V=\binom nq,\quad J=\binom n{q-b},\quad R=\binom{n-q+b}b,\quad A=\binom nb,\quad K=\lfloor J^{1/4}\rfloor,
$$
$$U=\binom n{q-c},\quad T=\binom{n-q+c}c,\quad B=\binom nc.$$
Two distinct centres admitting the same rows still give a disjoint direction for every pair of rows. The four-row moment calculation bounds the first group's proportion by $(3KH+AM)/(KR)$. For the other group the three-row collision prohibition bounds the sum of ordered triples per frame by $(BP)^3$. The inequality $s\le2+(s)_3$ bounds this group's proportion by $C(2U+(BP)^3)/(UT)$. The groups exhaust the eligible points. Direct integer comparisons give
$$
\frac{3KH+AM}{KR}+\frac{C(2U+(BP)^3)}{UT}<\frac{a}{d},\qquad
(2W+1000)V^2<2^{2193}.
$$
The first comparison contradicts avoidance. The external pair restrictions are unchanged so the same $W$ as in PARALLEL.md applies. The dimension is at most $1407+2^{(2W+999)V^2}<2^{2^{2193}}$.

## 3. Verification

Run the following from the repository root after extracting the archive containing graham-2530. Follow [the previous verification instructions](COVER.md#3-verification) for the candidate cover and [the finite dependencies](UPDATE.md#4-verification) for the earlier arguments.

```sh
lean -j 3 -s 65536 TwoTypes.lean
node two-types.cjs
(cd graham-2530/three && node build.cjs && node groups.cjs && node join.cjs)
node two-types-check.cjs graham-2530
```

[Lean source](TwoTypes.lean) and [log](two-types-lean.log) check the arithmetic, incidence implication and conversion with the same scope as the preceding version. The [integer verifier](two-types.cjs) uses difference supports for the mask sum. The [table and input checker](two-types-check.cjs) compares the orbit split, table constants and [27 input hashes](two-types-inputs.txt). These hashes were matched against regenerated inputs from the public archive. The geometric reduction, the finite tables and LRAT checks remain external to Lean.

The [proof inventory](two-types-proof-log.txt) lists each group, compressed LRAT SHA-256, checked clause count and status from the successful runs. Earlier certificates were checked against their input manifests and logs for this update, without a fresh full replay. The new join_case_1078 run used CaDiCaL 3.1.0 (e4d9bd93af444c6575a908a24da2c4130cb2a1c7) and lrat-trim 0.2.1-rc3. The compressed file for this case alone is 23,854,792,549 bytes. The large proofs are omitted from GitHub. For independent regeneration on Linux use a fresh proof directory with adequate free space, with cadical and lrat-trim on PATH. The following sequential run also checks the success markers, since the archived script can skip completed jobs. It can take substantial time. Proof bytes may vary across builds.

```sh
export PROOFS="$(mktemp -d)"
while read -r hash group; do
  bash graham-2530/three/run_join.sh "$group" || exit 1
  test -s "$PROOFS/$group.ok" || exit 1
  grep -q '^s VERIFIED' "graham-2530/three/$group.check" || exit 1
done < two-types-inputs.txt
```
