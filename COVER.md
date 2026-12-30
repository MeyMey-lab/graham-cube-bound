# A smaller cover for the central edge

**Eiki Suzuki** · Computer-assisted research preprint · Partial Lean formalization

**Theorem.** The least dimension forcing a monochromatic coplanar four-clique in every two-colouring of the pairs of distinct binary cube vertices satisfies $N^*<2^{2^{2203}}$.

We replace the 88-candidate input of [the parallel-edge proof](PARALLEL.md) by a cover of size 83. We keep its two-point lemma, both gaps of length 52, and all the row obstructions and counting inputs of [the layer proof](LAYER.md). No unresolved three-row case is assumed.

## 1. Finite covering argument

Number the inner directions by bit masks $1,2,4,8,16$ in that order. Fix the singleton colours at $1,2,16$ to $0,1,1$ respectively. Represent an edge by its unordered endpoints after zeroing all bits strictly outside the interval of differences. The interval rule justifies one Boolean variable per representative, with true meaning 1.

For three words $a,b,c$ write $u=a\oplus b$, $v=a\oplus c$, $d=a\oplus b\oplus c$. Require $0<u<\operatorname{lowbit}(v)$ with $v>0$, and require $u=1$ or $v=16$. Thus the two directions are separated and there is a designated gap between them, after the first axis if $u=1$, otherwise before the last. The edges $ab,cd$ have equal colour because their backgrounds differ only to their right. Likewise $ac,bd$ have equal colour. For each sign $\sigma=\pm1$ a candidate exclusion is
$$ e_{ab}\lor\neg e_{ac}\lor(\sigma e_{ad})\lor(\sigma e_{bc}), $$
where minus negates a literal. A false clause gives exactly the two side colours 0 and 1 and two diagonals of the same specified colour. These are the signed candidates needed in [Section 2](PARALLEL.md#2-application-to-the-two-gaps).

The [formula](local.cnf) contains singleton prescriptions, avoidance constraints and 83 distinct candidate exclusions. The [geometry checker](geometry.cjs) reconstructs the numbering and tests every clause. It enumerates rectangle diagonals independently by grouping unordered pairs with identical coordinatewise integer sum. For each rectangle it allows the two clauses forbidding all six edges to have one colour. It separately generates the allowed exclusions by the three-word test above. Only inclusion in the allowed clauses is necessary. If an avoiding colouring missed the selected candidates it would satisfy the whole formula. The checked LRAT contradiction therefore proves coverage. The list was obtained by varying the order of deletion tests on the restricted candidates. Minimality is not needed or claimed.

## 2. Quantitative substitution

For every retained point and joint setting of the gaps assign the first successful candidate in clause order. A trial chooses a uniform retained point, candidate and unused gap setting. Exactly one assignment per joint setting gives mean marked fraction $s=1/83$. Candidate signs determine the normalization as before. Use $m=11592$, $N=2^{52}$ and the masks of weight at most five, so $X=2893164$ and $F=5273810097681516$. Put $z=439100593590$, $D=2^{96}$. Then $224X>248\cdot83m$ and
$$830000X(D+166Nz)(mFD+NX^2z)<(224X-248\cdot83m)^2ND^2.$$
By the parallel-edge lemma the two aggregate success probabilities cannot both be at most $z/D$. Averaging the better sampling rule fixes common data as before. Including the five outer prescriptions and both colour namings gives eligible fraction at least
$$\rho=\frac{36z}{2\cdot4^5D}.$$

Use $n=1501,q=269,b=15,c=21$ in the [two-layer calculation](LAYER.md#3-two-different-centre-layers-for-one-set-of-points). With the notation and constants of [the previous certificate](PARALLEL.md#3-incidence-contradiction-and-conversion), including $K=\lfloor J^{1/4}\rfloor$, the integer checks give
$$\frac{3KH+AM}{KR}+\frac{C(2U+(BP)^3)}{UT}<\rho,\qquad (2W+1000)V^2<2^{2203}.$$
The first contradicts the incidence bounds under avoidance. The external restrictions still hold because each candidate changes at most one gap in the final embedding. Thus $W$ is unchanged and the second inequality gives $N^*\le1501+2^{(2W+999)V^2}<2^{2^{2203}}$.

## 3. Verification

Run the following from the repository root with Node.js 24, Lean 4.24.0 and lrat-trim on the path.

```sh
node geometry.cjs
node -e "const fs=require('node:fs');fs.writeFileSync('local.lrat',require('node:zlib').gunzipSync(Buffer.from(fs.readFileSync('proof.b64','utf8'),'base64')))"
lrat-trim local.cnf local.lrat
node cover.cjs
lean -j 3 -s 65536 Cover.lean
```

The decompressed [proof](proof.b64) has SHA-256 `29fee66af86151d10ba7322735d814d0d94e4bc401b7bdda04e2135a398620cf`. Expect `s VERIFIED`. The [integer checks](cover.cjs) and [Lean checks](Cover.lean) use different counts for the mask sum. See [Lean log](cover-lean.log). The norm table comparison was repeated with Cover.lean substituted for Moment.lean in graham-2530/moment. For unchanged dependencies follow the [previous verification instructions](PARALLEL.md#4-verification-and-limitations).

The geometry-to-clause check and LRAT replay are external. As before, the averaging, the passage from general colourings to the packing hypotheses and parts of the extraction use hand arguments. The Lean result is conditional on its stated inputs. The complete computer-assisted argument does not require a conjecture about a pending search.
