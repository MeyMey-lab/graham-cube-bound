# Reusing coordinates in the binary cube via constant-weight layers

**Eiki Suzuki** · Computer-assisted research preprint · Partial Lean formalization

Write $E(t)=2^t$. Let $N^*$ be the least dimension in which every two-colouring of all unordered pairs of distinct cube vertices has a monochromatic coplanar four-clique.

**Theorem.** $N^* < E(E(2318))$.

This updates the [2497 supplement](BALANCED.md). The change is geometric. Rows are subsets added to a centre, and any two centres admitting the same rows automatically give disjoint directions. Only the vertices in one weight layer need labels. We also use a translated ball inside each gap and restrict the external pairs counted in the extraction. Section 5 proves an optimum for a specified family of numerical certificates.

## 1. Inputs to the argument

We assume an avoiding colouring. A rectangle has two nonempty disjoint sets of bit changes. Its diagonals have the same coordinatewise integer sum. Each binary axis may be embedded using two distinct words in its own coordinate block, since each physical coordinate then copies the bit, complements it or is constant.

We use the interval rule of [the original paper](PAPER.md#2-ordered-extraction). A horizontal edge has fixed reserve word. For arbitrary fixed reserve endpoints an external pair ignores common bits before its first or after its last difference. An equal external pair ignores its common value. Section 4 specifies which pairs need this rule.

The finite inputs are unchanged from [the mixed moment supplement](UPDATE.md) and its [reproduction archives](reproduction/).

* For inner singleton colours $01{*}{*}1$, the 88 signed candidates in graham-6548/README.md cover every avoiding five-axis colouring with the interval rule. Each successful candidate has two separated directions $B,D$ of colours $0,1$, with equal BD diagonal colours. It spans the gap after the first or before the last inner axis. Assign a candidate spanning both to the first gap. With outer colours $0,1$, reverse the order and complement colours if required so BD has colour 1. The normalization is fixed by the signed candidate.
* At a fixed reserve word, candidate and background of the unused gap, successful gap settings have at most $m=11592$ horizontal records on ABD and BDE by graham-6548/Outer.md. The AB and DE diagonal colours are constant there. Equal records at the two ends of a central edge of colour 1 give the required five axes with singleton colours 00111. The extra deletion of a common central bit applies only to horizontal pairs.
* Each eligible point gets one horizontal frame $h$. There are two families of frames. In the first, four distinct rows in the same frame in two columns cannot agree across columns on all six row-pair records. In the second, the corresponding statement holds for three rows and three records. A record contains the row root and the two cross colours per external representative as in [Section 4 of the paper](PAPER.md#4-a-two-row-obstruction). The obstructions use only one pair of rows at a time with the same row data shared across the pairs. No simultaneous change of A and E is required. See graham-2530/Base.md and three/Result.md.
* The first family uses the six types $45,57,61,75,139,203$. Its size is at most $H$. If $a_h$ bounds the alphabet for a row pair at frame $h$, use positive integers $B_h$ with $a_h^6\le B_h^4$ and $\sum_h B_h\le M$. These may be obtained by rounding $a_h^{3/2}$ up, with unit padding for unused frames. The second family has at most $C$ frames with alphabet bound $P$. From [the norm calculation](UPDATE.md#3-incidence-contradiction) we use

```text
H = 52646479370912
M = 273275466044589249334650706794690651498218327278311206 + H
C = 220584384300616
P = 5253118318314906563827813575338
```

Only the thirty previously certified types are assigned to the second family. No pending solver run is used.

## 2. Choosing a central edge

Use consecutive blocks of sizes $2,2,g,2,1,1,g,2,2$, with $g=54$. Each two-bit block offers four choices, the two sides incident with 00 and the two diagonals. Opposite sides have equal horizontal colours. The five prescriptions in order are $0,0,1,1,1$. As in [the balanced choice](BALANCED.md), averaging both global colour namings and all tuples leaves at least $36/(2\cdot4^5)$ of the reserve points. The choices are common to all retained points.

Fix a retained point. Draw a uniform signed candidate and a uniform background for its unused gap. Uniform settings of the two gaps give at least one success among the 88 candidates, so the mean success fraction on the selected gap is at least $1/88$. The location of the gap may depend on the candidate.

Take $X=\sum_{i=0}^{6}\binom{54}{i}=29332216$ masks of weight at most six. At a uniform centre $z$ in the gap use the words $z\oplus a$ indexed by the masks $a$. Each is uniform. For $n$ positions with marked fraction $s$ and at most $m$ labels the fraction of ordered distinct pairs marked with a common label is at least
$$G_n(s)=\frac{ns^2/m-s}{n-1}.$$
This follows by subtracting the diagonal from the sum of squared class sizes. Convexity and monotonicity above the substitution point give mean pair success at least $G_X(1/88)$.

For fixed distinct masks $a,b$ pad the support of $a\oplus b$ deterministically to twelve coordinates. Draw the centre bits there uniformly. The remaining $Y=2^{42}$ possible centres are the second list. Mark a centre if the two translated words succeed with equal record and label it with that record. The average marked fraction is exactly the preceding pair success probability, by the uniform distribution of the first centre. The common label still ranges over at most $m$ values within each list. Apply the same inequality again. Two distinct marked centres $z,z'$ with equal label give the rectangle
$$z\oplus a,\quad z\oplus b,\quad z'\oplus a,\quad z'\oplus b.$$
Its two difference sets are disjoint by padding. All four words succeed with identical record. The two directions can interlace, so we sample **all six edges** to find colour 1 in the normalized naming. At least one works by avoidance.

Set $u=X-88m,\ v=m88^2(X-1)$. The checks $u>0$ and $Yu>mv$ justify the two substitutions. The same random experiment works at each retained point. Averaging over its choices gives one common selection with eligible fraction at least
$$\rho=\frac ad=\frac{36}{2\cdot4^5\cdot6}G_Y(G_X(1/88))
=\frac{36u(Yu-mv)}{2\cdot4^5\cdot6m v^2(Y-1)}.$$
The new central axis lies entirely in the chosen gap. Its endpoints use two words of that block, so all the required external intervals are preserved.

## 3. Two different centre layers for one set of points

Use $n=1519$ physical reserve coordinates. Label only the $V=\binom nq$ words of weight $q=292$, identified with subsets of $[n]$. For the four-row frames put $b=17$ and define
$$J=\binom n{q-b},\qquad R=\binom{n-q+b}b,\qquad A=\binom nb.$$
Each centre $z$ of size $q-b$ has $R$ rows, indexed by $b$-subsets $a$ of its complement. The point is $z\cup a$. The global number of possible row names is $A$, which is larger than $R$. Each point belongs to exactly $\binom qb$ centres, and $JR=V\binom qb$.

**Collision lemma.** For any list of distinct row names present at both $z$ and $z'$, the column change $z\triangle z'$ is disjoint from every row difference. Indeed all the row names avoid $z\cup z'$. For any two rows their symmetric difference is nonempty. For distinct centres the column difference is nonempty as well. Thus every pair of rows has exactly the two-direction embedding required in Section 1. The same row at the two columns is identified consistently in all pair embeddings. In particular, none of the other corners of a larger cube in the reserve are needed.

Write $s_h(z)$ for the number of rows at centre $z$ having frame $h$. Fix an ordered tuple of four distinct row names and the six records in tuple order. At most one centre realizes this data in frame $h$ by the collision lemma and the four-row prohibition. With $(s)_i$ denoting the falling factorial, this gives
$$\sum_z(s_h(z))_4\le A^4 a_h^6\le (A B_h)^4.$$
Put $K=\lfloor J^{1/4}\rfloor$. From $(s-3)_+^4\le(s)_4$ and the fourth-power mean,
$$K\sum_{h,z}s_h(z)\le J(3KH+AM).$$

For the three-row frames choose $c=21$ instead, with centres of size $q-c$. Write
$$U=\binom n{q-c},\qquad T=\binom{n-q+c}c,\qquad B=\binom nc,\qquad F=(BP)^3.$$
The same argument gives $\sum_z(t_h(z))_3\le F$. Thus $\sum_{h,z}t_h(z)\le C(2U+F)$ using $t\le2+(t)_3$.

The proportions of points in the two families are precisely their incidence sums divided by $JR$ and $UT$ respectively. This follows from the constant multiplicities in each construction. These proportions sum to at least $\rho$, hence
$$\frac ad\le\frac{3KH+AM}{KR}+\frac{C(2U+F)}{UT}.$$
The strict reverse inequality is checked in [Layer.lean](Layer.lean) and [limit.cjs](limit.cjs). This is the contradiction.

## 4. External extraction and cost

The reserve labels use $D=V^2$ bits, including both orders as needed. No label at any other reserve word is used. Put $Q=2^D$ and $k=12+2g$. We detail the change to [ordered extraction](PAPER.md#2-ordered-extraction).

For each prefix retain pairs satisfying the following restrictions.

1. At most one gap changes. The first and last two-bit blocks do not both change.
2. On each complete two-bit block the endpoints agree or are one of the four choices in Section 2, in either order. A partial block has both bit values available.
3. Additionally keep all single-bit differences with arbitrary common background, to certify opposite sides of the selection squares.

They suffice for the inner five-axis tests, the gap construction and the final two-wing obstruction. Restrictions persist on truncating a suffix. They also persist on setting all common bits outside the interval of differences to zero. On a changing two-bit block any common bit was already zero, except for the extra singletons in item 3. Those singletons have representatives already counted under items 1 and 2.

Let $h_j$ count distinct unordered nonconstant pairs normalized at both ends in the first $j$ axes. Here is an exact recurrence. Count in two covers allowing only the first or only the second gap to change, and subtract the intersection. At the end divide by two. Inside each cover let $s$ count ordered nonconstant pairs normalized at both ends, $w$ count ordered pairs normalized only at the left including the zero pair, and $w_0$ do the latter with first block fixed to common zero. After one bit these numbers are $(2,3,1)$ and after two they are $(8,9,1)$.

A block has $t$ common choices and $u$ ordered unequal choices. Use $(4,8)$ for a complete two-bit block, $(2,2)$ for a bit, and $(2,0)$ for a fixed gap bit. When a block completes, compute from the state before its first bit. Appending common values to a nonconstant prefix allows all $t$ values in $w$ and just the zero value in $s$. With an unequal block the old suffix becomes internal. Thus
$$s'=s+u w,\quad w'=(t+u)w+1-t,\quad w_0'=(t+u)w_0+1-t.$$
On entering the last block, partial or complete, use $s'=s+u w_0$ to enforce item 1. The $w$ values computed after that partial block are never used.

Use lists of lengths $p_1=2$, $p_{j+1}=Q^{1+h_j+e_j}$ with $e_1=3$ and $e_{j+1}=2+h_j+2e_j$. Write
$$W=10+\sum_{j=1}^{k-1}(1+h_j+e_j)
=5845881834517225944754085139222541593827264536501609245.$$

Construct lists backwards. With later list cost $C'$ and product of later lengths $P'$ initially zero and one respectively, record the later lists, common vertex label and all unordered later pair labels, at cost $B'=C'+D(1+\binom{P'}2)$. In a block of $l=B'+\lceil\log_2 p_i\rceil$ bits, pigeonholing supplies $p_i$ distinct words with identical records. Update $C'$ by adding $p_i l$ and multiply $P'$ by $p_i$. This gives common-prefix independence and the common vertex label by induction. The quantity $C'+D(1+(P')^2)+DW$ bounds $l$ and grows by a factor at most $2p_i^2$. The external dimension $S$ is bounded by the final list cost. Thus
$$S\le D(W+2)2^k\,2^{2WD}\le 2^{(2W+999)D}.$$
Here $k=120$, $W+2<2^{183}$ and $\log_2 D\le D$.

Select uniform ordered distinct pairs in forward order. For each later context the first pair works with probability at least $Q^{-3}$. Given the first $j$ choices, mark the positions in list $j+1$ where these choices satisfy the interval rule, labelling successes by the $h_j$ earlier normalized pair tables. The mean marked fraction is at least $Q^{-e_j}$ by induction. Agreement suffices for all retained earlier pairs, since the earlier rule holds at each marked position, and the backward construction handles the common prefix of newly differing pairs. The pair inequality of Section 2 with alphabet $Q^{h_j}$ gives mean success at least $1/(2Q^{h_j+2e_j})\ge Q^{-e_{j+1}}$. Thus some selection works.

By Section 3 avoidance is impossible on these $n+S$ coordinates. The integer check $(2W+1000)V^2<2^{2318}$ absorbs the extra $1519$ coordinates, proving the theorem.

## 5. How far does this certificate go?

We fix the extraction cost test $(2W(g)+1000)V^2<2^p$ and the incidence inequality of Section 3, including $H,M$ and the subtraction of three in the fourth-power bound. Allow **all** integers $n\ge q\ge b\ge1$, either centre layer for the three-row term or even deletion of that entire nonnegative term, and any gap size $g\ge1$. The gap masks allowed here have $t=0$ or $1$ free bits and a ball of radius $r$ on the remaining bits, with $2r+t<g$. Use $X=2^t\sum_{i=0}^r\binom{g-t}i$, $Y=2^{g-2r-t}$ in Section 2, requiring both positive substitution tests. For fixed $g$, take the largest such $\rho$.

**Proposition.** The least integer $p$ obtainable in this family is 2318. This is specific to these estimates. In particular it gives no lower bound on the dimension in the original problem.

Here are details of the finite exclusion in [limit.cjs](limit.cjs). Suppose $p\le2317$. Dropping the three-row term and using $K\le J^{1/4}$ gives necessary conditions
$$\rho R>3H,\qquad J(\rho R-3H)^4>(AM)^4.$$
The universal estimate $\rho\le\rho_0=36/(2\cdot4^5\cdot6\cdot88^4 m^3)$ follows from $G_n(s)\le s^2/m$. Write $D_b=\binom qb$ and
$$Z=(A/R)^3(A/D_b).$$
Since $JR=VD_b$, the conditions imply
$$V>(M/\rho_0)^4 Z>2^{1009}Z,\qquad R>2^{121}.$$
Both ratios in $Z$ are at least one. Gap sizes through 50 fail the substitution tests. The cost coefficient at 51 exceeds $2^{173}$ and is nondecreasing, by inserting common zero bits in the gaps, which embeds the previous normalized pairs at corresponding prefixes. Thus $V<2^{1072}$ and $Z<2^{63}$. For $g>100$, in the penultimate prefix change the first block, allow arbitrary ordered pairs in the first gap, common bits in the second and change a block immediately after the second gap, ending with a common zero. This alone gives $h_{k-1}\ge2^{3g-1}$, already too costly.

The identity $A/D_b=V/\binom{n-b}{q-b}$ now gives $n-b\ge947$. If $b\ge21$, put $l=n-b$. Factor $Z$ into terms indexed by $1\le i\le b$,
$$\frac{(l+i)^4}{(n-q+i)^3(q-b+i)}.$$
Each is at least one. The two distinct denominator bases sum to $l+2i$, so their product with powers three and one is at most $27(l+2i)^4/256$ by AM–GM. For $i\le21$ the ratio $(l+i)/(l+2i)$ is at least $947/968$. Therefore the first 21 factors alone exceed $2^{63}$ in product. This proves $b\le20$.

If $n-q\le500$ then $R\le\binom{520}{20}<2^{121}$. Hence $n-q>500$, and $q\ge800$ would force $V\ge\binom{1300}{500}>2^{1072}$. We need only $1\le q<800$. For fixed $g,q,b$, test the **largest** $n$ passing the cost test. Indeed $J$, $R$ and $R/A$ are nondecreasing in $n$, the last by its product formula. Once $\rho R>3H$, the quantity $J[(R/A)(\rho-3H/R)]^4$ is nondecreasing. The search is bounded by $\binom nq\ge(n/q)^q$. The code checks the two consecutive integers straddling the cost threshold exactly, including when a floating-point estimate seeds the search. No necessary inequality survives. Together with the witness this proves the proposition.

## 6. Verification scope

Run `lean -j 3 -s 65536 Layer.lean` with Lean 4.24.0 and `node limit.cjs` with Node.js 24. See the [Lean log](layer.log) and [integer comparison log](limit.log). The comparison script checks the witness and excludes all smaller integer exponents in Section 5. There are 130,975 final comparisons after the preliminary bounds.

The Lean file checks the rectangle identity and distinctness for the two embeddings, degree identities, grid parameters, the budget recurrence value, the incidence contradiction given the packing and density bounds, and the final numerical conversion. The passage from an arbitrary colouring to those hypotheses, the analytic estimates, the optimality proof and earlier finite obstructions still involve hand proofs or external verification. The full theorem is not formalized end to end.

For the finite inputs follow [the earlier verification instructions](UPDATE.md#4-verification). To compare this version with the norm table, in a fresh copy of graham-2530/moment substitute Layer.lean for Moment.lean and run `node check.cjs` with mass.txt and otherterms.txt present. This comparison was rerun. The previously checked SAT certificates and counting tables are reused. No new SAT result is required.
