# A double-exponential bound for the planar clique problem in the binary cube

**Eiki Suzuki**  
Research preprint · Computer-assisted proof · Partial Lean formalization

## Abstract

Write $E(t)=2^t$. We give a computer-assisted argument that every two-colouring of the edges of the complete graph on the vertices of the $n$-cube contains a monochromatic coplanar $K_4$ for some $n<E(E(33678))$. The main step selects two five-axis subcubes with different middle directions and the same four outer directions. This permits a choice based on the colour of a column edge. A finite obstruction then requires just eleven rows. We distinguish the combinatorial argument, the finite computations, and the numerical implications checked in Lean.

## 1. Statement and geometry

Let $N^*$ be the least such dimension. The problem concerns **all** unordered pairs of distinct vertices. For background see [Lavrov, Lee and Mackey](https://arxiv.org/abs/1304.6910). We use no quantitative Ramsey bound from that paper.

**Theorem.** $N^*<2^{2^{33678}}$.

We argue by contradiction, assuming a colouring without such a clique. Two distinct unordered pairs having the same coordinatewise integer sum give four distinct coplanar points. Each nonconstant coordinate of the resulting parallelogram varies along exactly one of its two directions. Equivalently, starting at a word one flips two disjoint nonempty sets of coordinates, separately and together. We call these configurations rectangles. Selecting two distinct words in each of several disjoint coordinate blocks preserves both distinctness and the equality of diagonal sums, since every physical bit is constant, a selected bit or its complement.

## 2. Ordered extraction

Reserve $L$ coordinates and put $M=2^{2L}$ and $Q=2^M$. Label an external vertex by all colours within its reserve fibre, and an ordered external pair by all colours obtained by independently specifying its two reserve words. Both labels fit in $M$ bits. Reversing the external order transposes the table.

We extract $k=455$ ordered binary axes with the following interval rule. For different external endpoints the colour ignores all common bits outside the closed interval between the first and last differences. For equal external endpoints it ignores their common value entirely. This holds for arbitrary fixed reserve endpoints. At seven specified positions at least a $6^{-7}$ fraction of reserve words simultaneously have prescribed single-axis colours.

Here are details of the budget. Let $h_j$ count unordered external edge representatives after deleting the common prefix and suffix. Thus $h_j\le4^j$, with one representative per singleton and $2\cdot4^{t-2}$ per interval of length $t\ge2$. Use square grids of side $n_i$ with

$$e_1=3,\quad n_1=2,\quad e_{j+1}=6+3h_j+4e_j,\quad n_{j+1}=Q^{2+2h_j+2e_j}.$$

First work backwards. For each candidate vertex at the current position, the later grids have already been selected in its fibre. Record their coordinate lists (cost $C$), their common vertex label, and one label per unordered pair of their $P'$ points. Initially $C=0,P'=1$. Put

$$B=C+M(1+\tbinom{P'}2),\quad b_1=B+\lceil\log_2 n\rceil,\quad b_2=(n+1)b_1.$$

Use $b_1$ row bits and $b_2$ column bits. In each column take $n$ rows with equal record. There are at most $2^{nb_1+B}$ possibilities for the ordered row list and record, so $n$ columns can use the same choice. Update $C$ by adding $n(n+2)b_1$ and multiply $P'$ by $n^2$. The shared lists make the later coordinates independent of the earlier choices. Induction gives the common vertex label and independence of every common prefix.

Now choose an edge in each grid in forward order by drawing two distinct rows, two distinct columns and one of the six edges uniformly. With any fixed later context, the probability of satisfying the interval rule on the first $j$ axes and retaining the required fraction of reserve words is at least $Q^{-e_j}$. At the first step every rectangle has both colours, so some edge retains at least a sixth of the words for a prescribed colour. At an unspecified step no loss of words is needed.

For the induction put $m=Q^{h_j}$ and $D=Q^{e_j}$. For a proposed earlier selection mark the grid points where it succeeds, with at most $m$ records of earlier edge labels. The average marked fraction is at least $1/D$. In a column with marked fraction $s$, the probability that two distinct rows are marked with the same record is at least

$$g(s)=\frac{ns^2/m-s}{n-1}.$$

This follows by summing squared class sizes and removing identical pairs. Average by convexity, then mark columns for the chosen row pair with its common record and repeat. At each mean used here $ns\ge2m$ since $n\ge4m^2D^2$, so the two lower bounds are $1/(2mD^2)$ and $1/(8m^3D^4)$. Equal records at all four corners give the same eligible set. A random edge succeeds with probability at least $1/6$ by the first-step argument on this set. Prefix independence handles the new direction, while agreement at the endpoints removes the new common suffix for old edges. This proves the induction.

Let $H=4k4^k$. The recurrence gives $e_j\le2j4^j$ and $n_i\le Q^H$. In the backwards construction $R=C+M(P')^2+MH$ bounds $b_1$ and grows by a factor at most $1+n(n+2)+n^4\le2n^4$. The total external dimension $S$ is bounded by the final list cost. Hence

$$S\le2MH\,2^k\,2^{4kHM}\le E(32k^2 4^k M).$$

## 3. Two middle directions

Prescribe the first axis A to have colour 0, the last E to have colour 1 and the five intervening distinguished axes to have colours 01111. Insert 112 axes into each of the four gaps between these five axes.

**Finite lemma A.** On the five distinguished axes with the interval rule, one of 99 signed candidates gives two directions B,D of colours 0,1 respectively, with all changes of B preceding those of D and both diagonals of the same specified colour.

Indeed the mixed-sign clauses in `gap_min.cnf` forbid those candidates, each by $x\lor\neg z\lor(\pm u)\lor(\pm v)$ with like signs on the diagonals. The other clauses prescribe the five colours or exclude monochromatic rectangles. The geometry checker verifies the clauses and the LRAT check proves inconsistency.

Fix an eligible reserve point. For uniform background words in the four gaps some candidate holds with probability at least $1/99$. Use the gap immediately following the last change of B. Fix the other gaps temporarily. On the selected gap use a square grid of side $2^{56}$. At successful points record the horizontal colours on ABD and BDE, where horizontal means the reserve word stays fixed. There are $15+15-4=26$ representatives. Four singleton colours and two diagonal colours are fixed, leaving 20 bits. Applying the two convexity steps above, including the other gap backgrounds in the averages, with $D=2^7,m=2^{20}$ gives probability at least $2^{-91}$ for four successful corners with the same record.

Select an edge of each colour from these corners as possible middle axes $C_0,C_1$. Use only one at a time. For each window ABCDE ignore edges changing both A and E. Every horizontal edge with C common now ignores its value. Guessing the candidate and both middle edges uniformly, then averaging over reserve points, gives one common selection retaining at least

$$6^{-7}\,99^{-1}\,2^{-91}/36\ge2^{-123}$$

of the reserve points. The two windows share the 26 representatives with C fixed. Of the 101 representatives per window, 57 change C (see `center_count.cjs`). The joint horizontal record costs $26-4-1+2(57-1)=133$ bits, since the two BD diagonals have equal colour and each middle singleton is prescribed.

## 4. A two-row obstruction

Split the reserve into rows and columns. For an ordered row pair at one column let $T$ consist of its root colour (external position fixed) and the two cross colours per representative according to which row is at the smaller external endpoint. Suppose two columns share a row list, all their chosen points have the same joint horizontal record, and every row pair has equal $T$ in both columns in each window.

At each row let $q$ be the colour across columns with external position fixed. Use $A,B,C_1,D,E$ for $q=0$ and $E,D,C_0,B,A$ with colours complemented for $q=1$. Both have singleton colours 00111 and normalized column root 0. Reversal preserves the interval rule. For rows of the same $q$ let $p$ be the normalized BD diagonal colour and $r$ the normalized row root for a pair of rows. Denote the ordered cross colours of a column change together with B or D by $b,d$ respectively. Then $b\ne00$ by the B-column rectangle.

**Finite lemma B.** For fixed $q$ the following records must be different at different rows.

* If $p=1$, record only $b$.
* If $p=0$, record $b$ and, unless $b=11$, the class of $d$ in $\{00\},\{10\},\{01,11\}$.

Here is the case reduction for the certificates in certificates.txt. Each formula has two column values, two row values and five external bits in that order from least significant. Use all 16,384 rectangles whose total change avoids changing both outermost external axes. Identify variables by the interval rule, horizontal agreement and middle-axis deletion, and equality of $T$ across columns. For edges changing both row and column retain both reserve endpoints. The four bd files additionally impose equality of $b,d$ between rows and give contradictions for all $p,r$. In the other nine files assume equal $b$ and exclude equality of $d$ by four clauses justified by those four proofs.

| $p,r$ | Files by prefix | Cases excluded |
|---|---|---|
| 1,0 | ob | All equal $b$ |
| 1,1 | tip, s0, s1, s2 | $b=11$, then all distinct pairs of $d$ for mixed $b$ |
| 0,0 | tip, s1 | $b=11$, or mixed $b$ with one $d=11$ and the other mixed |
| 0,1 | tip, v1 | Same cases as the preceding row |

Mixed means 01 or 10. For mixed $b$, s0 puts a row with $d=00$ first, s1 puts $d=11$ first with the other mixed, and s2 takes the two different mixed values. These exhaust distinct pairs for $p=1,r=1$.

For clarity, row exchange sorts the two reserve diagonals where imposed, except that s0 and s1 instead fix the designated first row. In v1 we can sort those diagonals even after fixing the first row by exchanging columns and reversing B together. This preserves the ordered $b$, and reversing D if necessary restores the mixed orientation at the second row. Each external axis may independently be reflected to sort its first unequal pair of cross colours in reserve-pair order $(0,1),(2,3),(0,2),(0,3),(1,2)$, where the index is column plus twice row. The other axes' comparisons are unchanged. These normalizations take place after assuming record equality. The audit programs independently enumerate equal integer midpoints and compare the generated clause sets.

The two choices of $q$ induce opposite values of $p$. Thus at most $3+(1+2\cdot3)=10$ records are available across the two choices. Eleven rows are impossible.

## 5. Counting row-pair records

We give the details behind the numerical computation to specify what must be checked beyond SAT. For one window, complement colours if the row root is 1, so the root is 0. Each external representative carries a three-bit label (horizontal colour as high bit, followed by the ordered cross colours). Label 000 is forbidden by the rectangle with the row direction.

On three ordered axes numbered from the low bit, write the singleton labels as $x,y,z$, the adjacent diagonal pairs as $g=(03,12)$ and $h=(06,24)$, and the remaining representatives as $K=(05,14,27,36)$ and $U=(07,34,16,25)$. Digits here are vertex numbers. At fixed $s=(x,y,z,g,h)$ and fixed horizontal bits $\theta$ of $(U,K)$, let $f(K)$ count choices of $U$ passing all 100 rectangle tests on the three axes and the row. Compute

$$n_s(\theta)=\sum_K f(K),\qquad P_s=\max_\theta\sum_K f(K)^3.$$

The two C++ programs enumerate these tables independently by lifted faces and by integer midpoints. They agree byte for byte. The following explains the six factors used in the aggregation.

On four consecutive axes hold the two overlapping triples fixed. For edges changing both outer axes, consider the four words on the two middle axes. Each word carries the pair of outer diagonal labels at that word. Each of the six unordered pairs of words gives a three-axis box with their difference as middle direction. Its four remaining labels are private to the pair. The four pairs of outer diagonal labels and these six groups of four give exactly 32 representatives. Discarding additional constraints gives an upper bound by summing the product of six completion counts over the four word variables. Each variable occurs in three factors. Applying Hölder with exponents $(3,3,3)$ to one variable at a time bounds the sum by the product of six cube roots of $P_s$. Maximizing a factor over unknown parts of $s$ preserves the bound.

More explicitly, fix the central BCD state with adjacent pairs $g,h$. On ABCD choose A and the AB pair, then count ABC completions by $n$. For the six factors with outside axes A and D, the middle directions are B twice, C twice, and each BC diagonal once. For B retain the AB pair, for C retain CD, and for the two diagonals retain their respective middle labels. Maximize over the remaining adjacent pairs. Round the cube root of the product upwards. Multiply by the ABC count and sum over A and AB at fixed horizontal bits, then maximize over those horizontal bits. On BCDE use the same construction with C twice, D twice and both CD diagonals, retaining BC for C and DE for D. Multiply the two resulting bounds by the central count and sum over central states at fixed central horizontal bits. The program join_geometry.cjs checks the representative coverage and orientations.

Let $T_r(i)$ be the resulting bound at original root $r$ with the normalized twelve bits $i$ in order $g,h,U,K$. The number of records at fixed original horizontal table is bounded by $T_0(i)+T_1(4095-i)$. The maxima with the final nibble 0 and 15 respectively are

$$349977328347177138686892440970672256<2^{119},$$
$$132524962666987667474635021759488448<2^{117}.$$

The last four bits encode the two BD diagonals at both middle positions. The two normalized windows therefore cost at most 236 bits per row pair together. This argument does not delete the common middle bit on row-changing edges.

## 6. Final count and verification scope

Use 261 row bits. More than a $2^{-124}$ fraction of columns have eligible fraction greater than $2^{-124}$, by the overall density in Section 3. In each such column one class of the joint horizontal record has more than $2^{261-124-133}=16$ rows. Choose eleven in order. The joint table, row list and all pair records together require

$$w=133+261\cdot11+236\binom{11}2=15984$$

bits. With $w+124$ column bits two eligible columns have identical records, contradicting Section 4. This gives $L=16369$ and

$$N^*\le L+S<E(E(2L+2k+30))=E(E(33678)).$$

CrossClasses.lean checks the numerical parameters, elementary coding and pigeonhole bounds, and the last inequality conditional on the extraction estimates. The combinatorial proof, identification of SAT variables, LRAT proofs and finite counting algorithms remain outside Lean. The result is submitted for independent scrutiny. AI assistance was used in the research, computation and preparation of the manuscript.

