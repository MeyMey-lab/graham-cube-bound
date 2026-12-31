# A double exponential bound for the geometric Ramsey problem on the binary cube

**Eiki Suzuki** · Computer-assisted research preprint

## Abstract

Let $N^*$ denote the least dimension in which every two-colouring of the complete graph on the binary cube has a monochromatic coplanar four-clique. We prove

```math
N^* < 2^{2^{2189}}.
```

The construction uses a constant-weight reserve and an ordered family of external coordinates. A table is compared only after the last logical block on which its endpoints differ has been completed. Two overlapping restrictions suffice for the finite obstructions. A weighted count of parallel edges supplies the middle block. Incidence bounds for triples and quadruples of rows then contradict the density of eligible reserve points.

The proof combines mathematical arguments, finite computations and partial Lean verification. [Verification instructions](REPLAY.md) specify which claims are checked by each program. In particular, the Lean theorem takes the extraction of incidence data as a hypothesis.

## 1. Geometry and plan

Write $Q_n=\{0,1\}^n$ and $E(t)=2^t$. For background see [Lavrov, Lee and Mackey](https://arxiv.org/abs/1304.6910). We use all unordered pairs of distinct vertices, including diagonals. Two different pairs with equal coordinatewise integer sum form a parallelogram with four distinct vertices. Since all vertices are on a sphere it is a rectangle. Equivalently, the vertices are obtained by flipping two disjoint nonempty masks separately and together. Conversely a plane containing four distinct cube vertices cuts the sphere in a circle. The restrictions of two independent coordinate functions give an injective affine projection of that plane onto two coordinates, sending the four vertices to a square. Thus they form a parallelogram. Selecting two distinct words in each of several disjoint blocks preserves such configurations because every physical bit is fixed, copied or complemented.

Assume a colouring avoids monochromatic rectangles. Reserve 1407 coordinates and use only the $V=\binom{1407}{280}$ words of weight 280 there. Put $D=V^2$ and $Q=2^D$. An edge with a common reserve word is called horizontal. A nonconstant ordered pair of external words has a table with one bit per ordered pair of reserve words. Interchanging the external words transposes this table. A single external word has a vertex label recording the colours between distinct reserve points in its fibre. Both fit in $D$ bits.

Use 116 external binary choices grouped in the order

```math
2,\ 2,\ 52,\ 2,\ 1,\ 1,\ 52,\ 2,\ 2.
```

A two-bit block offers the ordered endpoint choices $(0,1),(0,2),(0,3),(1,2)$ with the low bit first. These are the two sides incident to 00 and both diagonals. The first and last blocks are the outer axes. The two length-52 blocks are gaps. The five other inner choices have masks $1,2,4,8,16$ in their own five-bit coordinates. The **interval rule** deletes common bits strictly before the first difference and strictly after the last. Deletion means setting those bits to zero. Equal external endpoints have a common vertex label.

We first describe the fixed list of candidates, then the extraction, which is simultaneous for the entire list. Horizontal pairs obey the physical interval rule on the 116 choices. For nonhorizontal edges we need only the logical rule specified in Section 3.

## 2. A finite list of candidates

Number the inner directions by bit masks $1,2,4,8,16$ in that order. Fix the singleton colours at $1,2,16$ to $0,1,1$ respectively. Represent an edge by its unordered endpoints after zeroing all bits strictly outside the interval of differences. The interval rule justifies one Boolean variable per representative, with true meaning 1.

For three words $a,b,c$ write $u=a\oplus b$, $v=a\oplus c$, $d=a\oplus b\oplus c$. Require $0<u<\operatorname{lowbit}(v)$ with $v>0$, and require $u=1$ or $v=16$. Thus the two directions are separated and there is a designated gap between them, after the first axis if $u=1$, otherwise before the last. The edges $ab,cd$ have equal colour because their backgrounds differ only to their right. Likewise $ac,bd$ have equal colour. For each sign $\sigma=\pm1$ a candidate exclusion is

```math
e_{ab}\lor\neg e_{ac}\lor(\sigma e_{ad})\lor(\sigma e_{bc}),
```

where minus negates a literal. A false clause gives exactly the two side colours 0 and 1 and two diagonals of the same specified colour. These are the signed candidates needed below.

The [formula](local.cnf) contains singleton prescriptions, avoidance constraints and 83 distinct candidate exclusions. The [geometry checker](geometry.cjs) reconstructs the numbering and tests every clause. It enumerates rectangle diagonals independently by grouping unordered pairs with identical coordinatewise integer sum. For each rectangle it allows the two clauses forbidding all six edges to have one colour. It separately generates the allowed exclusions by the three-word test above. Only inclusion in the allowed clauses is necessary. If an avoiding colouring missed the selected candidates it would satisfy the whole formula. The checked LRAT contradiction therefore proves coverage. For each retained clause fix the lexicographically first witnessing triple in increasing integer order. All three prescribed singleton colours will be supplied in Section 4.

## 3. Extraction at logical block boundaries

The logical axes are called $A,B,C,D',E$ in this section to distinguish the fourth axis from the table size. In each candidate the two separated directions are $B,D'$. Replace inner bits 1, 2 and 5 (positions counted from 1) by the selected two-bit endpoints. The designated gap supplies any two different words as $C$. The other gap has any common word. With these conventions the five consecutive logical blocks have physical end positions

```math
(2,4,56,114,116)\quad\text{or}\quad(2,60,112,114,116).
```

Padding bits common to both ends belong to the indicated block. The four inner words split as the product of the two $B$ choices and the two $D'$ choices, since the masks are separated by the designated gap. The orientation and exchange of the outer blocks after reversal preserve interval independence.

### Comparing the two restrictions

Only the two wings ABCD' and BCD'E are used. Section 6 specifies the finite inputs. Realize the first wing at the first chosen E endpoint and the second at the first chosen A endpoint. They intersect in the same BCD' slice. Comparisons of a pair changing A across the E bits are unnecessary. In more detail, use the first-wing value whenever A changes and E is common, irrespective of the common E value. Do the symmetric thing for E changes. For pairs changing neither, both restrictions give the actual same table by the inner comparisons below and backward independence. This defines consistent values for all representatives in the obstruction. Any rectangle used there has at least one outer axis constant, since varying both would include a pair differing on both. Its six values are simultaneously realized by fixing that constant axis at its first endpoint. Thus avoidance holds on the joined data. The same slices are used across all rows and columns. The horizontal rule already gives the actual horizontal values. This argument would not permit adding arbitrary rectangles using both outer changes.

### Forward invariant

For a particular possible final pair let $r$ be the physical end of its last differing **logical** block. Keep its entire ordered-reserve table independent of the common suffix from position $r+1$ to $j$ once $j\ge r$, for a fixed context beyond $j$. Stop at 114 if A changes and otherwise at 116. If E changes, backward independence already suffices. No claim is made about a common physical tail *within* the final differing logical block.

At $j=r$ the invariant has empty suffix. At the extension to $j+1$, take two positions where all earlier invariants hold. For each continuing pair the earlier invariant permits zeroing the common suffix already processed (zero means the first selected word). Backward independence permits zeroing the common leading bits. The resulting prefix table is a single label component. Agreement at the two positions proves the enlarged invariant. Newly completed pairs need no comparison at this step. Untouched later bits are fixed in this induction, so the same argument applies to the first E slice when the A comparisons stop. For the horizontal labels use the full physical interval induction throughout. This gives exactly the logical common-end deletions used by the two wings. In particular, no intermediate projection of a pair with a still unfinished difference must be matched.

### The number of labels

For $1\le j<116$, let $h_j$ include one unit for horizontal labels and one unit for each distinct continuing normalized table at the extension to $j+1$. The horizontal labels together fit since $2^{232}V<D$. The count is independent of the colouring. Here is explicit pseudocode for the other units.

1. Loop over the 83 witnesses and the $4^3$ replacements for the three inner two-bit blocks. Take all ordered pairs from the four inner words. For $A$ take either two zeros or any allowed pair in either order. For $E$ take only zeros, as pairs differing there have no forward comparison.
2. Give $C$ either two common entries or two distinct entries. Represent the unused gap by a common entry. Skip identical pairs. Find the last differing logical block and its end $r$. Delete all bits beyond $r$, and common leading ordinary bits and gaps before the first difference. Retain a whole changing gap, including any common prefix within it.
3. Record the unordered ordinary endpoints and the state (absent, common or changing) of each gap. Insert this key into a set at each $j$ from $r$ through 113 if $A$ changes and through 115 otherwise. A state with no ordinary difference and a changing gap represents unordered distinct gap endpoints. The other keys use ordered gap endpoints relative to the sorted ordinary endpoints.
4. A common gap contributes $G=2^{52}$ possibilities, a changing gap $G(G-1)$, a deleted gap one. Multiply and halve only in the unordered gap case. Sum over each set and add the horizontal unit.

See the [mask implementation](logical.py), the [independent string implementation](logical-audit.cjs) and [115 counts](budget.json). A partial prefix past the last active block is represented by zeros in its common suffix, so one symbolic key covers it.

### Backward construction and forward averaging

Use list lengths $p_1=2$, $p_{j+1}=Q^{1+h_j+e_j}$, where $e_1=3$ and $e_{j+1}=2+h_j+2e_j$. Write

```math
W=10+\sum_{j=1}^{115}(1+h_j+e_j)=7245394367067951431785485260862116283318330435043080.
```

Proceed backwards. Initially the cost $C'$ of the later coordinate lists is zero and their product of lengths $P'$ is one. At a current word record its later lists, common vertex label and all unordered later pair tables. This costs at most $B'=C'+D(1+\binom{P'}2)$ bits. Use a block of $\ell=B'+\lceil\log_2 p_i\rceil$ coordinates. By pigeonholing choose $p_i$ different words with identical records. The later lists can first be constructed separately in each fibre, since their lengths and coordinate costs are fixed. Equality of these records makes the later lists identical, with common-prefix independence and a common vertex label by induction. Update $C'$ by adding $p_i\ell$ and multiply $P'$ by $p_i$. The expression $C'+D(1+(P')^2)+DW$ dominates $\ell$ and grows by a factor at most $2p_i^2$. The final list cost bounds the external dimension $S$, so

```math
S\le D(W+2)2^{116}2^{2WD}\le 2^{(2W+999)D}.
```

Here $W+2<2^{183}$ and $\log_2 D\le D$.

In forward order draw two distinct positions uniformly in each list. For any fixed later context the success probability through $j$ is at least $Q^{-e_j}$. This is true at the first position by the backward rule. For the next position set $n=p_{j+1}$, $d=Q^{e_j}$, $m=Q^{h_j}$. For each of the $t$ equally likely earlier choices mark the positions where those choices succeeded. Label them by the tables just counted. If the total number marked is $s$ and $a$ counts ordered distinct equal-label successes within those contexts, then

```math
tn\le ds,\qquad s^2\le tm(a+s),\qquad 2md\le n.
```

The middle inequality is Cauchy–Schwarz over $tm$ class sizes. Thus $s\ge2tm$ and $tn(n-1)\le2md^2a$. The invariant shows that each such pair works. Since $2md^2\le Q^{e_{j+1}}$, the induction follows. This proves existence with the announced bound on $S$.

## 4. Prescribing colours and counting horizontal records

Each of the five blocks of length two supplies one of four edges: one representative of each parallel class of sides, and both diagonals. For each reserve point the interval rule makes opposite sides agree and makes the four colours independent of the settings outside that block. Since the square is not monochromatic, each colour occurs between once and three times among the four choices.

The five prescribed colours in order are $0,0,1,1,1$. At a fixed reserve point let $a_i$ count the choices meeting prescription $i$ in the original colour naming. Counting tuples for **both** possible global namings gives

```math
\prod_{i=1}^5 a_i+\prod_{i=1}^5(4-a_i)\ge 36.
```

Indeed the expression is affine separately in each input, so its minimum on $[1,3]^5$ is attained at a corner. There it is $3^t+3^{5-t}$, minimized at 2 or 3 entries equal to three.

Sum the inequality over reserve points, then average over the $2\cdot4^5$ choices of naming and edge tuple. Some **single** naming and tuple work for at least $36/(2\cdot4^5)$ of all points. The naming is fixed before selecting the inner candidate. Restriction to two words in each block preserves rectangles and the interval rule. This gives the same outer colours and inner pattern `01**1`.

Fix such a tuple and naming. At each retained point and each joint setting of the two gaps, assign the first successful signed candidate in clause order. Section 2 ensures there is one. For a fixed candidate use its designated gap as the variable gap and hold the other gap fixed. If the two diagonals have colour 0, reverse the logical order and complement both colours. This keeps the two outer colours $0,1$ and the colours of $B,D'$ equal to $0,1$, while making the two diagonals colour 1. The operation is fixed by the candidate, independently of the reserve point.

At every marked setting store the horizontal restrictions to $ABD'$ and $BD'E$. The $AB$ and $D'E$ diagonal colours are fixed throughout the trial because their intervals exclude the variable gap. In a triple numbered by increasing significance the 15 representative pairs are

```math
01,02,04,03,12,06,24,05,07,14,16,25,27,34,36.
```

The first seven bits specify the three singletons and two adjacent diagonal pairs. The last eight vary. For the left triple the allowed counts over the four possible outer-diagonal patterns are $0,161,161,113$, and for the right triple $24,72,72,0$. Indeed one checks the 256 completions in each case by forbidding a constant colour on each rectangle. The [geometry calculation](check-counts.py) obtains the ten distinct tests from the twelve rectangles. [Boxes.lean](Boxes.lean) verifies these finite counts from the masks. The joint record therefore has at most $m=161\cdot72=11592$ values.

## 5. Finding the central edge

Consider a finite uniform choice of trials. Each trial has an avoiding red/blue colouring of the edges of $Q_g$, a subset of marked vertices, and a label from at most $m$ possibilities on each marked vertex. Different trials may use different colourings, marked subsets and labels. Write $N=2^g$ and let $s$ be the mean marked fraction. A success is a blue edge with both endpoints marked and carrying the same label.

Fix a set of $X\ge2$ distinct masks in $Q_g$, the same for every trial. Use the following sum, including the diagonal for convenience,

```math
F=\sum_{a,b}2^{|a\oplus b|}.
```

Here $|\cdot|$ is Hamming weight. Define two success probabilities, each averaged over the trials.

* $p$ uses two independent uniform words. Equal words fail.
* $q$ uses a uniform centre $z$ and a uniform ordered pair of distinct masks $a,b$, giving the words $z\oplus a,z\oplus b$.

**Lemma.** With $v_+=\max(v,0)$,

```math
(224Xs-248m)_+^2
\le 10000\, X(s+2Np)\left(\frac{mF}{N}+X^2q\right). \tag{1}
```

**Proof.** In each trial let $d_x$ be the number of successful neighbours of $x$, zero at unmarked vertices. Give an ordered pair of distinct marked vertices of the same label weight

```math
w(x,y)=\frac{1}{1+d_x+d_y}.
```

Both colours are included. Let $W_z$ be the total weight of such ordered pairs among the $X$ words at centre $z$.

Fix distinct masks $a,b$, a label, and the bits of $z$ on the support of $a\oplus b$. Take the $t$ centres giving red pairs with this label at both ends. Distinct centres give disjoint parallel pairs. Indeed their difference is nonempty and disjoint from the mask difference. Any two of the pairs are opposite sides of a rectangle. Since both are red, some cross edge between their endpoints must be blue. All four vertices have the same label. For one fixed pair the $t-1$ other pairs have disjoint vertex sets, so these witnesses give at least $t-1$ distinct incidences at its two endpoints. Consequently $1+d_x+d_y\ge t$ and the total weight in this class is at most one, also for the empty class.

There are $2^{|a\oplus b|}$ settings of the fixed bits. Sum over labels and masks and divide by $N$. The blue contribution is at most the unweighted success count. Hence

```math
\mathbb E W_z\le mF/N+X^2q. \tag{2}
```

For the other direction, group the translated words at each centre by marked label. Pad with empty groups to $m$. In a group of size $u$ write $D=u+2\sum_x d_x$ and let $W'$ denote the group weight. For $u\ge2$ the sum of the denominators over ordered distinct pairs is $(u-1)D$. Cauchy–Schwarz yields

```math
D W'\ge u^2(u-1).
```

For every nonnegative integer $u$,

```math
(224u-248)_+^2\le 10000\,u^2(u-1)_+.
```

This follows directly for $u=0,\ldots,6$ and from $224^2\le 10000(u-1)$ thereafter. Thus $(224u-248)_+\le100\sqrt{D W'}$ even for empty and singleton groups.

Sum over all groups and apply Cauchy–Schwarz over the groups, centres and trials together. Normalize the sums by the number of centres and trials. The mean sum of $u$ is $Xs$ since translation by any mask is a bijection. The mean sum of $D$ is $X(s+2Np)$ because the mean degree of a uniform vertex is $Np$. The weights sum to $W_z$. We obtain

```math
(224Xs-248m)_+^2\le10000\,X(s+2Np)\mathbb E W_z.
```

Combining this with (2) proves (1). In particular the choice between the two sampling rules can be made **after averaging**. No knowledge of the marks is needed to sample an edge. $\square$

Choose a uniform retained reserve point, a uniform candidate and a uniform unused-gap word as a trial. Mark a word precisely when that candidate is assigned. Since each joint setting is assigned once, $s=1/83$. Blue means normalized colour 1. The chosen gap has the same horizontal colours at all external settings outside the gap by the physical interval rule. A successful edge gives the axis $C$ with colour 1. Equal labels at its two ends mean a common value of $C$ can be deleted on horizontal pairs in either restriction, even inside the interval. This is not imposed on cross colours.

Use $m=11592$, $N=2^{52}$ and the masks of weight at most five, so $X=2893164$ and $F=5273810097681516$. Put $z=439100593590$, $D=2^{96}$. Then $224X>248\cdot83m$ and

```math
830000X(D+166Nz)(mFD+NX^2z)<(224X-248\cdot83m)^2ND^2.
```

By (1) the two aggregate success probabilities cannot both be at most $z/D$. Averaging the better sampling rule fixes common data. Including the five outer prescriptions and both colour namings gives eligible fraction at least

```math
\rho=\frac{36z}{2\cdot4^5D}.
```

Averaging includes the gap endpoints, the candidate and the unused setting. Thus the eligible fraction is attained with common data across the retained reserve points. The following discussion writes $D$ for the fourth logical axis in place of $D'$.

## 6. Finite obstructions and the frame budget

### What is recorded

Use the five logical axes $A,B,C,D,E$ in that order. Their horizontal singleton colours are $00111$, and both horizontal $BD$ diagonals have colour 1. An external representative is an unordered pair of distinct five-bit words after deleting common bits outside the interval from the first difference to the last. Retain only pairs whose difference avoids at least one of $A,E$. There are 101 representatives. Indeed each of $ABCD,BCDE$ contributes $4+3\cdot2+2\cdot8+32=58$, and their common triple contributes 15. At each eligible reserve point the **frame** $h$ is the horizontal colour for every representative. In this frame, common values of $C$ can also be erased by construction.

For a pair of distinct rows in one column, fix an order of the rows and write $r$ for the colour of the edge between them at a fixed external word. This *row root* is independent of that word. For each external representative $x<y$ record the colour from $x$ in the first row to $y$ in the second row and the colour with the rows exchanged. Together with $r$ these are the **row-pair record**. Common values of $C$ inside the interval must be retained for these cross colours. Take row order consistently across columns. Let $a_h$ bound the number of possible records for a pair of rows both having frame $h$.

A collision of $t$ rows means two distinct columns with the same $t$ distinct row names available in both, all $2t$ points in frame $h$, and each of the $\binom t2$ ordered-by-name records repeated across the two columns. It suffices that every pair of these rows and the two columns form an embedded square with the same row and column names. No cube spanned by all $t$ rows is assumed.

### The collision test

Write $q$ for the colour across the two columns at a single row, again independent of the external word. For rows of the same $q$ normalize by reversing the external order and complementing all colours if $q=1$. The normalized column root is zero. The singleton colours and $BD$ diagonal colour are respectively $00111,1$ for original root zero and $00011,0$ for original root one. Let $b$ be the ordered pair of colours of the two diagonals involving a column change and $B$. It cannot be 00 since that square has four sides of colour zero. In each original root class no two rows can have the same $b$. The finite checks for this step are the equal-$b$ two-row exclusions for $00111$ and the two row-root cases for $00011$ (the sector reduction and the separate root-one check).

The general construction of the pair formulas is as follows. Order the seven coordinates as column, row, $A,B,C,D,E$ from low bit to high bit. Group unordered vertex pairs by their coordinatewise integer sum. Two different pairs in one group are the diagonals of a rectangle. Discard rectangles whose combined support contains both $A,E$. There are 16,384 remaining rectangles before clause deduplication. For each one forbid the two monochromatic assignments on its six edges. Identify variables using the external interval rule, horizontal agreement including common-$C$ deletion, and equality of the row-pair record between the two columns. If both reserve bits change, retain the two reserve endpoints. Thus an actual collision supplies an assignment satisfying all the rectangle clauses before the additional case restrictions. Within a joined three-row test, identify horizontal colours across all three pair formulas and identify each column-changing edge at one row wherever that row occurs. Edges changing row belong to their own pair. An assignment on a shared edge cannot be independently reoriented for each pair.

The following are the finite exclusions used in the proof. The names in parentheses are paths within the [reproduction archives](reproduction/).

* **Original root zero.** The ordered pair 11 cannot coexist with either mixed pair by the two tests in `graham-6548/Six.md`. For 01 and 10, use the indicated order of rows. Simultaneous column and row reflection, simultaneous column and $B$ reflection, and the two independent $C,D$ reflections preserve the specification. The resulting central representatives number 341 and 572 for the two row roots. Six preliminary exclusions and 22 grouped refutations eliminate these cases (`graham-2530/four`). There is at most one row of original root zero.
* **Original root one.** Three rows would give $b=11,01,10$ in that order after normalization. For the first two rows use simultaneous column and $B$ reflection and the two $C,D$ reflections. The central representatives number 594 and 561. Five preliminary exclusions and 16 group refutations leave only normalized row root zero and horizontal orbit 76 or 78 (`graham-2530/five`). The same conclusion holds for the first and third rows by exchanging columns. Extend the first pair to the three pairs in a single coordinate system, testing both possible roots for the last pair. The resulting four joins are refuted (`graham-2530/tri`). The case `tri_760` uses a refuted 33-literal partial assignment for the two additional tables and its 32 symmetry images as exclusions. Here a $B$ reflection is accompanied by a column exchange. The input and geometric checks for these extra clauses are part of the finite proof. Hence at most two rows have original root one.

These two bounds forbid every four-row collision. For the three-row test, the only possible original roots are $1,1,0$. Use a single reversal and colour complementation for all three rows so the first two are normalized as in the second case. In particular the third row now has column root one.

On $B,C,D$ with $B$ least significant, pack the horizontal colours at $03,06,07,12,16,24,25,34$ from low bit to high bit to define $v$. Here $ij$ denotes the pair of words numbered $i,j$. The two $BD$ diagonal colours are already fixed. For the reversed and complemented triple, use the pair order $03,12,06,24,07,34,16,25$. A reflection mask $m$ acts on the endpoints $i,j$ by XOR with $m\mathbin{\&}(i\oplus j)$, since common coordinates in these horizontal pairs have been deleted. Minimize the byte with the first listed bit least significant over these masks, then read its bits in reverse order to get the file index $k$. The byte is the high part of the central representative, so minimization of the remaining twelve bits cannot change the orbit. The implementation is `graham-2530/three/types.cjs`.

Of the 36 nonempty types, 30 give

```math
k\in\{94,108,110,124,126,154,186,218,250\}.
```

For these indices the first two rows cannot involve $b=11$ by the two-row checks above. The pair 01,10 leaves two choices of row root. Six preliminary exclusions and the 18 resulting joins exclude these collisions. Four more types $v=45,57,75,139$ have $k=78$. The possibility 11,01 with root zero is excluded by `join_five_1078`, and the two roots with 01,10 by `join_case_1078` and `join_case_2078`. The former uses all 31 selectors for that group. The [27-input manifest](two-types-inputs.txt) covers all these checks. The remaining types $v=61,203$ have $k=76$ and use only the four-row prohibition.

### Counting frames and records

Count horizontal frames by first fixing $v$ and completing the two four-axis restrictions separately, including the common-$C$ rule. Every full frame gives one pair of completions, and that pair determines the frame. Thus the product of the two counts bounds the number of frames in a type. The two horizontal tables in `graham-6548/other.cjs` are summed at central colour 1. In the same table the record bound adds both possible row roots, undoing the colour complement on the root-one term.

Here is the local counting rule. XOR every colour with the row root so the root becomes 0. Each representative then carries a label of three bits consisting of the horizontal colour as high bit and the two ordered cross colours. Label 000 would give a monochromatic square with the row direction. On a three-axis box use labels in the order

```math
01,02,04;\quad03,12;\quad06,24;\quad05,14,27,36;\quad07,34,16,25.
```

The last four labels change all three axes. At fixed singleton and adjacent-pair labels, and fixed outer diagonal labels $05,14,27,36$, count completions of the last four labels with specified horizontal bits $u$. Use all 100 rectangles of the three axes and the row bit. This is the local table $f$.

Fix the overlapping triple states $ABC,BCD,CDE$. In a wing $ABCD$ or $BCDE$ denote the four middle two-bit words by $0,1,2,3$. Write $Z_w$ for the two outer diagonal labels at $w$. Each pair $e=ww'$ of words defines a three-axis box with the change between those two words as its middle direction. The labels at $Z_w,Z_{w'}$ and those of the fixed triples supply all inputs to $f_e(Z_w,Z_{w'};u)$. The four remaining labels are private to this pair of words. This accounts for $4\cdot2+6\cdot4=32$ outer-changing representatives. Ignoring further constraints gives a product upper bound for fixed $Z$. Summing over their hidden cross colours counts all possible records. Each $Z_w$ occurs in three factors. Successive applications of Hölder with exponents $(3,3,3)$ bound the sum by the product of the six factor norms on their incident variables.

For a pointwise bound at a fixed frame one can take the cube root of $\sum_{Z_w,Z_{w'}} f_e(Z_w,Z_{w'};u)^3$ and maximize over permitted horizontal bits. The sum over the fixed triple states retains the central labels shared between the wings. For the diagonal word pairs 03 and 12, the pointwise tables use factors $16F_{ij}\le P_iQ_j$ to separate a wing-side adjacent pair $i$ from the central pair $j$. Their combined divisor is 256 per wing. The two factors indexed by the wing use the **same** triple completion. The detailed loops in `graham-6548/build_weights.cpp` and `other.cpp` give `otherterms.txt`, with columns $v$, central table index, frame bound and record bound. Summing frame bounds and taking the maximum record bound over the 34 three-row types gives

```math
C=254669393561640,\qquad P=5869938599463350479633165680760.
```

For the four-row types use the $\ell^{3/2}$ norm over the frame index. In the left wing the four horizontal pairs at $Z_w$ have pattern $(S,T,S,T)$, and in the right wing $(S,S,T,T)$. Only the horizontal bits are identified. In the left wing the two factors 01,23 share $u$. In the right wing these are 02,13. For those two factors use $\|f_e f_{e'}\|_{3/2}\le\|f_e\|_3\|f_{e'}\|_3$ by Cauchy–Schwarz. The other factors have separate horizontal bits. Use the triangle inequality to sum over hidden cross colours and the same three-factor Hölder bound on each $Z_w$. The resulting costs for the two shared and four separate factors, respectively, are

```math
B_e^3=\sum_{Z_w,Z_{w'}}\sum_u f_e^3,
 \qquad F_e^3=\sum_{Z_w,Z_{w'}}\left(\sum_u f_e^{3/2}\right)^2 .
```

The sums on $Z$ keep their prescribed horizontal bits. For these norm tables only, let $b$ be the maximum of the rounded-up matrix $F_{ij}$ and let $b_i$ be its row maxima. Choose $P_i$ least with $P_i^2 b\ge4096 b_i$ and $Q_j=\max_{P_i>0}\lceil64F_{ij}/P_i\rceil$, using zeros for a zero matrix. Hence $64F_{ij}\le P_i Q_j$. For the two diagonal factors divide by $64^2=4096$ **once per wing**, rounding up.

Across completions, sum hidden labels by the triangle inequality and combine disjoint horizontal components by their $\ell^{3/2}$ norm. Concretely, at fixed middle triple state, outer singleton label and $S,T$, first group by the four horizontal outer-diagonal bits of the wing triple, then by the four horizontal bits changing all three axes of that triple, taking 16-component norms at both steps. The final grouping by the two horizontal bits of the outer adjacent pair and $S,T$ has 64 components. Multiply left and right bounds at each fixed central state by multiplicativity of the norm on tensor products, and sum over central states including both row roots. This computation is in `graham-2530/moment`. For each of table indices 3503 and 3679 the frame count is at most $9280735054944$ and the norm is at most

```math
t=154554225747658512544102747268448256.
```

Thus $H=18561470109888$. Put $B_h=\max(1,\lceil a_h^{3/2}\rceil)$. Then $a_h^6\le B_h^4$ and 

```math
\sum_h B_h\le M=H+2\lceil\sqrt{t^3}\rceil
=H+121520996284735603945406388018969275927795346124616226.
```

These are upper bounds. Padding with unused frames cannot invalidate the estimate.

## 7. Incidences on two layers and conclusion

Write $a/d=\rho$ with numerator and denominator as displayed in Section 5. Use $n=1407$ physical reserve coordinates. Label only the $V=\binom nq$ words of weight $q=280$, identified with subsets of $[n]$. For the four-row frames put $b=15$ and define

```math
J=\binom n{q-b},\qquad R=\binom{n-q+b}b,\qquad A=\binom nb.
```

Each centre $z$ of size $q-b$ has $R$ rows, indexed by $b$-subsets $a$ of its complement. The point is $z\cup a$. The global number of possible row names is $A$, which is larger than $R$. Each point belongs to exactly $\binom qb$ centres, and $JR=V\binom qb$.

**Collision lemma.** For any list of distinct row names present at both $z$ and $z'$, the column change $z\triangle z'$ is disjoint from every row difference. Indeed all the row names avoid $z\cup z'$. For any two rows their symmetric difference is nonempty. For distinct centres the column difference is nonempty as well. Thus every pair of rows has exactly the two-direction embedding required in Section 1. The same row at the two columns is identified consistently in all pair embeddings. In particular, none of the other corners of a larger cube in the reserve are needed.

Write $s_h(z)$ for the number of rows at centre $z$ having frame $h$. Fix an ordered tuple of four distinct row names and the six records in tuple order. At most one centre realizes this data in frame $h$ by the collision lemma and the four-row prohibition. With $(s)_i$ denoting the falling factorial, this gives

```math
\sum_z(s_h(z))_4\le A^4 a_h^6\le (A B_h)^4.
```

Put $K=\lfloor J^{1/4}\rfloor$. From $(s-3)_+^4\le(s)_4$ and the fourth-power mean,

```math
K\sum_{h,z}s_h(z)\le J(3KH+AM).
```

For the three-row frames choose $c=21$ instead, with centres of size $q-c$. Write

```math
U=\binom n{q-c},\qquad T=\binom{n-q+c}c,\qquad B=\binom nc,\qquad F=(BP)^3.
```

The same argument gives $\sum_z(t_h(z))_3\le F$. Thus $\sum_{h,z}t_h(z)\le C(2U+F)$ using $t\le2+(t)_3$.

The proportions of points in the two families are precisely their incidence sums divided by $JR$ and $UT$ respectively. This follows from the constant multiplicities in each construction. These proportions sum to at least $\rho$, hence

```math
\frac ad\le\frac{3KH+AM}{KR}+\frac{C(2U+F)}{UT}.
```

The inequality is impossible. In fact direct integer evaluation gives

```math
aKRUT>d\big((3KH+AM)UT+C(2U+F)KR\big).
```

For a reproducible evaluation compute each binomial coefficient by starting at one and multiplying successively by $(n-i+1)/i$ for $i=1,\ldots,k$ for a coefficient $\binom nk$. Take the fourth root by integer bisection. The [numerical check](check-counts.py) and [Lean development](FinalBound.lean) provide separate ways to check the strict comparison.

Thus every colouring in the constructed dimension forces a rectangle. Returning to the notation $D=V^2$ of Section 3, the budget satisfies $(2W+1000)D<2^{2189}$. Since $D>1407$, we conclude

```math
N^*\le 1407+S\le 1407+2^{(2W+999)D}<2^{2^{2189}}.
```

## 8. Verification boundary

[Boxes](Boxes.lean) checks the small horizontal counts. [Forward](Forward.lean) supplies the averaging argument in an abstract setting. [WingGlue](WingGlue.lean) handles the agreement needed to combine restrictions. In [FinalBound](FinalBound.lean), the structure underlying `IncidenceData` describes what the construction must supply. The theorem `noData` proves the incidence contradiction. The theorem `boundFromIncidence` assumes the dimension estimate and a map from each avoiding colouring to those data.

In particular the choice of tables and their sufficiency, the translation into clauses, the coverage of the finite cases and the assembly of the incidence data require mathematical review alongside the [computational checks](REPLAY.md). The Lean files contain no claim of a kernel check of that entire chain.