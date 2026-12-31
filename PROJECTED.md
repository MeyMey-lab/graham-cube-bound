# Restricting the reserve tables to candidate configurations

**Eiki Suzuki** · Computer-assisted research preprint · Partial Lean formalization

**Theorem.** For arbitrary two-colourings of all unordered pairs of distinct binary cube vertices, the least dimension forcing a monochromatic coplanar four-clique satisfies $N^*<2^{2^{2192}}$.

This supplement changes the forward extraction budget in the [two-type proof](TWO-TYPES.md). It retains the 83 signed exclusions, the two length-52 gaps, the parallel-edge estimate, both centre layers and the previously certified three-row and four-row obstructions. The result uses no rank hypothesis or pending solver case. Section 3 gives a limitation of the method.

## 1. Which tables need to agree?

Use [the layer construction, Sections 1 and 4](LAYER.md), with $V=\binom{1407}{280}$ reserve words, $D=V^2$, $Q=2^D$ and $k=116$ external bits in blocks of sizes
$$2,2,52,2,1,1,52,2,2.$$
All horizontal pairs at a fixed reserve word may use the interval rule. At each prefix their entire collection takes fewer than $2^{232}V<D$ bits, so reserve one additional unit of $D$ bits. In particular the five-axis avoidance tests, all choices from the two-bit blocks, and the whole gap colouring for the parallel-edge lemma are available.

For a nonconstant external pair, one complete table ranges over the ordered reserve endpoints. Swapping external endpoints transposes the table. Complete tables are needed only for the final two-row configurations, simultaneously over all possibilities for their construction. We now give an explicit superset before choosing any colours.

* For each exclusion in [the cover](COVER.md), take the lexicographically first witnessing triple $(a,b,c)$ in the three-word test, with the prescribed sign. Use the four inner words $a,b,c,a\oplus b\oplus c$. Designate the first gap if $a\oplus b=1$, otherwise the second. The exclusion identifies the required four literals, so this particular witness works whenever the clause is false. Opposite sides agree by the horizontal interval rule applied at the given joint gap setting.
* Replace inner bits 1, 2 and 5 independently by the ordered endpoints of any of $(0,1),(0,2),(0,3),(1,2)$ in the corresponding two-bit block. Retain every pair of the four words, including equal words. Use the same replacements at both ends. Either outer block can change by any of the same four choices in either orientation. Allow both to stay fixed. A common outer block is outside the differences and can be represented by zero. No two-row obstruction uses a simultaneous change of both outer blocks.
* In the designated gap allow arbitrary endpoints. In the other allow an arbitrary common word. This covers the common data selected by averaging in [the parallel-edge lemma](PARALLEL.md). Reversing the five logical axes and renaming colours acts on the same set of physical vertices.

For each prefix take the images of these pairs under truncation. Delete common bits outside the first and last differences and discard equal pairs. Count the distinct unordered images, then add one for horizontal tables to obtain $h_j$. A common outer block omitted above can also be zeroed after truncation since any surviving difference is still on its inner side.

Here is why projected counts suffice. The backward construction still records **all** later pairs. It supplies common-prefix independence for all reserve endpoints and a constant table for identical external endpoints. In the forward induction keep the interval conclusion for the actual truncated pairs, including their original common backgrounds. At an extension where the new bits agree, the two successful positions already reduce the old pair to its normalized representative by induction. Matching the table for that representative identifies the two values. The representative itself need not belong to the unnormalized list. If the new bits differ, there is no trailing common bit to remove and the backward rule handles the leading common bits. Equal prefixes use the constant table. The same induction applies to all horizontal pairs. Thus the label alphabet in the forward step is at most $Q^{h_j}$.

## 2. Counting and conversion

The [enumerator](projected.cjs) splits pairs according as neither gap, the first gap or the second gap changes in the prefix. Outside the gaps there are 12 bits. An unchanged gap contributes $2^n$ for its $n$ visible bits if it lies strictly between differences and one otherwise. For a changing gap mark a single change at its location to normalize the ordinary bits. Let $L,R$ indicate an ordinary difference strictly to its left and right. For first and last changes $0\le i\le l<n$, the number of ordered settings is
$$2^{Li+R(n-1-l)}\begin{cases}2&i=l,\\4^{l-i}&i<l.\end{cases}$$
Indeed the interior bits are unrestricted and each changing endpoint has two orientations. Sum and divide the total ordered count by two. The [second implementation](projected-audit.py) orders ordinary endpoints first and uses closed counts by span. The four gap factors for both sides, just one side, or neither are $4^n-2^n$, $2(4^n-1)/3$ for either single side, and $2n+\sum_{w=2}^n(n-w+1)4^{w-1}$. For identical ordinary endpoints halve the changing-gap factor.

With $e_1=3$, $e_{j+1}=2+h_j+2e_j$, the [115 counts](projected-prefix.json) give
$$W=10+\sum_{j=1}^{115}(1+h_j+e_j)=50292220009406140409605134671390057185160022049656207.$$
The backward dimension estimate of [Section 4](LAYER.md#4-external-extraction-and-cost) still applies with $k=116$ and $W+2<2^{183}$. The unchanged strict incidence inequality of [the two-type proof](TWO-TYPES.md#2-counting) rules out avoidance in dimension $1407+S$, where $S\le 2^{(2W+999)V^2}$. Integer comparisons give
$$2^{2191}\le(2W+1000)V^2<2^{2192},$$
which proves the assertion.

## 3. A limitation independent of the centre geometry

Consider $J$ centres with $R\ge2$ distinct rows each from $A$ names. Assume that any two centres sharing a pair of row names give a nondegenerate rectangle, with the two occurrences of each row at distinct reserve points. Fix two ordered names. The map taking a centre containing them to its first named point is injective. Thus
$$JR(R-1)\le A(A-1)V.$$
Since $2\le R\le A$, we have $R^2(A-1)\le A^2(R-1)$ by factoring the difference as $(A-R)(AR-A-R)$. Hence $J(R/A)^4\le V$. This argument applies without the constant-weight assumption.

Keep the present four-row mass $M$ and eligibility target $\rho$ of [the two-type proof](TWO-TYPES.md#2-counting). Even dropping all additive losses and the three-row term, the present strict moment comparison requires
$$ (M/\rho)^4 < J(R/A)^4 \le V.$$
With $\rho=15807621369240/162259276829213363391578010288128$, this forces $V^2>2^{1915}$. Even granting $\rho=1$ gives $V^2>2^{1410}$. Consequently changing the regular incidence geometry alone cannot remove the tower in this budget test. The limitation concerns that test with the specified mass and complete $V^2$-bit tables. It is not a lower bound on $N^*$.

## 4. Verification scope

From the repository root run the following checks.

~~~sh
node projected-check.cjs
python3 projected-audit.py
lean -j 3 -s 65536 Projected.lean
~~~

[Lean 4.24.0](Projected.lean) checks the budget recurrence on the external list, numerical inequalities, incidence implication, conversion and the algebra of Section 3. See the [Lean log](projected-lean.log). The passage from the geometry to the list, extraction, probability arguments and finite SAT certificates remain outside the end-to-end Lean proof. The cover LRAT was rechecked ([log](projected-cover.log)). For its regeneration see [COVER.md](COVER.md#3-verification). The older row certificates are reused without a fresh full replay. See [TWO-TYPES.md](TWO-TYPES.md#3-verification) for dependencies and reproduction.
