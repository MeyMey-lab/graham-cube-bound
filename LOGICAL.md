# Delaying comparisons until a logical direction is complete

**Eiki Suzuki** · Research supplement · Partial Lean formalization

For arbitrary two-colourings of the unordered pairs of distinct vertices of a binary cube, the least dimension forcing a monochromatic coplanar four-clique satisfies

$$N^*<2^{2^{2189}}.$$

This is an update to the [2192 argument](PROJECTED.md). It uses the [two-type proof and its finite inputs](https://github.com/MeyMey-lab/graham-cube-bound/blob/24b87ddcd72aae4c3373d02086574bc71addd289/TWO-TYPES.md). The change is confined to the external extraction. No directional assumption is imposed on the original colouring. 

## The interfaces that need to be preserved

Use the reserve layer of size $V=\binom{1407}{280}$, $D=V^2$, $Q=2^D$. The 116 physical bits, in increasing order, are grouped as
$$2,2,52,2,1,1,52,2,2.$$
As in PROJECTED.md, retain the horizontal interval rule for **all** pairs at each reserve point. Their total cost at any prefix is less than $2^{232}V<D$ bits. Keep the entire backward construction unchanged. Thus common leading bits can be discarded for all ordered reserve endpoints, and identical external endpoints have the common vertex table.

For each of the 83 signed exclusions use the lexicographically first witness as in PROJECTED.md. The four inner words are $a,b,c,a\oplus b\oplus c$, the two separated directions being $a\oplus b$ and $a\oplus c$. Insert the central pair into the first gap when $a\oplus b=1$, otherwise into the second gap. The unused gap has a common word. Use the same two-bit choices and orientations as in PROJECTED.md. This gives five consecutive logical blocks A,B,C,D',E with physical end positions
$$ (2,4,56,114,116)\quad\text{or}\quad(2,60,112,114,116).$$
Here D' denotes a logical axis. Padding bits common to both ends belong to the indicated block. In particular the four inner words split as the product of the two B choices and the two D' choices, since the masks are separated by the designated gap. C is the entire designated gap. Reversal of the logical order and complementation of colours preserve the interval property.

Only the two wings ABCD' and BCD'E are used. This is the no-simultaneous-outer-change property of the finite inputs in LAYER.md §1 and TWO-TYPES.md §1. Realize the first wing at the first chosen E endpoint and the second at the first chosen A endpoint. They intersect in the same BCD' slice. Comparisons of a pair changing A across the E bits are unnecessary. In more detail, use the first-wing value whenever A changes and E is common, irrespective of the common E value. Do the symmetric thing for E changes. For pairs changing neither, both restrictions give the actual same table by the inner comparisons below and backward independence. This defines consistent values for all representatives in the obstruction. Any rectangle used there has at least one outer axis constant, since varying both would include a pair differing on both. Its six values are simultaneously realized by fixing that constant axis at its first endpoint. Thus avoidance holds on the joined data. The same slices are used across all rows and columns. The horizontal rule already gives the actual horizontal values. This argument would not permit adding arbitrary rectangles using both outer changes.

## Forward invariant

For a particular possible final pair let $r$ be the physical end of its last differing **logical** block. Keep its entire ordered-reserve table independent of the common suffix from position $r+1$ to $j$ once $j\ge r$, for a fixed context beyond $j$. Stop at 114 if A changes and otherwise at 116. If E changes, backward independence already suffices. No claim is made about a common physical tail *within* the final differing logical block.

At $j=r$ the invariant has empty suffix. At the extension to $j+1$, take two positions where all earlier invariants hold. For each continuing pair the earlier invariant permits zeroing the common suffix already processed (zero means the first selected word). Backward independence permits zeroing the common leading bits. The resulting prefix table is a single label component. Agreement at the two positions proves the enlarged invariant. Newly completed pairs need no comparison at this step. Untouched later bits are fixed in this induction, so the same argument applies to the first E slice when the A comparisons stop. For the horizontal labels use the full physical interval induction throughout. This gives exactly the logical common-end deletions used by the two wings. In particular, no intermediate projection of a pair with a still unfinished difference must be matched.

## Counts and verification

For each $j=1,\ldots,115$ include the one horizontal unit and the distinct continuing normalized tables. The programs store whole gaps symbolically. A common gap in the retained interval contributes $G=2^{52}$ choices, a changing gap contributes $G(G-1)$ ordered choices, and a deleted gap contributes one. Inside the first changed gap leading common bits may be retained, which only overcounts. Swapping endpoints transposes the table. When ordinary endpoints agree and the only change is in a gap, halve the ordered count. Otherwise use one order of the ordinary endpoints. It is harmless to retain duplicate labels in different symbolic classes.

The forward selection lemma of LAYER.md §4 uses only the number of components at each extension. With $e_1=3$, $e_{j+1}=2+h_j+2e_j$ the new budget is
$$ W=10+\sum_{j=1}^{115}(1+h_j+e_j)=7245394367067951431785485260862116283318330435043080.$$
The same backward estimate gives $S\le 2^{(2W+999)V^2}$. The incidence contradiction of TWO-TYPES.md is unchanged, including the same guaranteed eligible fraction, since all horizontal tests are available and the final logical tables work for every candidate before selection. Thus avoidance fails in dimension $1407+S$. The check $(2W+1000)V^2<2^{2189}$ gives the stated bound.

For a separate conservative check retaining comparisons across E even for A-changing pairs, False.json gives $W=29422220211927070615700681832585678304691489161084788$ and exponent 2191. True.json is the joined-wing calculation.

Run in this directory with Python 3, Node.js 24 and Lean 4.24.0.

~~~sh
python3 logical.py
node logical-audit.cjs
lean -s 65536 Logical.lean
~~~

The Python enumeration uses masks, the Node enumeration uses strings with a symbol for each gap. Both start from local.cnf. Logical.lean verifies the recurrence on the supplied list, arithmetic, parts of the incidence proof and the final conversion. The link from geometry to the list, the wing argument and probabilistic extraction are hand proofs. The older finite certificates are dependencies of this supplement and were not replayed in this update. For the previous checks, follow [PROJECTED.md](PROJECTED.md#4-verification-scope) and [TWO-TYPES.md](TWO-TYPES.md#3-verification).
