# Paired extraction and a mixed moment bound for Graham's cube problem

**Eiki Suzuki** · Research supplement · Computer-assisted preprint, partial Lean formalization

For arbitrary two-colourings of every edge on the vertices of a binary cube, write $N^*$ for the least dimension forcing four distinct coplanar vertices whose six edges have the same colour. The bound obtained here is

$$N^* < 2^{2^{2530}}.$$

This supplements the [original paper](PAPER.md). The argument uses the earlier finite obstructions described below. It does not assume a decision on the four remaining exploratory three-row instances. The geometric argument and the external computations have not been integrated into an end-to-end Lean proof.

## 1. Extracting prescribed directions

Use the ordered extraction of §2 of the original paper, with the sparse endpoint restriction of graham-6548/Sparse.md. Take $R=2^{129}$ rows and $J=2^{1025}$ columns in the reserve. Partition the 141 external axes in order into blocks of lengths
$$1,2,65,2,1,1,65,2,2.$$
The two 65-axis blocks are gaps. Keep only endpoint pairs differing in at most one gap. This restriction survives deletion of a suffix and changes of a common prefix. With $b$ ordinary bits and $x,y$ gap bits already chosen, at most
$$h=2^{2b+x+y-1}(2^x+2^y-1)$$
unordered distinct endpoint pairs are needed. This follows by counting ordered pairs including equality, dividing by two and using transposition. The equal-endpoint record is already common. All forward steps after the first are free of colour prescriptions, so use $e_1=3$, $a_{j+1}=2+2h+2e_j$, $e_{j+1}=2+h+2e_j$. The first gap is added at $3\le j<68$, the second at $72\le j<137$. For $W=10+\sum a_i$ over steps 2 through 141, the backward budget satisfies $6W+1<2^{222}$.

Call the majority colour at the first axis 0, and retain its reserve points. In each two-axis block the two pairs of opposite sides have equal colours by the interval rule. One representative from each pair and both diagonals see both colours. Choose one common direction for the current set of reserve points, retaining at least a quarter for each prescription. In order these prescriptions are 0,1,1,1. Each choice uses two distinct words, so every physical coordinate is constant, a new bit or its complement. The interval rule and the rectangle geometry survive restriction. The two free singleton blocks give the stars in the inner pattern 01**1, with outer colours 0 and 1.

Use the 88 signed candidates of graham-6548/check_free.cjs. Inside the selected gap use the first 23 and last 42 coordinates for the two grid factors. After matching the candidate and horizontal record at four corners, opposite sides again agree in colour because their common bits in the other factor lie outside the interval. Thus four choices also suffice for the desired central direction. This applies to its horizontal colour only. With $X=2^{23},Y=2^{42},m=11592,u=X-88m,v=m88^2(X-1)$, the two convexity steps of the sparse extraction give eligible fraction at least
$$a/d=\frac{u(Yu-mv)}{2\cdot4^5m v^2(Y-1)}.$$
See [the paired extraction](Paired.md) and the archived Outer.md for the local alphabet bound.

## 2. The cost of a horizontal frame

Apply the four-row obstruction in Base.md of the new archive. For 30 of the 36 nonempty horizontal types, three rows already suffice by three/Result.md §1. These use the six preprocessing cases and eighteen joined cases listed in three/subset.txt. For the remaining six types use four rows. If $a_h$ counts possible pair records in frame $h$, the four-row contribution depends on $\sum_h a_h^{3/2}$. We bound the norm at $p=3/2$ directly.

Fix a central BCD state. For one wing, label the four middle words in binary order. At each word $w$ let $Z_w$ be the two outer diagonal labels. Their horizontal bits have pattern $(S,T,S,T)$ on the left and $(S,S,T,T)$ on the right, because a common C is erased for horizontal colours only. For a pair of words $e=ww'$ let $f_e(u)$ count completions of its private four three-direction labels with horizontal bits $u$, conditional on the two incident $Z$ labels and the fixed triples. The order of the labels is given in the [detailed argument](Moment.md).

On the left, pairs 01 and 23 share the same horizontal four bits. On the right, pairs 02 and 13 do. For these two factors Cauchy–Schwarz gives $\|f_e f_{e'}\|_{3/2}\le\|f_e\|_3\|f_{e'}\|_3$. For each remaining private factor take its ordinary $3/2$ norm. Apply the triangle inequality over the hidden crossing colours of the four $Z$ variables. Each variable occurs in three factors, so successive Hölder inequalities give a product of the following bounds, rounded upwards:
$$B_e^3=\sum_{Z_w,Z_{w'}}\sum_u f_e(u)^3,\qquad
F_e^3=\sum_{Z_w,Z_{w'}}\left(\sum_u f_e(u)^{3/2}\right)^2.$$
Use $B$ for the shared pair and $F$ for the other four factors. Sums with disjoint horizontal labels combine by the $p$ norm. Hidden states combine by the triangle inequality. With central state fixed, dropping constraints between the wings gives a tensor product and its norm is multiplicative.

The two diagonal factors 03 and 12 each satisfy $64F_{ij}\le P_i Q_j$ after integer rounding, as detailed in Moment.md. Thus a wing divides by **4096 exactly once**. The second implementation uses two successive ceiling divisions by 64. The earlier working estimates 2450 and 2266 are withdrawn because they divided by an extra factor of 4096 per wing. See [correction](ERRATA.md).

## 3. Incidence contradiction

The norm bounds $T_v$ are 154554225747658512544102747268448256 for each of types 61 and 203, and 112907034333485429994430770918195200 for each of 45, 57, 75 and 139. Set $B_h=\max(1,\lceil a_h^{3/2}\rceil)$. Padding the frame lists with empty frames gives
$$\sum B_h\le M=H+\sum_v\lceil\sqrt{T_v^3}\rceil,$$
where $H=52646479370912$ is the four-row frame bound. The other frame bound is $C=220584384300616$ and the three-row alphabet bound is $P=5253118318314906563827813575338$.

Put $K=\lfloor1189207\cdot2^{256}/10^6\rfloor$, so $K^4\le J$. For the column sizes $s_c$ in a four-row frame, packing gives $\sum_c(s_c)_4\le R^4 B_h^4$. Using $(s-3)_+^4\le(s)_4$ and the fourth-power mean bounds $K\sum s_c$ by $J(3K+RB_h)$. In a three-row frame use $s\le2+(s)_3$ to bound $\sum s_c$ by $2J+R^3P^3$. Summing would require
$$KJR a\le d[J(3KH+RM)+KC(2J+R^3P^3)].$$
The reverse strict inequality holds by integer arithmetic. The reserve length is $L=1154$, and $2L+222=2530$.

## 4. Verification

[Moment.lean](Moment.lean) checks the integer implications, including the scale factor, a discrete Cauchy–Schwarz lemma, the incidence contradiction and the extraction budget conversion. The analytic estimates, geometric extraction, SAT reductions and correctness of the finite tables require separate checks. The two counting implementations share code. Their agreement is a consistency check.

Extract all three ZIPs in [reproduction](reproduction/) side by side. Use the original Linux toolchain in the [README](README.md) plus Boost.Multiprecision and an AVX2-capable machine. In graham-2530 run `bash moment/replay.sh` for the new counting tables, constant checks and Lean. This stage was rerun for this version. See [log](replay.log).

Earlier dependencies are separate. Start with the original paper and its scripts, then follow graham-6548/README.md including the r1 check and verify_integrated.sh --six for otherterms.txt. For the sector reduction see graham-public-sector/Sector.md. Its optional rebuild.sh regenerates the local exclusions and all eleven reduced proofs in a fresh directory, including the two that can instead be verified through the joint reduction. The ZIP omits LRAT archives. Finally follow graham-2530/Base.md and three/Result.md §4 to regenerate or replay the four-row and selected three-row proofs. Use explicit absolute tool and proof paths. Full regeneration may require substantial time and disk space. These earlier searches were not all rerun for this update.
