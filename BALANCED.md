# Simultaneous colour choice and a smaller extraction budget

**Eiki Suzuki** · Computer-assisted research supplement · Partial Lean formalization

For the two-colour coplanar clique problem on the binary cube, the resulting bound is
$$N^* < 2^{2^{2497}}.$$
This note replaces the extraction and numerical parameters in the [2530 supplement](UPDATE.md). The mixed moment argument, the SAT inputs actually used, and the six type bounds remain unchanged. This is a preprint.

## Choosing both colour names at once

Use 142 free external axes in consecutive blocks of lengths
$$2,\ 2,\ 65,\ 2,\ 1,\ 1,\ 65,\ 2,\ 2.$$
The gaps are the two blocks of length 65. Each of the five blocks of length two supplies one of four edges: one representative of each parallel class of sides, and both diagonals. For each reserve point the interval rule makes opposite sides agree and makes the four colours independent of the settings outside that block. Since the square is not monochromatic, each colour occurs between once and three times among the four choices.

The five prescribed colours in order are $0,0,1,1,1$. At a fixed reserve point let $a_i$ count the choices meeting prescription $i$ in the original colour naming. Counting tuples for **both** possible global namings gives
$$\prod_{i=1}^5 a_i+\prod_{i=1}^5(4-a_i)\ge 36.$$
Indeed the expression is affine separately in each input, so its minimum on $[1,3]^5$ is attained at a corner. There it is $3^t+3^{5-t}$, minimized at 2 or 3 entries equal to three.

Sum the inequality over reserve points, then average over the $2\cdot4^5$ choices of naming and edge tuple. Some **single** naming and tuple work for at least $36/(2\cdot4^5)$ of all points. The naming is fixed before selecting the inner candidate. Restriction to two words in each block preserves rectangles and the interval rule. This gives the same outer colours and inner pattern 01**1 as before. The former guarantee was $1/(2\cdot4^4)$, a factor of nine smaller.

As in [paired extraction](Paired.md), the final central direction costs a further factor of four. With $X=2^{23},Y=2^{42},m=11592,u=X-88m,v=m88^2(X-1)$ the new eligible fraction is at least
$$\frac{a}{d}=\frac{9u(Yu-mv)}{2\cdot4^5 m v^2(Y-1)}.$$

## Counting records after erasing common ends

For a successful prefix of $j=b+x+y$ axes, use the two covers of the retained ordered external pairs: the first gap is fixed across the two endpoints, or the second gap is fixed. We allow overlap. Counting the two covers and dividing by two gives
$$h_0=2^{2b+x+y-1}(2^x+2^y).$$
Only distinct pairs require labels, and reversing the pair transposes the label. On each cover the bit pairs are independently uniform, either over all four values or over 00 and 11 for a fixed position.

Normalize common prefixes and suffixes of the two words to zero. These representatives remain in their covers. The interval rule on the successful prefix ensures that the normalized labels suffice. For the first two positions, the common leading bits must be zero. With two unrestricted positions the passing probability is $1/2+(1/4)(3/4)=11/16$. If the first position is fixed the probability is at most $1/2$. If only the second is fixed it is $1/2+(1/4)(1/2)=5/8$. The same bound holds at the other end. For $j\ge4$ these two tests involve disjoint positions, hence are independent within each cover. Discard equal pairs before applying the division by two. Use $h=h_0$ for $j<4$ and $h=\lfloor121h_0/256\rfloor$ otherwise.

## Grid sizes and incidence

Write $L=126+1012=1138$, $M_0=2^{2L}$ and $Q=2^{M_0}$. In the [original extraction](PAPER.md) all steps here are free, so after the initial grid only a pair of distinct grid points is needed. Start at $e_1=3$. For a success probability at least $D^{-1}=Q^{-e_j}$ and at most $m'=Q^h$ records, take
$$a_{j+1}=\left\lceil(1+h+e_j)/2\right\rceil,\quad n=Q^{a_{j+1}},\quad e_{j+1}=2+h+2e_j.$$
Indeed $P=n^2\ge2m'D$. If the marked fraction is $s$, the probability of a matching marked pair is at least $(Ps^2/m'-s)/(P-1)$. Convexity and monotonicity at and above the mean lower bound give at least $1/(2m'D^2)$ on average. The previously proved backward budget applies without change. The gaps are added at $4\le j<69$ and $73\le j<138$. With $W=10+\sum_{i=2}^{142}a_i$ one obtains $6W+1<2^{221}$.

Use the constants $H,M,C,P$ of [the mixed moment estimate](UPDATE.md#3-incidence-contradiction), where $P$ now denotes the three-row alphabet bound. With $R=2^{126},J=2^{1012},K=2^{253}$ we have $K^4=J$ and
$$d[J(3KH+RM)+KC(2J+R^3P^3)]<KJR a.$$
This contradicts the required incidence inequality. The exponent is $2L+221=2497$.

## Checks

[Balanced.lean](Balanced.lean) checks the five-block inequality on the finite domain, the grid exponent inequality, the incidence argument from packing and density hypotheses, and the numerical budget conversion. Run `lean -j 3 -s 65536 Balanced.lean` with Lean 4.24.0. See the [log](balanced.log). The norm table and earlier finite obstructions use the [2530 reproduction instructions](UPDATE.md#4-verification). To check the connection to the same table, in a fresh copy of the extracted graham-2530/moment directory substitute Balanced.lean for Moment.lean and run `node check.cjs`. These checks were performed for this update. No new solver result is required. The geometric extraction, analytic inequalities and connections to finite computations still include hand proofs and external checks.
