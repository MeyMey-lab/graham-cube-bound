# Finding the central edge by counting parallel pairs

**Eiki Suzuki** · Computer-assisted research preprint · Partial Lean formalization

Let $N^*$ be the least dimension forcing a monochromatic coplanar four-clique in every two-colouring of all unordered pairs of distinct vertices of the binary cube. Write $E(t)=2^t$.

**Theorem.** $N^* < E(E(2206))$.

The [previous certificate](LAYER.md) required four successful gap settings with equal horizontal records on a rectangle. Only the two endpoints of a suitable edge are needed for the subsequent argument. Here the cost of failing to find the desired colour on one pair is measured by how many neighbours of that colour its endpoints must have. This replaces the four-corner estimate in Section 2 of that certificate. The finite obstructions and the two centre layers are reused. The [earlier optimality statement](LAYER.md#5-how-far-does-this-certificate-go) applies to the former density estimate.

## 1. A two-point estimate with labels

Consider a finite uniform choice of trials. Each trial has an avoiding red/blue colouring of the edges of $Q_g$, a subset of marked vertices, and a label from at most $m$ possibilities on each marked vertex. Different trials may use different colourings, marked subsets and labels. Write $N=2^g$ and let $s$ be the mean marked fraction. A success is a blue edge with both endpoints marked and carrying the same label.

Fix a set of $X\ge2$ distinct masks in $Q_g$, the same for every trial. Use the following sum, including the diagonal for convenience,
$$F=\sum_{a,b}2^{|a\oplus b|}.$$
Here $|\cdot|$ is Hamming weight. Define two success probabilities, each averaged over the trials.

* $p$ uses two independent uniform words. Equal words fail.
* $q$ uses a uniform centre $z$ and a uniform ordered pair of distinct masks $a,b$, giving the words $z\oplus a,z\oplus b$.

**Lemma.** With $v_+=\max(v,0)$,
$$
(224Xs-248m)_+^2
\le 10000\, X(s+2Np)\left(\frac{mF}{N}+X^2q\right). \tag{1}
$$

**Proof.** In each trial let $d_x$ be the number of successful neighbours of $x$, zero at unmarked vertices. Give an ordered pair of distinct marked vertices of the same label weight
$$w(x,y)=\frac{1}{1+d_x+d_y}.$$
Both colours are included. Let $W_z$ be the total weight of such ordered pairs among the $X$ words at centre $z$.

Fix distinct masks $a,b$, a label, and the bits of $z$ on the support of $a\oplus b$. Take the $t$ centres giving red pairs with this label at both ends. Distinct centres give disjoint parallel pairs. Indeed their difference is nonempty and disjoint from the mask difference. Any two of the pairs are opposite sides of a rectangle. Since both are red, some cross edge between their endpoints must be blue. All four vertices have the same label. For one fixed pair the $t-1$ other pairs have disjoint vertex sets, so these witnesses give at least $t-1$ distinct incidences at its two endpoints. Consequently $1+d_x+d_y\ge t$ and the total weight in this class is at most one, also for the empty class.

There are $2^{|a\oplus b|}$ settings of the fixed bits. Sum over labels and masks and divide by $N$. The blue contribution is at most the unweighted success count. Hence
$$\mathbb E W_z\le mF/N+X^2q. \tag{2}$$

For the other direction, group the translated words at each centre by marked label. Pad with empty groups to $m$. In a group of size $u$ write $D=u+2\sum_x d_x$ and let $W'$ denote the group weight. For $u\ge2$ the sum of the denominators over ordered distinct pairs is $(u-1)D$. Cauchy–Schwarz yields
$$D W'\ge u^2(u-1).$$
For every nonnegative integer $u$,
$$(224u-248)_+^2\le 10000\,u^2(u-1)_+.$$
This follows directly for $u=0,\ldots,6$ and from $224^2\le 10000(u-1)$ thereafter. Thus $(224u-248)_+\le100\sqrt{D W'}$ even for empty and singleton groups.

Sum over all groups and apply Cauchy–Schwarz over the groups, centres and trials together. Normalize the sums by the number of centres and trials. The mean sum of $u$ is $Xs$ since translation by any mask is a bijection. The mean sum of $D$ is $X(s+2Np)$ because the mean degree of a uniform vertex is $Np$. The weights sum to $W_z$. We obtain
$$(224Xs-248m)_+^2\le10000\,X(s+2Np)\mathbb E W_z.$$
Combining this with (2) proves (1). In particular the choice between the two sampling rules can be made **after averaging**. No knowledge of the marks is needed to sample an edge. $\square$

### A bound independent of the particular finite obstruction

For example, take an integer $l\ge5$, assume $s>0$ and $m/s\le 2^{16l}$, and let $g=40l+2$. Use $X=4\cdot2^{16l}$ distinct masks of weight $4l$. There are enough by choosing four bits in each of $l$ disjoint blocks of length 40, since $\binom{40}4^l\ge 4\cdot 2^{16l}$. Then
$$\max(p,q)>\frac{s}{2N}.$$
Indeed $F\le X^2 2^{8l}$, $Xs\ge4m$, and $Xm2^{8l}/N\le s$. If both probabilities were at most $s/(2N)$, dividing (1) by $X^2s^2$ would give $162^2\le20000(1+X/(2N))$, which is false. The same conclusion applies on a larger cube by including a uniform choice of a subcube of this dimension among the trials. The sampling distributions then use the selected subcube. This does not give a constant lower bound under uniform sampling of all rectangles.

## 2. Application to the two gaps

Use [the inputs of the layer argument](LAYER.md#1-inputs-to-the-argument), with gaps of length $g=52$. The external blocks have lengths $2,2,g,2,1,1,g,2,2$. Assume avoidance. After the common choice of five directions and colour naming at least $36/(2\cdot4^5)$ of the reserve points remain, as in [the simultaneous choice](BALANCED.md).

For each retained point and joint setting of the two gaps, assign the first successful signed candidate in a fixed order among the 88 covering candidates. Each candidate has one designated gap. A trial consists of a uniform retained point, a uniform candidate and a uniform setting of the unused gap. Mark a word of the designated gap exactly when this candidate was assigned at the resulting joint setting. For every fixed retained point exactly one candidate is assigned per joint setting. Thus $s=1/88$, even when different candidates use different gaps.

Within one trial the labels are the horizontal records on ABD and BDE, at most $m=11592$ by graham-6548/Outer.md. Blue is the desired normalized colour 1. The colouring on the gap is taken with the other coordinates fixed, using the candidate's normalization. Its edges are horizontal and independent of the common external bits outside the gap by the interval rule. A blue pair carrying the same marked label supplies the central direction C and the extra horizontal deletion used in the finite obstruction. No equality is imposed on cross colours by this step.

Use every mask of weight at most five. Then
$$X=2893164,\qquad N=2^{52},\qquad F=5273810097681516.$$
One way to count $F$ is to fix the two weights $i,j$ and the intersection size $h$. The summand is
$$\binom gi\binom ih\binom{g-i}{j-h}2^{i+j-2h}.$$
Another way fixes the support of the difference and counts ones of the first word on and off that support. The two computations agree.

Let $z_0=351493978839$ and $D_0=2^{96}$. We have $224X>248\cdot88m$ and
$$
880000X(D_0+176Nz_0)(mFD_0+NX^2z_0)
< (224X-248\cdot88m)^2 N D_0^2.
$$
By (1) this excludes $p,q\le z_0/D_0$ simultaneously. Take the better sampling rule for the aggregate distribution. By averaging, a **single** candidate, unused background and edge work on more than this fraction of the retained points. The order used for assigning marks only restricted the points counted. The selected data are common to all points finally used. The guaranteed eligible fraction among all reserve points is at least
$$\rho=\frac{a}{d}=\frac{36 z_0}{2\cdot4^5 D_0}.$$
This is more than 3535 times the lower bound used in the 2318 certificate. No additional division by six is needed since the selected edge already has the desired colour.

## 3. Incidence contradiction and conversion

Here $q$ denotes the weight of a reserve word, replacing the probability notation of Section 1. Use the [two centre layers](LAYER.md#3-two-different-centre-layers-for-one-set-of-points) with
$$n=1506,\quad q=269,\quad b=15,\quad c=21.$$
Use the same $H,M,C,P$ as in [Section 1 of the preceding paper](LAYER.md#1-inputs-to-the-argument), including its unit padding for $M$. The six four-row types remain in the four-row group. Put
$$
V=\binom nq,\quad J=\binom n{q-b},\quad R=\binom{n-q+b}b,\quad A=\binom nb,\quad K=\lfloor J^{1/4}\rfloor,
$$
$$
U=\binom n{q-c},\quad T=\binom{n-q+c}c,\quad B=\binom nc.
$$
A fixed reserve point is counted $\binom qb$ or $\binom qc$ times in the respective layers. The proof of the layer collision lemma is unchanged. In the four-row group it bounds the eligible proportion by $(3KH+AM)/(KR)$. In the three-row group the bound is $C(2U+(BP)^3)/(UT)$. The sum must be at least $\rho$, but direct integer comparison gives
$$d[TU J(3KH+AM)+JR K C(2U+(BP)^3)]<KJRUTa.$$

For [the external extraction](LAYER.md#4-external-extraction-and-cost), use $k=12+2g=116$ and the same recurrence for $W$. The pair restrictions are unchanged. The new method still varies only one gap in any selected central edge. The backward list and forward pair arguments give an external dimension $S\le 2^{(2W+999)V^2}$. The two numerical checks are
$$W=91341903664331647995612229806436655550381927132532173,\qquad
(2W+1000)V^2<2^{2206}.$$
Consequently $N^*\le1506+S<E(E(2206))$.

## 4. Verification and limitations

Run `lean -j 3 -s 65536 Parallel.lean` with Lean 4.24.0 and `node parallel.cjs` with Node.js 24. See [Lean source](Parallel.lean), [Lean log](parallel-lean.log), [integer verifier](parallel.cjs) and [integer log](parallel.log).

The Lean file checks the disjoint-direction geometry, the parallel weight bound given the degree cover, the integer group estimate, its summation and the numerical inequalities and conversion. In the group calculation choose a common positive integer $L$ divisible by all denominators and replace each reciprocal by $L^2$ times that reciprocal. The lemmas `parallelCap`, `localCharge` and `charge` operate on these integer quantities. The verifier computes the mask sum independently by difference support, and repeats the numerical comparisons using integers.

The argument from general colourings to the finite sum hypotheses, the degree cover, the averaging and the earlier geometric and computer-assisted inputs still include hand proofs or external verification. There is no claim of an end-to-end Lean proof or of optimality for (1). Follow [the previous reproduction instructions](LAYER.md#6-verification-scope) and [the finite-input instructions](UPDATE.md#4-verification). For the new constant comparison substitute Parallel.lean for Moment.lean in a fresh copy of graham-2530/moment and run `node check.cjs`. The comparison was repeated using the same tables. No additional SAT result, including any ongoing three-row search, is used.
