# graham-cube-bound

**Eiki Suzuki** · [Current supplement](LOGICAL.md) · [Lean checks](Logical.lean) · [Counting verifier](logical-audit.cjs) · [Reproduction archives](reproduction/)

The current computer-assisted bound is $N^* < 2^{2^{2189}}$ for arbitrary two-colourings of all unordered pairs of distinct vertices of the binary cube. The proof delays comparisons until the last differing logical block is complete and joins two overlapping restrictions of the colouring.

The proof has **partial Lean formalization**. The extraction and the argument joining the two restrictions are proved by hand. The finite obstructions use external certificates. See the [reproduction steps](LOGICAL.md#counts-and-verification), [Lean output](Logical.log) and [correction to earlier work](ERRATA.md).

## Previous supplement (2192)

[Restricting the reserve tables](PROJECTED.md) counts only projected pairs needed by candidate configurations. See [Lean checks](Projected.lean) and the [integer verifier](projected-check.cjs).

## Previous supplement (2193)

**Eiki Suzuki** · [2193 supplement](TWO-TYPES.md) · [Lean checks](TwoTypes.lean) · [Integer verifier](two-types.cjs) · [Reproduction archives](reproduction/)

The previous computer-assisted bound was $N^* < 2^{2^{2193}}$ for arbitrary two-colourings of the edges of the complete graph on binary cube vertices. A new three-row obstruction reduces the number of types requiring four rows from six to two. This preprint has **partial Lean formalization**. See [verification instructions and proof storage](TWO-TYPES.md#3-verification) and [correction](ERRATA.md).

## Previous supplement (2203)

**Eiki Suzuki** · [2203 supplement](COVER.md) · [Lean checks](Cover.lean) · [Integer verifier](cover.cjs) · [Reproduction archives](reproduction/)

The previous computer-assisted bound was $N^* < 2^{2^{2203}}$ for arbitrary two-colourings of the edges of the complete graph on binary cube vertices. A checked cover of 83 signed candidates improves the guaranteed density in the parallel-edge argument. The preprint has **partial Lean formalization**. See [verification instructions](COVER.md#3-verification) and [correction](ERRATA.md).

## Previous supplement (2206)

**Eiki Suzuki** · [2206 supplement](PARALLEL.md) · [Lean checks](Parallel.lean) · [Integer verifier](parallel.cjs) · [Reproduction archives](reproduction/)

The previous computer-assisted bound was $N^* < 2^{2^{2206}}$ for arbitrary two-colourings of the edges of the complete graph on binary cube vertices. Counting parallel edges gives a two-point estimate for selecting the central edge. It replaces the four-corner estimate used in the previous certificate. This preprint has **partial Lean formalization**. See [verification scope](PARALLEL.md#4-verification-and-limitations) and [correction](ERRATA.md).

Run `lean -j 3 -s 65536 Parallel.lean` with Lean 4.24.0 and `node parallel.cjs` with Node.js 24. The unchanged finite dependencies use the [earlier verification instructions](UPDATE.md#4-verification).

## Previous supplement (2318)

**Eiki Suzuki** · [2318 supplement](LAYER.md) · [Lean checks](Layer.lean) · [Integer comparison](limit.cjs) · [Reproduction archives](reproduction/)

This supplement gives $N^* < 2^{2^{2318}}$ for arbitrary two-colourings of the edges of the complete graph on binary cube vertices. A single constant-weight layer supports two systems of rows and columns. [Section 5](LAYER.md#5-how-far-does-this-certificate-go) determines the minimum integer exponent for the specified estimates. This preprint has **partial Lean formalization**. See [verification scope](LAYER.md#6-verification-scope) and [correction](ERRATA.md).

Run `lean -j 3 -s 65536 Layer.lean` with Lean 4.24.0 and `node limit.cjs` with Node.js 24. The unchanged finite dependencies use the [earlier verification instructions](UPDATE.md#4-verification).

## Previous supplement (2497)

**Eiki Suzuki** · [2497 supplement](BALANCED.md) · [Lean checks](Balanced.lean) · [Reproduction archives](reproduction/)

This supplement gives $N^* < 2^{2^{2497}}$. Choosing the global colour naming and five directions simultaneously increases the guaranteed eligible fraction ninefold. The extraction also uses fewer labels and smaller free grids. This is a preprint with partial Lean formalization. See [verification scope](BALANCED.md#checks) and [correction](ERRATA.md).

Run `lean -j 3 -s 65536 Balanced.lean` with Lean 4.24.0 for the 2497 Lean portion. Earlier versions and their checks follow.

## Previous supplement (2530)

**Eiki Suzuki** · [Updated preprint](UPDATE.md) · [Lean checks](Moment.lean) · [Reproduction archives](reproduction/)

The updated computer-assisted argument gives $N^* < 2^{2^{2530}}$ for arbitrary two-colourings of the edges on binary cube vertices. It uses paired extraction and a mixed moment estimate for shared horizontal colours. This is a preprint with **partial Lean formalization**. See the [verification scope](UPDATE.md#4-verification) and [correction](ERRATA.md).

To check the new numerical implications with Lean 4.24.0 run `lean -j 3 -s 65536 Moment.lean`. For the new enumeration, extract the three archives side by side and run `bash moment/replay.sh` inside graham-2530. The original proof and its verification instructions follow.

## Original version

**Eiki Suzuki** · [Research preprint](PAPER.md) · [Lean source](CrossClasses.lean)

The preprint gives a computer-assisted argument for $N^* < 2^{2^{33678}}$ in Graham's coplanar clique problem for arbitrary two-colourings of all edges on binary cube vertices.

### Original scope

This is a preprint with **partial Lean formalization**. The numerical implications in Lean, the finite computations and the mathematical reduction in the paper have distinct verification requirements. Running Lean alone does not establish the stated theorem. See the [paper](PAPER.md) for the reduction and its assumptions. The finite checks use 14 CNFs and independent LRAT verification.

### Original reproduction

Use a little-endian x86-64 Linux environment with Bash, GNU coreutils, tar, gzip, sed, grep, cmp, Node.js 20+, g++ with C++17 and Lean 4.24.0 (standard library, pinned by lean-toolchain). Put [CaDiCaL](https://github.com/arminbiere/cadical) 3.1.0 (reference revision `e4d9bd93af444c6575a908a24da2c4130cb2a1c7`) and [lrat-trim](https://github.com/arminbiere/lrat-trim) 0.2.1-rc3 on PATH. Overrides SOLVER, CHECKER, NODE, LEAN and CXX should be absolute executable paths.

From the repository root, check the Lean portion alone with

```bash
lean -j 4 -s 65536 CrossClasses.lean
```

To regenerate and check the proofs and run the counting and geometry programs, use

```bash
bash verify.sh
```

Allow substantial solver time and several GB of free space in TMPDIR. Intermediate files are removed on exit. The final success message is `Verification completed`. Review the program outputs against the paper.

The original compressed proof archive is not included in Git. If you already have that trusted archive, skip solving with

```bash
bash verify.sh /absolute/path/to/graham-certificates.tar
```

[SHA256SUMS](SHA256SUMS) covers the CNFs and the original compressed proofs. Regenerated proofs can differ in bytes and are checked against the CNFs by lrat-trim.
