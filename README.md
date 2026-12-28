# graham-cube-bound

**Eiki Suzuki** · [Research preprint](PAPER.md) · [Lean source](CrossClasses.lean)

The preprint gives a computer-assisted argument for $N^* < 2^{2^{33678}}$ in Graham's coplanar clique problem for arbitrary two-colourings of all edges on binary cube vertices.

## Scope

This is a preprint with **partial Lean formalization**. The numerical implications in Lean, the finite computations and the mathematical reduction in the paper have distinct verification requirements. Running Lean alone does not establish the stated theorem. See the [paper](PAPER.md) for the reduction and its assumptions. The finite checks use 14 CNFs and independent LRAT verification.

## Reproduction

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
