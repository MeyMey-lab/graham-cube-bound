# Graham's cube problem

**Eiki Suzuki** · Computer-assisted preprint

The [paper](PAPER.md) gives the bound $N^* < 2^{2^{2189}}$ for a monochromatic coplanar four-clique in every two-colouring of the complete graph on the binary cube.

## Reproduce the result

On Linux install Git, Bash, GNU coreutils, Python 3.10 or later, Node.js 24, Lean 4.24.0 and lrat-trim 0.2.1-rc3. Use LF line endings. Record the commit so another reader can repeat your checks.

```bash
git clone https://github.com/MeyMey-lab/graham-cube-bound.git
cd graham-cube-bound
git rev-parse HEAD
bash check.sh inputs
```

| Stage | What to check |
| --- | --- |
| `bash check.sh` | Four Lean files, the 83-candidate cover and its LRAT proof, 115 budgets, counts, arithmetic and three archive digests. Look for `s VERIFIED` and `PASS quick checks`. |
| `bash check.sh inputs` | Also rebuild the 27 join and preprocessing inputs. Look for `Frame split, norms, and 27 input hashes: PASS` and exit code zero. |
| [Complete replay guide](REPLAY.md) | Regenerate and independently check the large proofs for these 27 inputs and the other finite exclusions, and compare counting tables. Additional software, time and disk space are required. |

## What remains for a referee

The proof combines a mathematical argument, SAT certificates and **partial Lean formalization**. Read [Sections 3–7](PAPER.md) alongside the programs. In particular, check that the extracted configurations meet the assumptions of the finite tests and the incidence theorem. The large proofs are regenerated locally. The published logs alone cannot establish UNSAT.

Start with [FinalBound.lean](FinalBound.lean) and search for `boundFromIncidence`. Its two hypotheses are explicit. The other files are [Boxes](Boxes.lean), [Forward](Forward.lean) and [WingGlue](WingGlue.lean). The [reproduction archives](reproduction) retain their original internal names to keep the checksums stable. The current statement and proof are collected in one paper.
