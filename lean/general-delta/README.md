# A Strongly Polynomial Algorithm for Δ-Modular Integer Programming

Jonathan Bodine and Phillip Kerger

**[Theorem 1.1](PAPER.md#result-1.1)** is the main Lean challenge. For each
fixed pair of positive bounds Δ and g, one deterministic program solves
`max cᵀx` subject to `Ax ≤ b`, `x ∈ ℤⁿ` and an assigned label in a finite
abelian group. The integral matrix can have arbitrary rank. Its rank-order
minors have absolute value at most Δ, the group has order at most g,
the right-hand side is integral and the objective is rational.

The answer is an infeasibility report, an optimal point, or a feasible
point and an integral improving recession direction with label zero.
The operation bound is polynomial in the dimensions. The register bit
bound also accounts for the input width. The program has no oracle calls.

* [Standalone challenge](challenge-general-delta.lean) expands the promises,
  three outcomes and resource bounds. `challengeGeneralDelta_eq` is proved
  by reflexivity.
* [Named statement](GeneralDeltaChallenges/AstraMain.lean) defines
  `Astra.LabelledIP`. [Main proof](GeneralDeltaIP/AstraMain/Theorem.lean)
  proves it as `Astra.labelledIP`.
* [Numbered result index](PAPER.md) follows all 339 results in the
  507-page manuscript, including Theorems A, B and C and numbered claims
  inside proofs. Each row links the statement, proof and independent
  statement review. The [source inventory](paper/headings.tsv) records
  the section file, line, PDF page and hash of each TeX statement.
* [Proof notes](DIFFERENCES.md) describe differences in arguments,
  encodings and dependency order. The [verification guide](verification/README.md)
  explains the saved evidence and fresh kernel replay.

## Main results

| Paper result | Lean statement | Proof |
| --- | --- | --- |
| 1.1 · Labelled integer programming | [LabelledIP](GeneralDeltaChallenges/AstraMain.lean) | [labelledIP](GeneralDeltaIP/AstraMain/Theorem.lean) |
| 1.2 · Box problems | [BoxOptimization](GeneralDeltaChallenges/AstraBoxes.lean) | [boxOptimization](GeneralDeltaIP/AstraBoxes/Theorem.lean) |
| 1.3 · Spaces along a tree | [SpacesAlongTree](GeneralDeltaChallenges/AstraMeasure.lean) | [spacesAlongTree](GeneralDeltaIP/AstraTree/Measure.lean) |
| 1.4 · Least-modulus pricing | [BoxPricing](GeneralDeltaChallenges/AstraBoxes.lean) | [boxPricing](GeneralDeltaIP/AstraBoxes/Theorem.lean) |
| A · Distance to regularity | [NearRegular](GeneralDeltaChallenges/AstraRecovery.lean) | [nearRegular](GeneralDeltaIP/AstraApprox/Recovery.lean) |
| B · Approximation by TU blocks | [Approximation](GeneralDeltaChallenges/AstraApproximation.lean) | [approximation](GeneralDeltaIP/AstraApprox/Theorem.lean) |
| C · Signed box optimization | [SignedBox](GeneralDeltaChallenges/AstraSystems.lean) | [signedBox](GeneralDeltaIP/AstraSystems/Box.lean) |

The proof of Theorem 1.1 reduces to the already verified labelled box
solver. The project also checks the structural and algorithmic results
individually, including those outside the dependency closure of the
main proof. [The full-column-rank theorem](GeneralDeltaIP/Solution/Results.lean)
remains available for the unlabelled integral version in the abstract.

## Reading the Lean files

Public propositions live in [GeneralDeltaChallenges](GeneralDeltaChallenges/).
They import definitions from other statements, the earlier papers,
Mathlib and [two pinned Lean libraries](vendor/README.md) for the disk
arguments. The [audit](audit.py) rejects imports from the local proof
tree and checks the standalone challenge separately.

Implementations live in [GeneralDeltaIP](GeneralDeltaIP/). The `Astra`
modules contain the new statements and proofs. Reused results keep
their original names, including those under `Paper.S1` through `Paper.S7`.
Use the [paper index](PAPER.md) for the current numbering. The
[statement index](STATEMENTS.md) and [proof routes](ROUTES.md) also
cover auxiliary results and alternative proofs.

After building, the following checks the named result directly.

```lean
import GeneralDeltaIP.AstraMain.Theorem

open GroupOptimization.GeneralDeltaIP

example : Astra.LabelledIP := Astra.labelledIP

#print axioms Astra.labelledIP
```

The [umbrella](GeneralDeltaIP/All.lean) imports all local modules.
[challenge-results.lean](challenge-results.lean) prints each registered
proposition, the corresponding proof type and its axiom dependencies.
For each row of [results.tsv](results.tsv), the checker verifies that
the proof has exactly the named proposition as its type.

## Building

Use Git, Python 3.10 or newer, and the toolchain in
[lean-toolchain](lean-toolchain). Run these commands in this directory
with [trimodular](../trimodular/) beside it. The public repository
contains the earlier projects. In a research checkout the bootstrap
reads the pinned release of Papers I and II from Git.

```sh
python3 -B bootstrap.py
export LEAN_NUM_THREADS=1
lake exe cache get
lake build GeneralDeltaIP.All
lake env lean challenge-general-delta.lean
python3 -B audit.py --require-paper --verify
```

For the dependency variant used in the saved replay, work in a separate
copy. The bootstrap creates a new snapshot and refuses to overwrite an
existing one.

```sh
python3 -B bootstrap.py --low-memory
cd .lake/partitioned/general-delta
LEAN_NUM_THREADS=1 python3 -B audit.py --require-paper --replay
```

The [low-memory script](../trimodular/low_memory.py) partitions several
private finite checks in `SeymourDecomp.lean` and changes compilation
settings. The audit checks the pinned dependency sources before and
after verification. To check the archived reports without starting Lean,
run `python3 -B audit.py --require-paper --check-record` in the original
project directory.

## Maintaining the index

1. Keep statements and proofs in separate modules. Add each pair to
   [results.tsv](results.tsv) and map the manuscript number in
   [paper/](paper/). A supporting implication has its own `REDUCTION`
   entry and cannot satisfy the check for a direct proof.
2. Run `python3 -B audit.py --development --refresh` to update the
   imports. Pending reviews appear in
   `.lake/general-delta-audit/ReviewPending.tsv`.
3. Review changed declarations and their paper matches independently.
   The [declaration reviews](reviews/) use source file hashes. Each
   numbered review records the TeX hash and both Lean names.
4. Run `python3 -B audit.py --require-paper --refresh`, followed by
   `python3 -B audit.py --require-paper --record` in the chosen build copy.
   The [verification guide](verification/README.md) explains the
   source-edition checks.
