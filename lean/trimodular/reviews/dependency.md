# Independent review of the Paper II memory partition

PK-agent:dependency-review. I compared the pinned source with the bytes
returned by [partition](../low_memory.py) in memory. The ten edited proofs
are private. Every public theorem, existing computational definition and
certificate table survives byte for byte. One private theorem spells its
binder differently.

## Inputs and comparison

[papers.py](../papers.py) checked 2,758 files in the local release against
the Git pin. Recomputing its tree gave
`1a7cf50dbcd7c3c29ae3bdec5c1bc6264f57c1c1`. The file under review was
`GroupOptimization/Matroid/SeymourDecomp.lean`.

| Version | Lines | SHA-256 |
| --- | ---: | --- |
| Pinned | 7,369 | `1c76dabdc0ff651096f0d4795f57d2a4360b509b9b0d030bb8f2c3ec49b0b551` |
| Partitioned | 11,323 | `0704a4cd0e634845f11cd115427ea61a69a991f0df73ac72004a15305006fd3c` |

I inventoried top-level declarations in order, including the two
`@[simp]` theorems and the noncomputable abbreviation. The original has
234 theorems (14 public), 135 definitions, 13 abbreviations, 20 instances,
10 structures and two inductives. I removed the 598 new private declarations
and their local option pairs where present, checked the original declaration
sequence, and compared the remaining lines. Reversing the ten edits below
recovered the complete original UTF-8 file byte for byte. This also checks
all imports, namespace and section boundaries, variables, attributes,
instances and table entries, including `terminalRoots` and `terminalRows0`.
All 14 public theorem names, headers and proof bodies in
`GroupOptimization.Decomposition`, including `main`, are unchanged.

## Edited private proofs

Line numbers refer to the pin. Counts include new source declarations only.

| Original theorem | Partition | Added helpers |
| --- | --- | ---: |
| `five_coextension_cases` (307) | Its local `checked` proof calls `splitFiveTables` over 8 × 8 cases. | 10 |
| `bases_certified` (2550) | 32 blocks of 32 cases | 33 |
| `records_valid`, `single_cover`, `chart_choices`, `triple_cover`, `charts_valid` (3418, 3450, 3456, 3463, 3546) | Ten values of `w` per theorem | 50 |
| `root_table` (5721) | Both Boolean values and 17 indices | 34 |
| `twin_table` (5728) | 15 indices | 15 |
| `terminal_table` (7225) | 64 roots, one continuation abbreviation and 17 × 23 further cases | 456 |

The 598 helpers comprise 595 private theorems, two private index definitions
and the private abbreviation `terminalContinuation`. For the two square
partitions, quotient and remainder by the block size reconstruct each
original index. The proof of the index equality uses `omega`. For the
terminal partition I independently compared the generated case names with
the 64 original root words. Exactly the 17 words below `2^320` have all
23 continuation cases, matching the second branch of `TerminalFirst`.
The other 47 roots use direct kernel decisions. The split proofs use
`decide +kernel` and explicit case assembly. No external answer or new
axiom supplies a case.

Nine edited theorem headers are literally unchanged. At line 2550,
`bases_certified : ∀ k : Fin 1024, basesCertifies k = true` becomes
`bases_certified (k : Fin 1024) : basesCertifies k = true`. Both express
the same explicit dependent function type. Its local recursion and heartbeat
limits rise from 16,000 and 10,000,000 to 32,000 and 64,000,000. Additional
limits are scoped to individual helpers with `in`. Outside this module,
`copy_snapshot` adds `-DElab.async=false` and `-M10240` to the copied
GroupOptimization library's weak Lean arguments and records the variant.

## Why the dependency matters

**Update after the review.** The [current main theorem](../TrimodularIP/Main.lean#L30)
uses [`SingleCall.composeCramer`](../TrimodularIP/SingleCall/Cramer.lean)
with `UnitBox.paddedTests` directly. `UnitBox.binarySolver` remains the
standalone unit-box result. The original path below describes an earlier
version. Its dependency through `paddedTests` and Paper II remains relevant.

[Main](../TrimodularIP/Main.lean#L22) uses `UnitBox.binarySolver`, which
uses [paddedTests](../TrimodularIP/SearchCode/Adaptive.lean#L11) and
`fractionalTrials`. One dependency path through the label optimization
proof reaches [optimizeBinary](../TrimodularIP/SearchCode/Labels.lean#L36),
[optimizeAct](../TrimodularIP/Timing/Solve.lean#L44) and
[smallOrders](../TrimodularIP/Timing/SmallOrders.lean#L38). The latter
invokes Paper II's `inequalitiesAndCoordinateBounds`. In the pinned
`GroupOptimization/GroupConstrainedIP` sources, see
`InequalitiesAndCoordinateBounds.lean` line 409 for `tuOptimization`,
`TotalUnimodularity.lean` line 837 for `signedDecomposition` and
`SignedDecomposition.lean` lines 4354 and 4190 for the use of
`Decomposition.main.1`. In the pinned Seymour file, `main` uses
`MinimalMixed.large_exception` at line 7364, and that proof uses
`terminal_table` at line 7350. Narrowing imports alone cannot remove this
proof dependency.

This is a source comparison. The dependency path is consistent with the
earlier declaration graph available during the review. I did not rebuild Lean or
regenerate the graph for this review. Textual equality does not compare
elaborated environments, compiler-generated declarations or proof terms.
A successful kernel check of the partitioned variant checks that variant.
It does not certify a build of the unmodified release.
