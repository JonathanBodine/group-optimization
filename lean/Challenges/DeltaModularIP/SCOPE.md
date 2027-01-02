# A Strongly Polynomial Algorithm for Δ-Modular Integer Programming

## Main statements and proof status

[STATEMENTS.md](STATEMENTS.md) lists all 490 configured results and links to their
library proofs.
It also identifies the 12 definitions and eight displays without separate proof
obligations. Section 19 contains only open questions and is outside the map.

Each row below links to a statement, its comparator configuration and the corresponding
library file. All six declarations are in `GroupOptimization.DeltaModularIP`.
A challenge has a `sorry` proof by design. The status column refers to the library.

| Paper | Challenge and configuration | Library declaration | Status |
|---|---|---|---|
| Theorem 1.1, Δ-modular integer programming | [Lean](DeltaModularIntegerProgramming.lean) · [JSON](DeltaModularIntegerProgramming.json) | [deltaModularIntegerProgramming](../../GroupOptimization/DeltaModularIP/DeltaModularIntegerProgramming.lean#L683) | Proved for all g ≥ 1 (library source). |
| Theorem 1.2, box problems at bounded maximal-minor ratio | [Lean](BoxProblemsAtBoundedRatio.lean) · [JSON](BoxProblemsAtBoundedRatio.json) | [boxProblemsAtBoundedRatio](../../GroupOptimization/DeltaModularIP/BoxProblemsAtBoundedRatio.lean#L477) | Proved for both presentations (library source). |
| Theorem 1.3, spaces along a tree | [Lean](BoxProblemsAlongTree.lean) · [JSON](BoxProblemsAlongTree.json) | [boxProblemsAlongTree](../../GroupOptimization/DeltaModularIP/BoxProblemsAlongTree/TreeAlgorithm.lean#L2108) | The library proof bounds work and register width on the same run. |
| Theorem A, bounded distance to regularity of binary reductions | [Lean](BoundedDistanceToRegularity.lean) · [JSON](BoundedDistanceToRegularity.json) | [boundedDistanceToRegularity](../../GroupOptimization/DeltaModularIP/BoundedDistanceToRegularity.lean#L16) | Proved, including recovery |
| Theorem B, approximation by TU blocks coupled through a signed graph | [Lean](ApproximationByTUBlocks.lean) · [JSON](ApproximationByTUBlocks.json) | [approximationByTUBlocks](../../GroupOptimization/DeltaModularIP/ApproximationByTUBlocks/Approximation.lean#L2149) | The library contains a proof for the chart interface. |
| Theorem C, box optimization on TU blocks coupled through a signed graph | [Lean](BoxOptimizationOnTUBlocks.lean) · [JSON](BoxOptimizationOnTUBlocks.json) | [boxOptimizationOnTUBlocks](../../GroupOptimization/DeltaModularIP/BoxOptimizationOnTUBlocks.lean#L1281) | Proof uses Theorem 18.2 and a fixed-row specialization of the uniform bound in Proposition 18.5. |

Theorem 1.1 itself includes the label constraint. There is no separate numbered
labelled Δ-modular corollary. Corollary 3.2 concerns approximating spaces of bounded
μ and appears in the [Section 3 statements](statements/partI.md).
Corollary 1.4 appears with its proof section in
[StableSetsAndBoxOptimization.lean](Lemmas/StableSetsAndBoxOptimization.lean).

**Theorem 1.1 for a trivial group.** The separate theorem `trivialGroupIntegerProgramming`
keeps the addition table, labels and target in the input. It proves that the label
tests on a point and a direction hold automatically. It charges the input projections
and uses `Shared.solvableForAllBounds` through `SolvableAt.rational`, the arbitrary-rank
rational maximization result. This route keeps integral right-hand sides throughout.
The main proof uses this case when g = 1. For g > 1 it removes lineality,
solves the resulting labelled box problem by Theorem 1.2 with group bound Δg,
and recovers an answer for the original integer program.

**Theorem A.** [Regularity](Regularity.lean) defines the promised class and the
requested witness. `Shared.boundedDistance` supplies a bound a on the
reduction. Duality, taking a section and reading the surviving coordinates give
the same bound on every permitted minor. `RecoverRegular.explicit_ok` supplies a
full-row-rank TU witness within `budget (2 * a)`. The proof uses the maximum of
these two bounds as C(D). The algorithm receives the basis of the minor alone.

## Lemmas

The table follows the paper’s inclusion order and counts configured results in the
linked section maps. It includes Corollary 1.4 and excludes the six top-level results
above. Section 19 records the open questions.
Appendix A describes the computation model. Neither section asserts a numbered result.

| Section map | Challenge file | Library file | Proof body | Statement only |
|---|---|---|---:|---:|
| [partI](statements/partI.md) | [PreliminariesAndMainProofs.lean](Lemmas/PreliminariesAndMainProofs.lean) | [PreliminariesAndMainProofs/](../../GroupOptimization/DeltaModularIP/PreliminariesAndMainProofs/) | 15 | 0 |
| [arith-dist](statements/arith-dist.md) | [BinaryReductionAndRegularity.lean](Lemmas/BinaryReductionAndRegularity.lean) | [BinaryReductionAndRegularity/](../../GroupOptimization/DeltaModularIP/BinaryReductionAndRegularity/) | 21 | 0 |
| [cliques](statements/cliques.md) | [LargeCliquesGridsAndWalls.lean](Lemmas/LargeCliquesGridsAndWalls.lean) | [LargeCliquesGridsAndWalls/](../../GroupOptimization/DeltaModularIP/LargeCliquesGridsAndWalls/), [GeelenGerardsWhittle/](../../GroupOptimization/DeltaModularIP/GeelenGerardsWhittle/) | 18 | 0 |
| [disk-amalgam](statements/disk-amalgam.md) | [DeepDisksAndGraphicAmalgams.lean](Lemmas/DeepDisksAndGraphicAmalgams.lean) | [DeepDisksAndGraphicAmalgams/](../../GroupOptimization/DeltaModularIP/DeepDisksAndGraphicAmalgams/) | 25 | 0 |
| [approx](statements/approx.md) | [ApproximationThroughSignedGraphs.lean](Lemmas/ApproximationThroughSignedGraphs.lean) | [ApproximationThroughSignedGraphs/](../../GroupOptimization/DeltaModularIP/ApproximationThroughSignedGraphs/) | 13 | 0 |
| [signed-cycles](statements/signed-cycles.md) | [SignedGraphsAndTransversals.lean](Lemmas/SignedGraphsAndTransversals.lean) | [SignedGraphsAndTransversals/](../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/) | 22 | 0 |
| [stable-box](statements/stable-box.md) | [StableSetsAndBoxOptimization.lean](Lemmas/StableSetsAndBoxOptimization.lean) | [Common.lean](../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/Common.lean)<br>[StableSetsAndBoxOptimization/StableSets/](../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/StableSets/)<br>[StableSetsAndBoxOptimization/Potentials/](../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/Potentials/)<br>[StableSetsAndBoxOptimization/FractionalPacking/](../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/FractionalPacking/)<br>[StableSetsAndBoxOptimization/BoxOptimization/](../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/BoxOptimization/) | 30 | 0 |
| [questions](statements/questions.md) | [OpenQuestionsAndFutureDirections.lean](Lemmas/OpenQuestionsAndFutureDirections.lean) | [OpenQuestionsAndFutureDirections.lean](../../GroupOptimization/DeltaModularIP/OpenQuestionsAndFutureDirections.lean) | 0 | 0 |
| [model-app](statements/model-app.md) | [ModelOfComputation.lean](Lemmas/ModelOfComputation.lean) | [ModelOfComputation.lean](../../GroupOptimization/DeltaModularIP/ModelOfComputation.lean) | 0 | 0 |
| [arith-app-tools](statements/arith-app-tools.md) | [BinaryTools.lean](Lemmas/BinaryTools.lean) | [BinaryTools.lean](../../GroupOptimization/DeltaModularIP/BinaryTools.lean) | 4 | 0 |
| [arith-app-readout](statements/arith-app-readout.md) | [GraphicReadouts.lean](Lemmas/GraphicReadouts.lean) | [GraphicReadouts.lean](../../GroupOptimization/DeltaModularIP/GraphicReadouts.lean) | 19 | 0 |
| [arith-app-reduction](statements/arith-app-reduction.md) | [ReductionAndCompressionStability.lean](Lemmas/ReductionAndCompressionStability.lean) | [ReductionAndCompressionStability/](../../GroupOptimization/DeltaModularIP/ReductionAndCompressionStability/) | 35 | 0 |
| [arith-app-trees](statements/arith-app-trees.md) | [SignedSumTrees.lean](Lemmas/SignedSumTrees.lean) | [SignedSumTrees/](../../GroupOptimization/DeltaModularIP/SignedSumTrees/) | 8 | 0 |
| [cliques-app](statements/cliques-app.md) | [GraphicFramesAndWalls.lean](Lemmas/GraphicFramesAndWalls.lean) | [GraphicFramesAndWalls.lean](../../GroupOptimization/DeltaModularIP/GraphicFramesAndWalls.lean) | 8 | 0 |
| [disk-app-local](statements/disk-app-local.md) | [RegularPatchesAndSquares.lean](Lemmas/RegularPatchesAndSquares.lean) | [ExtractionAndSwitchingSites.lean](../../GroupOptimization/DeltaModularIP/ExtractionAndSwitchingSites.lean)<br>[RegularPatchesAndSquares.lean](../../GroupOptimization/DeltaModularIP/RegularPatchesAndSquares.lean) | 10 | 0 |
| [disk-app-plane](statements/disk-app-plane.md) | [PlaneTopologyAndFlatWalls.lean](Lemmas/PlaneTopologyAndFlatWalls.lean) | [PlaneTopologyAndFlatWalls/](../../GroupOptimization/DeltaModularIP/PlaneTopologyAndFlatWalls/) | 27 | 0 |
| [disk-app-deep](statements/disk-app-deep.md) | [DeepDisksAndApexGrids.lean](Lemmas/DeepDisksAndApexGrids.lean) | [DeepDisksAndApexGrids/](../../GroupOptimization/DeltaModularIP/DeepDisksAndApexGrids/) | 15 | 0 |
| [disk-app-unique](statements/disk-app-unique.md) | [UniqueMinorPartitions.lean](Lemmas/UniqueMinorPartitions.lean) | [UniqueMinorPartitions/](../../GroupOptimization/DeltaModularIP/UniqueMinorPartitions/) | 31 | 0 |
| [disk-app-tables](statements/disk-app-tables.md) | [BinaryChartsAndBoundaryTests.lean](Lemmas/BinaryChartsAndBoundaryTests.lean) | [BinaryChartsAndBoundaryTests.lean](../../GroupOptimization/DeltaModularIP/BinaryChartsAndBoundaryTests.lean) | 19 | 0 |
| [disk-app-amalgam](statements/disk-app-amalgam.md) | [GraphicAmalgamAtADeepDisk.lean](Lemmas/GraphicAmalgamAtADeepDisk.lean) | [GraphicAmalgamAtADeepDisk/](../../GroupOptimization/DeltaModularIP/GraphicAmalgamAtADeepDisk/) | 12 | 0 |
| [approx-app](statements/approx-app.md) | [TreesSigningAndSignedLifts.lean](Lemmas/TreesSigningAndSignedLifts.lean) | [TreesSigningAndSignedLifts.lean](../../GroupOptimization/DeltaModularIP/TreesSigningAndSignedLifts.lean) | 8 | 0 |
| [sc-app-host](statements/sc-app-host.md) | [GraphicHostReduction.lean](Lemmas/GraphicHostReduction.lean) | [GraphicHostReduction/](../../GroupOptimization/DeltaModularIP/GraphicHostReduction/) | 12 | 0 |
| [sc-app-planar](statements/sc-app-planar.md) | [PlanarNetworksForCheapestCosts.lean](Lemmas/PlanarNetworksForCheapestCosts.lean) | [PlanarNetworksForCheapestCosts.lean](../../GroupOptimization/DeltaModularIP/PlanarNetworksForCheapestCosts.lean) | 11 | 0 |
| [sc-app-grid](statements/sc-app-grid.md) | [DirectedGridTheorem.lean](Lemmas/DirectedGridTheorem.lean) | [DirectedGridTheorem.lean](../../GroupOptimization/DeltaModularIP/DirectedGridTheorem.lean) | 9 | 0 |
| [sc-app-cut](statements/sc-app-cut.md) | [CutTheoremForSignedGraphs.lean](Lemmas/CutTheoremForSignedGraphs.lean) | [CutTheoremForSignedGraphs/](../../GroupOptimization/DeltaModularIP/CutTheoremForSignedGraphs/) | 25 | 0 |
| [sc-app-fence](statements/sc-app-fence.md) | [ZeroLabelFenceAndReturnNetwork.lean](Lemmas/ZeroLabelFenceAndReturnNetwork.lean) | [ZeroLabelFenceAndReturnNetwork/](../../GroupOptimization/DeltaModularIP/ZeroLabelFenceAndReturnNetwork/) | 7 | 0 |
| [sc-app-words](statements/sc-app-words.md) | [LabelsOfWordsAfterBoundedDeletion.lean](Lemmas/LabelsOfWordsAfterBoundedDeletion.lean) | [LabelsOfWordsAfterBoundedDeletion/](../../GroupOptimization/DeltaModularIP/LabelsOfWordsAfterBoundedDeletion/) | 25 | 0 |
| [sc-app-balance](statements/sc-app-balance.md) | [CutwidthOfSignedGraphs.lean](Lemmas/CutwidthOfSignedGraphs.lean) | [CutwidthOfSignedGraphs/](../../GroupOptimization/DeltaModularIP/CutwidthOfSignedGraphs/) | 8 | 0 |
| [sc-app-flows](statements/sc-app-flows.md) | [BinarySignedFlowsAndVertexLengths.lean](Lemmas/BinarySignedFlowsAndVertexLengths.lean) | [BinarySignedFlowsAndVertexLengths/](../../GroupOptimization/DeltaModularIP/BinarySignedFlowsAndVertexLengths/) | 8 | 0 |
| [sc-app-order](statements/sc-app-order.md) | [OrderedPartitions.lean](Lemmas/OrderedPartitions.lean) | [OrderedPartitions.lean](../../GroupOptimization/DeltaModularIP/OrderedPartitions.lean) | 9 | 0 |
| [sc-app-tensor](statements/sc-app-tensor.md) | [MultilinearFormsAgainstTests.lean](Lemmas/MultilinearFormsAgainstTests.lean) | [MultilinearFormsAgainstTests.lean](../../GroupOptimization/DeltaModularIP/MultilinearFormsAgainstTests.lean) | 7 | 0 |
| [sc-app-transv](statements/sc-app-transv.md) | [TransversalTheorem.lean](Lemmas/TransversalTheorem.lean) | [TransversalTheorem.lean](../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean) | 18 | 0 |
| [stable-box-app](statements/stable-box-app.md) | [StableSetsSplittingAndBoxOptimization.lean](Lemmas/StableSetsSplittingAndBoxOptimization.lean) | [StableSetsSplittingAndBoxOptimization.lean](../../GroupOptimization/DeltaModularIP/StableSetsSplittingAndBoxOptimization.lean) | 5 | 0 |
| **Section totals** | | | **484** | **0** |

All 31 library declarations in [D.9–D.16](statements/disk-app-unique.md) have proofs.

The [Appendix K](statements/sc-app-words.md) row counts 22 numbered results, the explicit
sizes from Lemma H.3 and two steps in the proof of Lemma K.7. Those steps select the
segments and construct vertex-disjoint unbalanced cycles. Lemma K.7 itself gives the fence.

[PLAN.md](PLAN.md) describes the shared modules. The library entry point
[DeltaModularIP.lean](../../GroupOptimization/DeltaModularIP.lean) imports all library files.

## Machine and encodings

[Algorithms](Algorithms.lean) uses the values, costs, integer instructions and
execution relation of [Model.lean](../Model.lean). `Program.code` runs an
`ICode` by `IExec`. The control operations also allow Appendix A's
`whileLoop`. Its execution witnesses a finite succession of true tests and body
runs followed by a false test. It charges every run and the quadratic loop
overhead. The number of iterations is absent from the input. The ordinary
`StrongRun`, `BitRun` and `OperationRun` predicates require zero calls.

Appendix A supplies 0 and 1 as registers and as indices, even on empty inputs.
`start x` stores index 1 and register 1 alongside `x`. Subtracting each unit
from itself gives the corresponding zero. Lemma 4.2 uses the encoding
`(1, [x])`. `Interface.ListingRun` charges for unpacking it into `start x`
before selecting rows.

[Appendix M](statements/sc-app-flows.md) uses `chargedStages`. A plan permits
at most m + 1 LP solves in Lemma M.3 or 4Πn rounds of n Dijkstra searches in
Lemma M.5. Each solve or round consumes one stage. Both procedures may finish
early. The controller handles every legal reply. On the same plan, a fixed
solver computes the replies, and the cost includes both programs and data
movement. The LP controller can use the largest arbitrary reply width in its
register bound. Computed LP replies and all registers in the charged run have
polynomial bounds in the original dimensions and input width. Both library
proofs include the fixed solver. In M.5 each reply contains only bits and arc
indices, so its words cost time and its register width is zero. The proof
uses Π in the time bound and its binary length in the register bound. Both
bounds hold for every round reachable under any legal tie choices, for the
controller and for the full run with the fixed search program.

Corollary 1.4 allows at most |FX| + m linear optimizations per slice, where
m is the least successful modulus j*. Proposition 18.5 gives the same bound
for one search and also allows at most m membership tests. The same program
must meet both budgets for every legal sequence of replies.

Write Npr = n + |FX| + m + k₀ + 2. The Proposition 18.5 challenge bounds
the arithmetic count in `PricingOperations` by Npr^(k₀ + c) and the total
word charge by (Npr^(k₀ + 1) + 2)^d. Separately, `PricingWordBound` limits
each value to Npr^d words, including results the program discards. The
arithmetic overhead c, word exponent d and register exponent e are independent
of k₀. An index i occupies i + 1 words, and |FX| is at most the number of
integral points in the input box. Hence each index has binary length
polynomial in the input size and log(m + 1).
Theorem C and Corollary 1.4 use the fixed-rank consequence of this uniform
bound in [Proposition 18.5](statements/stable-box.md).

Programs and polynomial degrees are quantified before the variable dimensions,
group and numerical data. The fixed parameters may affect these choices. Minor
bounds and other promises are hypotheses. The programs receive no witnesses for
them unless the paper explicitly gives such data.

- `StrongRun` bounds charged time by (s + 2)^d and maximum register length by
  (s + w + 2)^e, where s is the dimension sum in the statement and w is the
  largest starting register width. Fixed coefficients can be absorbed into the
  degrees. The number of numerical entries is polynomial in the dimensions.
- `BitRun` uses s + w + 2 for both bounds in the unrestricted part of Theorem B.
  Together they bound the bit cost polynomially under Appendix A's arithmetic
  convention. In Theorem A the starting width is constant, and a basis of a
  space on n coordinates has at most n rows. The `StrongRun` bounds there
  thus give polynomial bit time in n + 1.
- Theorem 1.3(i) uses `OperationRun` with separate work and dimension parameters.
  It bounds the word charge by (n + W + B + v + p + 2)^d and the maximum
  register length in the same run by (n + v + p + w + 2)^e. Here v counts
  tree vertices and p counts equations or basis vectors. The program receives
  neither B nor a minimizing root. Section 4.2 builds each membership test
  afresh from the equations, the translate and at most three interface values.
- Theorems 8.9 and 8.10 use `Disk.graphRun` for u vertices and m edges.
  A fixed Appendix A program and a fixed random-access program return the
  same answer. The first has polynomial operation and word costs and
  polynomial register width. Its charged prefix
  `Disk.graphProgram` passes only the index 1 and the graph data to the algorithm,
  so all numbers are bits or indices bounded by the word charge. The second
  takes at most c(u + 1)(m + u + 1) steps, including one step per in-place store.
  `Disk.GraphRAM.Exec` bounds every cell by a polynomial in u + m + 1.
- For a table of at most m entries, Lemma 12.2(iv) requires `StrongRun` at s = m
  and at most K(m² + 1) operations for the same cutoff, including fraction decoding.
  The search may copy the unit supplied by [`start`](Algorithms.lean).
  Every arithmetic result, including a discarded quotient or remainder, must be
  a weight, T, 2 or an endpoint `2T / 2^j` for 0 ≤ j ≤ m + 1. Computing 1 is
  allowed only when it is one of those values. Each endpoint uses at most
  `ratSize T + m + 1` bits. Forming 2 as 1 + 1 costs one operation.

[Optimization](Optimization.lean) uses Paper II's numbered `GroupSFM.Labelling`,
`IP.Fractions`, `IP.Answer` and `Value.ipAnswer`. Group elements are indices in
an addition table. Rational input vectors use integer numerators and positive
denominators, possibly unreduced. A missing endpoint carries only a false bit.
`Box.boundMask` makes the presence bits available before reading any payload in
Theorems 1.2, 1.3 and C. For every vertex, `TerminalList.input` stores
`(false, false)` for absence, `(true, false)` for a positive terminal and
`(true, true)` for a negative terminal. `TUBlocks.terminalMask` copies the
first bit of each pair wherever a separate presence mask is used.
`IPCorrect` maximizes with rational c. `Box.Correct` maximizes with integral p.
Both require a feasible point with a direction in the unbounded case.
`Box.Improving` explicitly tests all nonnegative integral steps. Infeasibility
has no certificate field. A crossed pair of bounds forces the infeasible answer.
The statements specify outcomes and costs, without prescribing the order of tests.

## Mathematical definitions

| Paper notion | Lean representation |
|---|---|
| Δ(A), Δ-modularity, TU | [Defs](Defs.lean) gives `rankMinorMax`, uses Paper II's `IP.RankMinors` for `DeltaModular` and Mathlib's `Matrix.IsTotallyUnimodular` for `TU`. Rank is over ℚ and may be zero. |
| Rational and binary spaces | `RationalSpace E` and `BinarySpace E` are submodules of coordinate functions over ℚ and `ZMod 2`. `Presentation` distinguishes integral basis columns from integral equation rows, which may be dependent. |
| Normalized maximal minors, μ | `π Φ J` is signed, with orientation fixed by Φ. The list J may repeat rows. `absMinor` uses the transposed row convention. `spectrum` collects nonzero magnitudes and `μ` takes their maximum. The empty determinant gives μ(0) = 1. |
| Lattice and reduction | `IntegralBasis` spans over ℚ. `LatticeBasis` generates `lattice L` over ℤ. `reduction p` and `bin` reduce the whole lattice. `row₂` reduces the given rows directly. `Chart`, `BasisSet`, `projectionIndex`, `sumIndex` and `Circuit` follow Section 2.2. |
| Coordinate minors and distances | `proj` and `sect` keep S. `CoordinateMinor` pins Y to zero and reads distinct coordinates outside Y in any order. `dual` uses the ordinary bilinear form. `conn`, `dist`, `dsym`, `Regular`, `dreg` and `sdreg` use the paper's dimension and TU conventions. |
| Spaces along a tree | [Tree](Tree.lean) uses a subcubic `SimpleGraph.IsTree` with a coordinate-to-leaf map onto the leaves. A singleton tree counts its vertex as a leaf. `shore` uses reachability after edge deletion. `LeafBounds` bounds μ only on leaf sections. |
| Width and classes | `Box.width` uses the finite width or 2(n + g)cInf, with zero for immediate rejection. Only the infinite case carries cInf. `ω` counts pairwise inequivalent representatives in one translated width-W box, maximized over its location. `rootBound` considers every side away from the root. `SpaceTree.B` minimizes over all vertices. `EquationCriterion` allows either shore independently on each edge and a nonnegative real entry bound. |
| Signed graphs and tables | [SignedGraphs](SignedGraphs.lean) uses separate edge identities and end signs in ℤˣ. `Cycle` requires distinct vertices and distinct edges, allowing digons. `PackingAtMost` counts vertex-disjoint unbalanced cycles. `TraceTable.Exchange` uses rational costs and permits an empty table. |
| TU systems and link graphs | [Systems](Systems.lean) gives `TUBlocks.System`, `Independent`, `EdgeForm` and `linkGraph`. Private blocks keep zero rows from other blocks. A terminal pair gives sign εᵤεᵥ. An edge column gives sign −εε′. The link identity includes its source. Only edge form requires at most three terminals and rank at most two on the private kernel. |
| Approximation | [Approximation](Approximation.lean) gives β, `EdgeSum` and `Approximation`. Output includes the partition, column order, row/kernel bits, matrices and lists. Packing counts the entire disjoint union. The same positive cB controls K = cB·β for unrestricted bit time and for each fixed-D strongly polynomial construction. |
| Subspace in Theorem C | The input includes the system, the choice of row space or kernel R, a basis of Z and the box data. The promises on Z are codimension at most h in R and μ(Z) ≤ D. Lemma 18.1 gives μ(R) ≤ 2^q from the packing bound, so the proof uses max(D, 2^q) as a common bound. The optimization is on y₀ + Z. |
| Binary structure | [BinaryStructure](BinaryStructure.lean) includes `layers`, `spread`, `branchWidth`, `GraphicAmalgam`, `GraphicFrame` and `Compression`. Repeated prefixes allow empty layers. Branch-width uses connectivity without adding one. |

[Library Defs](../../GroupOptimization/DeltaModularIP/Defs.lean) imports the shared
definitions and proves the links with the shared library. These include
`Cap.Presents`, `Cap.normalized`, `Cap.rho`, `Cap.AtMost`, `Saturation.modTwo`,
the binary space operations and distances, `Flag.nonregularity`, `Binary.Layout`
and `Pair.Join`. The paper's two system formats and tree parameter have their
own definitions.

## Limits of this formalization

Theorem C uses Theorem 18.2 for
optimization on the whole space. For affine pricing it uses the library bound
for each k₀ ≤ h and takes the largest of the finitely many exponents.

The statements retain the paper’s hypotheses. The following cases may affect proofs.

- Theorem 1.3 uses Section 2’s standing group bound |G| ≤ g.
- In Lemma 17.7, `SplittingBound` requires B ≥ 1, so lS is positive.
- In Lemma C.1(ii) the empty ground set has no nontrivial splitting and its partition has zero parts.
- The definition in Section D.6 requires distinct segment ends in Lemma D.10(1). The raw segment
  type also accommodates consecutive equal bends in paths. In Lemma D.11(2)
  the perturbation can avoid finitely many singleton obstacles as well.
- In Theorem 8.14 the first edit has distance at most b + 1 and the second has
  distance strictly less than ν = binom(p′, 2). Step 8 applies Theorem 6.11(3)
  twice to fix p′ from p and b alone, before choosing α or the input sequence.
  The separate construction `Disk.apexPreparations` obtains the central walls, pieces,
  supports and a band meeting the deletion set in at most one vertex. For Claim 3,
  `PlaneWall.Admissible` requires the entire enlarged square to lie
  in the central third of the wall, as in Step 5.

No separate Turing-machine simulation, executable implementation, explicit formula
for C(D) or method computing the program from the fixed bounds is asserted here.
