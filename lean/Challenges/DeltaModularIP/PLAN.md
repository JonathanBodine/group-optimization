# Paper IV section files

The [statement map](STATEMENTS.md) records the library status of each result.
The six top-level statements are listed in [SCOPE.md](SCOPE.md). All remaining
configurations are under `Lemmas/<file stem>/`. Each section imports its shared
definitions directly or through the base modules listed below. The final column
shows the direct imports within `Challenges.DeltaModularIP`.

| Section source | Library | Challenge | Shared imports |
|---|---|---|---|
| partI | [PreliminariesAndMainProofs/](../../GroupOptimization/DeltaModularIP/PreliminariesAndMainProofs/) | [Lemmas/PreliminariesAndMainProofs.lean](Lemmas/PreliminariesAndMainProofs.lean) | `Optimization`, `Regularity`, `Approximation` |
| arith-dist | [BinaryReductionAndRegularity/](../../GroupOptimization/DeltaModularIP/BinaryReductionAndRegularity/) | [Lemmas/BinaryReductionAndRegularity.lean](Lemmas/BinaryReductionAndRegularity.lean) | `BinaryStructure`, `Regularity`, `Shared.ReadoutBounds`, `Shared.Reduction`, `Shared.SumTrees` |
| cliques | [LargeCliquesGridsAndWalls/](../../GroupOptimization/DeltaModularIP/LargeCliquesGridsAndWalls/), [GeelenGerardsWhittle/](../../GroupOptimization/DeltaModularIP/GeelenGerardsWhittle/) | [Lemmas/LargeCliquesGridsAndWalls.lean](Lemmas/LargeCliquesGridsAndWalls.lean) | `BinaryStructure`, `Shared.CliqueBounds` |
| disk-amalgam | [DeepDisksAndGraphicAmalgams/](../../GroupOptimization/DeltaModularIP/DeepDisksAndGraphicAmalgams/) | [Lemmas/DeepDisksAndGraphicAmalgams.lean](Lemmas/DeepDisksAndGraphicAmalgams.lean) | `BinaryStructure`, `Regularity`, `Shared.ApexWalls`, `Shared.Drawings`, `Shared.Walls`, `Shared.Disks`, `Shared.Charts`, `Shared.BoundarySystems` |
| approx | [ApproximationThroughSignedGraphs/](../../GroupOptimization/DeltaModularIP/ApproximationThroughSignedGraphs/) | [Lemmas/ApproximationThroughSignedGraphs.lean](Lemmas/ApproximationThroughSignedGraphs.lean) | `Approximation`, `BinaryStructure`, `Regularity`, `Shared.Ports` |
| signed-cycles | [SignedGraphsAndTransversals/](../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/) | [Lemmas/SignedGraphsAndTransversals.lean](Lemmas/SignedGraphsAndTransversals.lean) | `Systems`, `Optimization`, `Shared.Blocks`, `Shared.RootInequalities`, `Shared.PortWalks`, `Shared.PackingGains`, `Shared.Flows`, `Shared.DirectedWalls`, `Shared.Tests` |
| stable-box | [Common.lean](../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/Common.lean)<br>[StableSetsAndBoxOptimization/StableSets/](../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/StableSets/)<br>[StableSetsAndBoxOptimization/Potentials/](../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/Potentials/)<br>[StableSetsAndBoxOptimization/FractionalPacking/](../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/FractionalPacking/)<br>[StableSetsAndBoxOptimization/BoxOptimization/](../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/BoxOptimization/) | [Lemmas/StableSetsAndBoxOptimization.lean](Lemmas/StableSetsAndBoxOptimization.lean) | `Systems`, `Optimization`, `Approximation`, `Shared.SumTrees`, `Shared.StableSets`, `Shared.Tests`, `Shared.RootInequalities`, `Shared.Slices` |
| questions | [OpenQuestionsAndFutureDirections.lean](../../GroupOptimization/DeltaModularIP/OpenQuestionsAndFutureDirections.lean) | [Lemmas/OpenQuestionsAndFutureDirections.lean](Lemmas/OpenQuestionsAndFutureDirections.lean) | `Defs` |
| model-app | [ModelOfComputation.lean](../../GroupOptimization/DeltaModularIP/ModelOfComputation.lean) | [Lemmas/ModelOfComputation.lean](Lemmas/ModelOfComputation.lean) | `Algorithms`, `Optimization` |
| arith-app-tools | [BinaryTools.lean](../../GroupOptimization/DeltaModularIP/BinaryTools.lean) | [Lemmas/BinaryTools.lean](Lemmas/BinaryTools.lean) | `Shared.Reduction`, `Shared.SignedLifts` |
| arith-app-readout | [GraphicReadouts.lean](../../GroupOptimization/DeltaModularIP/GraphicReadouts.lean) | [Lemmas/GraphicReadouts.lean](Lemmas/GraphicReadouts.lean) | `BinaryStructure`, `Shared.ReadoutBounds`, `Shared.ReadoutSections` |
| arith-app-reduction | [ReductionAndCompressionStability/](../../GroupOptimization/DeltaModularIP/ReductionAndCompressionStability/) | [Lemmas/ReductionAndCompressionStability.lean](Lemmas/ReductionAndCompressionStability.lean) | `Shared.Reduction` |
| arith-app-trees | [SignedSumTrees/](../../GroupOptimization/DeltaModularIP/SignedSumTrees/) | [Lemmas/SignedSumTrees.lean](Lemmas/SignedSumTrees.lean) | `BinaryStructure`, `Regularity`, `Shared.SumTrees`, `Shared.Matroids` |
| cliques-app | [GraphicFramesAndWalls.lean](../../GroupOptimization/DeltaModularIP/GraphicFramesAndWalls.lean) | [Lemmas/GraphicFramesAndWalls.lean](Lemmas/GraphicFramesAndWalls.lean) | `BinaryStructure`, `Shared.Frames` |
| disk-app-local | [ExtractionAndSwitchingSites.lean](../../GroupOptimization/DeltaModularIP/ExtractionAndSwitchingSites.lean)<br>[RegularPatchesAndSquares.lean](../../GroupOptimization/DeltaModularIP/RegularPatchesAndSquares.lean) | [Lemmas/RegularPatchesAndSquares.lean](Lemmas/RegularPatchesAndSquares.lean) | `Shared.Walls` |
| disk-app-plane | [PlaneTopologyAndFlatWalls/](../../GroupOptimization/DeltaModularIP/PlaneTopologyAndFlatWalls/) | [Lemmas/PlaneTopologyAndFlatWalls.lean](Lemmas/PlaneTopologyAndFlatWalls.lean) | `BinaryStructure`, `Shared.Drawings`, `Shared.Walls`, `Shared.Disks`, `Shared.ApexWalls` |
| disk-app-deep | [DeepDisksAndApexGrids/](../../GroupOptimization/DeltaModularIP/DeepDisksAndApexGrids/) | [Lemmas/DeepDisksAndApexGrids.lean](Lemmas/DeepDisksAndApexGrids.lean) | `BinaryStructure`, `Shared.Drawings`, `Shared.WorkingSquares` |
| disk-app-unique | [UniqueMinorPartitions/](../../GroupOptimization/DeltaModularIP/UniqueMinorPartitions/) | [Lemmas/UniqueMinorPartitions.lean](Lemmas/UniqueMinorPartitions.lean) | `Shared.StrandCuts` |
| disk-app-tables | [BinaryChartsAndBoundaryTests.lean](../../GroupOptimization/DeltaModularIP/BinaryChartsAndBoundaryTests.lean) | [Lemmas/BinaryChartsAndBoundaryTests.lean](Lemmas/BinaryChartsAndBoundaryTests.lean) | `Shared.BinaryCharts`, `Shared.CylinderNetwork` |
| disk-app-amalgam | [GraphicAmalgamAtADeepDisk/](../../GroupOptimization/DeltaModularIP/GraphicAmalgamAtADeepDisk/) | [Lemmas/GraphicAmalgamAtADeepDisk.lean](Lemmas/GraphicAmalgamAtADeepDisk.lean) | `BinaryStructure`, `Shared.Readouts`, `Shared.Charts`, `Shared.BoundarySystems` |
| approx-app | [TreesSigningAndSignedLifts.lean](../../GroupOptimization/DeltaModularIP/TreesSigningAndSignedLifts.lean) | [Lemmas/TreesSigningAndSignedLifts.lean](Lemmas/TreesSigningAndSignedLifts.lean) | `Approximation`, `BinaryStructure`, `Shared.Ports`, `Shared.SumTrees` |
| sc-app-host | [GraphicHostReduction/](../../GroupOptimization/DeltaModularIP/GraphicHostReduction/) | [Lemmas/GraphicHostReduction.lean](Lemmas/GraphicHostReduction.lean) | `Systems`, `Shared.Blocks` |
| sc-app-planar | [PlanarNetworksForCheapestCosts.lean](../../GroupOptimization/DeltaModularIP/PlanarNetworksForCheapestCosts.lean) | [Lemmas/PlanarNetworksForCheapestCosts.lean](Lemmas/PlanarNetworksForCheapestCosts.lean) | `SignedGraphs`, `Shared.RootInequalities` |
| sc-app-grid | [DirectedGridTheorem.lean](../../GroupOptimization/DeltaModularIP/DirectedGridTheorem.lean) | [Lemmas/DirectedGridTheorem.lean](Lemmas/DirectedGridTheorem.lean) | `Defs`, `Shared.DirectedWalls`, `Shared.DirectedPaths` |
| sc-app-cut | [CutTheoremForSignedGraphs/](../../GroupOptimization/DeltaModularIP/CutTheoremForSignedGraphs/) | [Lemmas/CutTheoremForSignedGraphs.lean](Lemmas/CutTheoremForSignedGraphs.lean) | `SignedGraphs`, `Shared.PortWalks` |
| sc-app-fence | [ZeroLabelFenceAndReturnNetwork/](../../GroupOptimization/DeltaModularIP/ZeroLabelFenceAndReturnNetwork/) | [Lemmas/ZeroLabelFenceAndReturnNetwork.lean](Lemmas/ZeroLabelFenceAndReturnNetwork.lean) | `Shared.Fence` |
| sc-app-words | [LabelsOfWordsAfterBoundedDeletion/](../../GroupOptimization/DeltaModularIP/LabelsOfWordsAfterBoundedDeletion/) | [Lemmas/LabelsOfWordsAfterBoundedDeletion.lean](Lemmas/LabelsOfWordsAfterBoundedDeletion.lean) | `SignedGraphs`, `Shared.DirectedPaths`, `Shared.PortWalks`, `Shared.Words` |
| sc-app-balance | [CutwidthOfSignedGraphs/](../../GroupOptimization/DeltaModularIP/CutwidthOfSignedGraphs/) | [Lemmas/CutwidthOfSignedGraphs.lean](Lemmas/CutwidthOfSignedGraphs.lean) | `SignedGraphs`, `Shared.Flows` |
| sc-app-flows | [BinarySignedFlowsAndVertexLengths/](../../GroupOptimization/DeltaModularIP/BinarySignedFlowsAndVertexLengths/) | [Lemmas/BinarySignedFlowsAndVertexLengths.lean](Lemmas/BinarySignedFlowsAndVertexLengths.lean) | `SignedGraphs`, `Optimization`, `Shared.Flows` |
| sc-app-order | [OrderedPartitions.lean](../../GroupOptimization/DeltaModularIP/OrderedPartitions.lean) | [Lemmas/OrderedPartitions.lean](Lemmas/OrderedPartitions.lean) | `SignedGraphs`, `Algorithms`, `Shared.Flows` |
| sc-app-tensor | [MultilinearFormsAgainstTests.lean](../../GroupOptimization/DeltaModularIP/MultilinearFormsAgainstTests.lean) | [Lemmas/MultilinearFormsAgainstTests.lean](Lemmas/MultilinearFormsAgainstTests.lean) | `Defs`, `Shared.Tensors` |
| sc-app-transv | [TransversalTheorem.lean](../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean) | [Lemmas/TransversalTheorem.lean](Lemmas/TransversalTheorem.lean) | `Shared.Tests` |
| stable-box-app | [StableSetsSplittingAndBoxOptimization.lean](../../GroupOptimization/DeltaModularIP/StableSetsSplittingAndBoxOptimization.lean) | [Lemmas/StableSetsSplittingAndBoxOptimization.lean](Lemmas/StableSetsSplittingAndBoxOptimization.lean) | `Shared.PackingGains`, `Shared.StableSets`, `Shared.Tests`, `Shared.SumTrees` |

## Shared definitions

The challenge and library sections import the same definitions wherever they
use the same underlying types. [Library Defs](../../GroupOptimization/DeltaModularIP/Defs.lean) relates
the base definitions to the shared results. The `Shared` modules contain no
challenge statements.

- [Defs](Defs.lean) gives the rank promise, spaces, minors, regularity, bases, lattices,
  prime reductions, lattice indices and circuits. The ground set can be any finite type.
- [Algorithms](Algorithms.lean) uses the integer machine of [Model](../Model.lean)
  and Appendix A's computed test. It provides `StrongRun`, `BitRun`, `OperationRun`
  and `Returns`.
- [Optimization](Optimization.lean) imports Defs and Algorithms. It supplies
  `IPData`, label data via `GroupSFM.Labelling`, `Presentation` and `Box`.
  [Tree](Tree.lean) imports Optimization and adds `SpaceTree`, `ω`, widths and shores.
- [Regularity](Regularity.lean) imports Defs and Algorithms for Theorem A's promise,
  binary input and TU output. [BinaryStructure](BinaryStructure.lean) imports Defs
  and provides layers, spread, layouts, graphic amalgams, frames and devices.
- [SignedGraphs](SignedGraphs.lean) imports Defs for the signed multigraph, cycles,
  packing, words, double cover and trace tables. [Systems](Systems.lean) adds Algorithms,
  terminal lists, link graphs and both system formats. [Approximation](Approximation.lean)
  imports Systems for explicit sums in edge form, β, the output guarantees and defect.

The machine also provides `Interface.Operations`, `StableBox.loopRequests` and
`StableBox.withOracle`. Optional data use `Box.boundMask`, `Box.problemInput`,
`TUBlocks.terminalMask` and `EdgeSum.markedOutput`. `BinaryStructure` includes
`fano`, `Triangle`, `evenSpace`, `Disk.pins`, `pin`, `CliqueEdge`, `GridVertex`,
`GridEdge`, `Bits`, `Reduction.r` and `Cliques.Adjacent`. `SignedGraphs` provides
`SignedCycles.Loopless`, `State` and `Transfer`.

### Section definitions

| Module | Shared objects | Sections importing the module |
|---|---|---|
| [BinaryCharts](Shared/BinaryCharts.lean) | Compatible cells, Fano gadgets and lanes | [disk-app-tables](statements/disk-app-tables.md) |
| [Blocks](Shared/Blocks.lean) | Terminal systems, block charts and graphic hosts | [signed-cycles](statements/signed-cycles.md), [sc-app-host](statements/sc-app-host.md) |
| [BoundarySystems](Shared/BoundarySystems.lean) | Boundary relations, exterior readings and the two disk settings | [disk-amalgam](statements/disk-amalgam.md), [disk-app-tables](statements/disk-app-tables.md), [disk-app-amalgam](statements/disk-app-amalgam.md) |
| [Charts](Shared/Charts.lean) · [library](../../GroupOptimization/DeltaModularIP/Shared/Charts.lean) | Binary charts, sparse and laminar rows, path-width and cyclic gaps | [disk-amalgam](statements/disk-amalgam.md), [disk-app-unique](statements/disk-app-unique.md), [disk-app-tables](statements/disk-app-tables.md), [disk-app-amalgam](statements/disk-app-amalgam.md) |
| [CliqueBounds](Shared/CliqueBounds.lean) | Frame distance, grid size and wall orders in Theorems 7.10, 7.15 and 7.16 | [cliques](statements/cliques.md) |
| [CylinderNetwork](Shared/CylinderNetwork.lean) | The split network, annular paths, cycles and residual heights | [disk-app-tables](statements/disk-app-tables.md) |
| [DirectedPaths](Shared/DirectedPaths.lean) | Directed paths, linkages and ordered traversals in Appendices H and K | [sc-app-grid](statements/sc-app-grid.md), [sc-app-words](statements/sc-app-words.md) |
| [DirectedWalls](Shared/DirectedWalls.lean) · [library](../../GroupOptimization/DeltaModularIP/Shared/DirectedWalls.lean) | Intersecting brambles and wall subdivisions with indexed arcs | [signed-cycles](statements/signed-cycles.md), [sc-app-grid](statements/sc-app-grid.md) |
| [Disks](Shared/Disks.lean) | Wall locations, rural compasses, deep disks and apex grids | [disk-amalgam](statements/disk-amalgam.md), [disk-app-plane](statements/disk-app-plane.md) |
| [Drawings](Shared/Drawings.lean) | Polygonal drawings on the sphere and faces | [disk-amalgam](statements/disk-amalgam.md), [disk-app-plane](statements/disk-app-plane.md), [disk-app-deep](statements/disk-app-deep.md), [disk-app-tables](statements/disk-app-tables.md) |
| [Fence](Shared/Fence.lean) | Parameters, grids, boxes and return networks for Appendix J | [sc-app-fence](statements/sc-app-fence.md) |
| [Flows](Shared/Flows.lean) | Cutwidth, binary flows, vertex lengths and ordered partitions | [signed-cycles](statements/signed-cycles.md), [sc-app-balance](statements/sc-app-balance.md), [sc-app-flows](statements/sc-app-flows.md), [sc-app-order](statements/sc-app-order.md) |
| [Frames](Shared/Frames.lean) | Cliques, graphic frames, grid cuts and walls | [cliques](statements/cliques.md), [cliques-app](statements/cliques-app.md) |
| [Matroids](Shared/Matroids.lean) | Column matroids, separators, signed trees and graphic spaces | [arith-app-trees](statements/arith-app-trees.md) |
| [PackingGains](Shared/PackingGains.lean) | Cycle packing gains after deletion in Theorem 13.4(ii) and Appendix Q.6 | [signed-cycles](statements/signed-cycles.md), [stable-box-app](statements/stable-box-app.md) |
| [PortWalks](Shared/PortWalks.lean) | Signed double covers, port lists, selections and walks | [signed-cycles](statements/signed-cycles.md), [sc-app-cut](statements/sc-app-cut.md), [sc-app-words](statements/sc-app-words.md) |
| [Ports](Shared/Ports.lean) | Port readings, TU charts and signed graph lifts | [approx](statements/approx.md), [approx-app](statements/approx-app.md) |
| [ReadoutBounds](Shared/ReadoutBounds.lean) | Thresholds from Lemmas B.8 and B.9 and repair bounds `h₀` and `h₁` from Theorem 6.8 | [arith-dist](statements/arith-dist.md), [cliques](statements/cliques.md), [arith-app-readout](statements/arith-app-readout.md) |
| [ReadoutSections](Shared/ReadoutSections.lean) | Coordinate bases, parceled sections, openings and predictions | [arith-app-readout](statements/arith-app-readout.md) |
| [Readouts](Shared/Readouts.lean) | Binary relations, displays, witnesses and compression | [disk-app-amalgam](statements/disk-app-amalgam.md) |
| [Reduction](Shared/Reduction.lean) · [library](../../GroupOptimization/DeltaModularIP/Shared/Reduction.lean) | Binary reductions, lift pairings, gluing and cut designations | [arith-dist](statements/arith-dist.md), [arith-app-tools](statements/arith-app-tools.md), [arith-app-reduction](statements/arith-app-reduction.md) |
| [RootInequalities](Shared/RootInequalities.lean) | Root inequalities on the three kinds of trace domains | [signed-cycles](statements/signed-cycles.md), [stable-box](statements/stable-box.md), [sc-app-planar](statements/sc-app-planar.md) |
| [SignedLifts](Shared/SignedLifts.lean) | Signed lifts of binary spaces in Lemma B.1 | [arith-app-tools](statements/arith-app-tools.md) |
| [Slices](Shared/Slices.lean) | Bounded boxes and the slices of Corollary 1.4 | [stable-box](statements/stable-box.md) |
| [StableSets](Shared/StableSets.lean) | Stable sets, readings and signed links | [stable-box](statements/stable-box.md), [stable-box-app](statements/stable-box-app.md) |
| [StrandCuts](Shared/StrandCuts.lean) | Uncrossed strands, returns and simultaneous cuts | [disk-app-unique](statements/disk-app-unique.md) |
| [SumTrees](Shared/SumTrees.lean) | Signed sum trees, bag models and separator traces | [arith-dist](statements/arith-dist.md), [stable-box](statements/stable-box.md), [arith-app-trees](statements/arith-app-trees.md), [approx-app](statements/approx-app.md), [stable-box-app](statements/stable-box-app.md) |
| [Tensors](Shared/Tensors.lean) | Multilinear forms and Boolean test polynomials | [sc-app-tensor](statements/sc-app-tensor.md) |
| [Tests](Shared/Tests.lean) · [library](../../GroupOptimization/DeltaModularIP/Shared/Tests.lean) | Supermodular rewards, polynomial tests and transversals | [signed-cycles](statements/signed-cycles.md), [sc-app-transv](statements/sc-app-transv.md), [stable-box](statements/stable-box.md), [stable-box-app](statements/stable-box-app.md) |
| [Walls](Shared/Walls.lean) | Oriented graphs, walls, attached readings and regular patches | [disk-amalgam](statements/disk-amalgam.md), [disk-app-local](statements/disk-app-local.md), [disk-app-plane](statements/disk-app-plane.md) |
| [Words](Shared/Words.lean) | States, fences, linkages and labels after deletion | [sc-app-words](statements/sc-app-words.md) |
| [WorkingSquares](Shared/WorkingSquares.lean) | Working squares, the reserved grid and Case B fences in Theorem 8.16 | [disk-app-deep](statements/disk-app-deep.md) |

`Fence` imports `SignedGraphs`, `PortWalks` and `Words` for the double cover, walks and labels.
`DirectedWalls` and `Tests` have separate imports for the challenge and library
versions of Paper II’s directed graph data and Paper I’s ring families, respectively.
Appendices H and K use `Shared.DirectedPaths` on the challenge side and the existing
`GroupOptimization.DirectedPaths` declarations on the library side.

Theorem 14.1 and Lemmas 14.2–14.3 use [`SignedCycles.PositiveSets`](Shared/Tests.lean)
for the assumptions on the ring family and reward. It abbreviates
[`Transversal.Reward`](Shared/Tests.lean), with fields `ring`, `empty`, `supermodular`
and `zero`. Appendix P and the
[proof of the Section 15 blocking bound](../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/StableSets/BlockingPositiveSets.lean)
use `Transversal.Reward` directly. In Section 15 and Appendix Q.1,
[`SupermodularOn`](Shared/Tests.lean) and [`BlocksPositiveSets`](Shared/Tests.lean)
pass the same finite family `L.toFinset` to `Transversal.Reward` and `Positive.Meets`.
Only the reward must vanish at ∅.

The two linking pairings have different lift domains. The three root inequalities
use different trace domains. Pair generation by equality of spans and by inclusion
retain their respective statements. The disk formulations also keep the coordinate
conventions of each section, including the complex plane and the real coordinate plane.

In [Walls](Shared/Walls.lean), `Disk.Parts` spells out the partition condition that
`RegularPatches.PartDecomposition` expresses with `Setoid.IsPartition`. Both require
closure under restriction to each part followed by extension by zero (Definition 8.1).
`Disk.ratios` takes a vector in a one-dimensional minor. Its nonzero denominator
ensures that the vector spans the minor, which is how `RegularPatches.ratios`
specifies the same signed ratios in Lemmas 8.4 and D.7.

For statements using a retained set of coordinates, `proj L S` and `sect L S` both live on S.
`IntegralBasis Φ L` uses columns. For a row basis M use `IntegralBasis Mᵀ L`.
`π Φ J` is signed, `absMinor M J` is unsigned, and `spectrum L` omits zero.
