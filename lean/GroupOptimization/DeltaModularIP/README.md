# Paper IV · A Strongly Polynomial Algorithm for Δ-Modular Integer Programming

[Statement map](../../Challenges/DeltaModularIP/STATEMENTS.md) · [Section index](../../Challenges/DeltaModularIP/PLAN.md) · [Scope](../../Challenges/DeltaModularIP/SCOPE.md)

Use the library link in a statement row to find its proof. The matching JSON file
names the import in `solution_module`. For example, Theorem 1.3 uses

```lean
import GroupOptimization.DeltaModularIP.BoxProblemsAlongTree.TreeAlgorithm
```

The [library root](../DeltaModularIP.lean) loads every section. [Defs](Defs.lean)
connects the row and column presentations. The [shared library](Shared/) contains
definitions, programs and theorems grouped by topic under
`GroupOptimization.DeltaModularIP.Shared`. The numbered results live in
`GroupOptimization.DeltaModularIP` and its section namespaces.

## Sections

Each folder groups the proofs for one section or topic. A proof may import another
result, common definitions or helpers. The [module index](MODULES.md) lists each file
and its size, including the proof-specific helpers.

| Folder | Modules | Configured results | Lines | Largest file |
|---|---:|---:|---:|---:|
| [ApproximationByTUBlocks](ApproximationByTUBlocks/) | 4 | 1 | 8,612 | 2,185 |
| [ApproximationThroughSignedGraphs](ApproximationThroughSignedGraphs/) | 18 | 13 | 7,296 | 1,791 |
| [BinaryReductionAndRegularity](BinaryReductionAndRegularity/) | 27 | 21 | 8,152 | 1,511 |
| [BinarySignedFlowsAndVertexLengths](BinarySignedFlowsAndVertexLengths/) | 15 | 8 | 6,572 | 1,550 |
| [BoxProblemsAlongTree](BoxProblemsAlongTree/) | 2 | 1 | 4,144 | 2,129 |
| [CutTheoremForSignedGraphs](CutTheoremForSignedGraphs/) | 38 | 25 | 8,125 | 930 |
| [CutwidthOfSignedGraphs](CutwidthOfSignedGraphs/) | 13 | 8 | 3,509 | 583 |
| [CylindricalGridsAndTransport](CylindricalGridsAndTransport/) | 16 | 11 | 5,074 | 1,740 |
| [DeepDisksAndApexGrids](DeepDisksAndApexGrids/) | 25 | 15 | 5,669 | 1,873 |
| [DeepDisksAndGraphicAmalgams](DeepDisksAndGraphicAmalgams/) | 28 | 11 | 33,214 | 2,539 |
| [GeelenGerardsWhittle](GeelenGerardsWhittle/) | 5 | 1 | 11,799 | 2,401 |
| [GraphicAmalgamAtADeepDisk](GraphicAmalgamAtADeepDisk/) | 18 | 12 | 6,289 | 1,719 |
| [GraphicHostReduction](GraphicHostReduction/) | 23 | 12 | 10,034 | 1,607 |
| [LabelsOfWordsAfterBoundedDeletion](LabelsOfWordsAfterBoundedDeletion/) | 40 | 25 | 6,866 | 1,247 |
| [LargeCliquesGridsAndWalls](LargeCliquesGridsAndWalls/) | 27 | 17 | 20,033 | 2,136 |
| [OrderedPartitions](OrderedPartitions/) | 1 | 0 | 439 | 439 |
| [PlanarNetworksForCheapestCosts](PlanarNetworksForCheapestCosts/) | 1 | 0 | 16 | 16 |
| [PlaneTopologyAndFlatWalls](PlaneTopologyAndFlatWalls/) | 59 | 29 | 34,232 | 2,547 |
| [PreliminariesAndMainProofs](PreliminariesAndMainProofs/) | 21 | 15 | 8,714 | 1,729 |
| [ReductionAndCompressionStability](ReductionAndCompressionStability/) | 44 | 35 | 4,665 | 451 |
| [Shared](Shared/) | 469 | 1 | 339,492 | 2,614 |
| [SignedGraphsAndTransversals](SignedGraphsAndTransversals/) | 28 | 19 | 20,395 | 2,340 |
| [SignedSumTrees](SignedSumTrees/) | 15 | 8 | 10,837 | 2,133 |
| [StableSetsAndBoxOptimization](StableSetsAndBoxOptimization/) | 2 | 0 | 958 | 869 |
| [StableSetsAndBoxOptimization/BoxOptimization](StableSetsAndBoxOptimization/BoxOptimization/) | 21 | 9 | 16,862 | 1,966 |
| [StableSetsAndBoxOptimization/FractionalPacking](StableSetsAndBoxOptimization/FractionalPacking/) | 17 | 11 | 8,421 | 2,319 |
| [StableSetsAndBoxOptimization/Potentials](StableSetsAndBoxOptimization/Potentials/) | 4 | 2 | 5,072 | 1,979 |
| [StableSetsAndBoxOptimization/StableSets](StableSetsAndBoxOptimization/StableSets/) | 11 | 7 | 6,130 | 2,169 |
| [StableSetsSplittingAndBoxOptimization](StableSetsSplittingAndBoxOptimization/) | 1 | 0 | 113 | 113 |
| Top-level modules | 23 | 135 | 25,270 | 2,543 |
| [TransversalTheorem](TransversalTheorem/) | 1 | 0 | 232 | 232 |
| [UniqueMinorPartitions](UniqueMinorPartitions/) | 47 | 31 | 4,794 | 615 |
| [ZeroLabelFenceAndReturnNetwork](ZeroLabelFenceAndReturnNetwork/) | 13 | 7 | 6,385 | 2,457 |
