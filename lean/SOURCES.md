# Third-party Lean sources

Each section identifies the repository and commit. The first path is relative to
that repository, and the second is relative to this Lake project. In the tables
for trimmed files, the third column records compatibility, attribution or comment
changes made before trimming and the last counts named declarations retained per file.
Generated helpers count with their parent declaration. Imports, generated macro
rules and initialization helpers are excluded. Some files only re-export modules.

The linear programming library includes two adaptations under `GroupOptimization/LP`.
They provide the register machine and optimization contract used by the other proofs.
The Kneser files carry provenance notices and use the local companion module.

The direct Lake dependencies and their dependencies are pinned in
`lake-manifest.json`. These third-party sources are distributed under Apache-2.0.
See [NOTICE](NOTICE) and [LICENSE](LICENSE).

## JonathanBodine/group-optimization

[https://github.com/JonathanBodine/group-optimization](https://github.com/JonathanBodine/group-optimization) at [`b3bf2c5`](https://github.com/JonathanBodine/group-optimization/tree/b3bf2c5)

The Paper III files retain their original module names and Lake options.
Paper IV's shared mathematics and algorithms live in
[`GroupOptimization/DeltaModularIP/Shared/`](GroupOptimization/DeltaModularIP/Shared/).
They use the graph-minor results described below.

| Upstream path | Distributed path | Changes | Lean files |
|---|---|---|---:|
| `lean/trimodular/TrimodularIP/` | `TrimodularIP/` | Unpatched | 934 |
| `lean/trimodular/TrimodularChallenges/` | `TrimodularChallenges/` | Unpatched | 47 |

## GraphMinor

[GraphMinor](https://github.com/mahdi-jfri/GraphMinor/tree/6b9cb9ddc400e857e358d92034f1211eb2ca7bee)
by MohammadTaghi Hajiaghayi and Mahdi JafariRaviz is distributed under the
[Apache License, Version 2.0](vendor/GraphMinor-LICENSE).
The files under `vendor/GraphMinor/` supply the crossing extractor and its
reduction to the two-paths problem for Section 8 of Paper IV. They were selected
from [revision 241d774c](https://github.com/JonathanBodine/group-optimization/tree/241d774c)
of the distribution based on upstream commit `6b9cb9dd`.

Selection (trimmed: kept 572 of 3098 modules, 5517 of 36797 declarations).
The counts refer to the import closure of `GraphMinor.Compute.SpecsCrossingReductionProved`
before trimming. The modified files identify the upstream commit. Edits remove unused
declarations and imports, adjust scope commands and distinguish identically named
supporting theorems.

<details>
<summary>GraphMinor files and declaration counts</summary>

| Path under `vendor/GraphMinor/` | Selection |
|---|---|
| `Compute/Algorithm101Defs.lean` | trimmed: kept 20 of 107 declarations |
| `Compute/Algorithm101MengerBase.lean` | trimmed: kept 2 of 26 declarations |
| `Compute/Algorithm64.lean` | trimmed: kept 3 of 52 declarations |
| `Compute/Array.lean` | trimmed: kept 5 of 11 declarations |
| `Compute/BFS.lean` | trimmed: kept 9 of 41 declarations |
| `Compute/Basic.lean` | trimmed: kept 57 of 80 declarations |
| `Compute/BitSet.lean` | trimmed: kept 24 of 29 declarations |
| `Compute/Bridge13.lean` | trimmed: kept 7 of 128 declarations |
| `Compute/Cited.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/CitedPlanarity.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/CrossingClass.lean` | trimmed: kept 8 of 8 declarations |
| `Compute/CrossingClassAttach.lean` | trimmed: kept 6 of 6 declarations |
| `Compute/CrossingClassAttachCount.lean` | trimmed: kept 59 of 59 declarations |
| `Compute/CrossingClassBridgeMath.lean` | trimmed: kept 24 of 26 declarations |
| `Compute/CrossingClassBridgeProved.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingClassBridges.lean` | trimmed: kept 73 of 74 declarations |
| `Compute/CrossingClassCandSort.lean` | trimmed: kept 59 of 60 declarations |
| `Compute/CrossingClassCopyPath.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingClassCore.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingClassDetect.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingClassExtractPath.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingClassPath.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingClassPathAllowed.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingClassPathData.lean` | trimmed: kept 12 of 12 declarations |
| `Compute/CrossingClassPathLabels.lean` | trimmed: kept 6 of 6 declarations |
| `Compute/CrossingClassPathMath.lean` | trimmed: kept 6 of 6 declarations |
| `Compute/CrossingClassProg.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/CrossingClassScan.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingClassSweep.lean` | trimmed: kept 23 of 23 declarations |
| `Compute/CrossingClassSweepClean.lean` | trimmed: kept 44 of 45 declarations |
| `Compute/CrossingClassSweepInsert.lean` | trimmed: kept 15 of 15 declarations |
| `Compute/CrossingCleanAux.lean` | trimmed: kept 32 of 58 declarations |
| `Compute/CrossingCleanInit.lean` | trimmed: kept 23 of 27 declarations |
| `Compute/CrossingCleanRestore.lean` | trimmed: kept 15 of 24 declarations |
| `Compute/CrossingCleanSearch.lean` | trimmed: kept 30 of 32 declarations |
| `Compute/CrossingFlow.lean` | trimmed: kept 5 of 9 declarations |
| `Compute/CrossingFlowCut.lean` | trimmed: kept 47 of 47 declarations |
| `Compute/CrossingFlowMath.lean` | trimmed: kept 46 of 46 declarations |
| `Compute/CrossingFlowRev.lean` | trimmed: kept 36 of 36 declarations |
| `Compute/CrossingFlowSetup.lean` | trimmed: kept 30 of 31 declarations |
| `Compute/CrossingLiftBoundaryProbe.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingLiftBoundarySplice.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/CrossingLiftBoundaryTest.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingLiftBoundaryTestSpec.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingLiftBoundedSearch.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/CrossingLiftBoundedWalk.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/CrossingLiftChoose.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftContractPair.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingLiftContractProg.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftCost.lean` | trimmed: kept 6 of 6 declarations |
| `Compute/CrossingLiftCutEnds.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingLiftCutScan.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftCutVisit.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftCuts.lean` | trimmed: kept 9 of 9 declarations |
| `Compute/CrossingLiftEdgeBuffer.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftEdgeFilter.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/CrossingLiftEdgeHeader.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingLiftEdges.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingLiftEncodedContract.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingLiftEncodedReplacement.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingLiftEndpoint.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftEndpointSpec.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingLiftFind.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftHistoryBody.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftHistoryData.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingLiftHistoryLoop.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingLiftHistorySplit.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftLabelFill.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftLabels.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftLoadContract.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingLiftLoadReplacement.lean` | trimmed: kept 10 of 10 declarations |
| `Compute/CrossingLiftOffOff.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/CrossingLiftOffOffSpec.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingLiftPairTest.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/CrossingLiftParse.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftPatch.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingLiftProg.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingLiftRead.lean` | trimmed: kept 6 of 8 declarations |
| `Compute/CrossingLiftReadEnds.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftReadSlice.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftReplacementFlags.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftReplacementMath.lean` | trimmed: kept 24 of 24 declarations |
| `Compute/CrossingLiftReplacementPair.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftReplacementPath.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingLiftReplacementSearchSpec.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/CrossingLiftReplacementTest.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/CrossingLiftReverse.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftSearch.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingLiftSearchAppend.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftSearchBuild.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftSearchPathSpec.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/CrossingLiftSearchReach.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftShrink.lean` | trimmed: kept 8 of 8 declarations |
| `Compute/CrossingLiftShrinkGraph.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/CrossingLiftSlice.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingLiftSplice.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftStart.lean` | trimmed: kept 6 of 6 declarations |
| `Compute/CrossingLiftStartChange.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingLiftStep.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingLiftTag.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingLiftVertexBound.lean` | trimmed: kept 9 of 9 declarations |
| `Compute/CrossingLoop.lean` | trimmed: kept 12 of 12 declarations |
| `Compute/CrossingLoopCand.lean` | trimmed: kept 33 of 34 declarations |
| `Compute/CrossingLoopStep.lean` | trimmed: kept 8 of 8 declarations |
| `Compute/CrossingLoopTrial.lean` | trimmed: kept 23 of 24 declarations |
| `Compute/CrossingOpsApexActive.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingOpsApexBody.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsApexForests.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingOpsApexLists.lean` | trimmed: kept 11 of 11 declarations |
| `Compute/CrossingOpsApexLoop.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsApexPrepare.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsApexRebuild.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsApexSize.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingOpsApexTransport.lean` | trimmed: kept 5 of 6 declarations |
| `Compute/CrossingOpsBasic.lean` | trimmed: kept 21 of 22 declarations |
| `Compute/CrossingOpsBfsChoose.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsBfsEncoded.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/CrossingOpsBfsFill.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsBfsForest.lean` | trimmed: kept 2 of 3 declarations |
| `Compute/CrossingOpsBfsFresh.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/CrossingOpsBfsInit.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsBfsLoop.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsBfsOrder.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/CrossingOpsBfsParentArray.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/CrossingOpsBfsParents.lean` | trimmed: kept 7 of 7 declarations |
| `Compute/CrossingOpsBfsPush.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingOpsBfsRoot.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingOpsBfsRoots.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsBfsScan.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsBfsStep.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsBfsTrace.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/CrossingOpsBfsWork.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingOpsBool.lean` | trimmed: kept 6 of 6 declarations |
| `Compute/CrossingOpsBoundaryMarks.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsContract.lean` | trimmed: kept 29 of 32 declarations |
| `Compute/CrossingOpsContractBody.lean` | trimmed: kept 20 of 20 declarations |
| `Compute/CrossingOpsContractLists.lean` | trimmed: kept 14 of 14 declarations |
| `Compute/CrossingOpsCopy.lean` | trimmed: kept 8 of 9 declarations |
| `Compute/CrossingOpsCountGreater.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsCyclePositions.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingOpsCycleTest.lean` | trimmed: kept 6 of 6 declarations |
| `Compute/CrossingOpsDeleteRecord.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingOpsEdgePrefix.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/CrossingOpsEdgeRows.lean` | trimmed: kept 7 of 8 declarations |
| `Compute/CrossingOpsEdgeStream.lean` | trimmed: kept 10 of 10 declarations |
| `Compute/CrossingOpsEdgeTest.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingOpsEmit.lean` | trimmed: kept 6 of 6 declarations |
| `Compute/CrossingOpsEmitSum.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/CrossingOpsFilter.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingOpsFilterContext.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/CrossingOpsForestPass.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingOpsForestSequence.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingOpsForestTest.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingOpsForestTransport.lean` | trimmed: kept 6 of 6 declarations |
| `Compute/CrossingOpsInstall.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingOpsLists.lean` | trimmed: kept 15 of 15 declarations |
| `Compute/CrossingOpsLocateBody.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingOpsLocateLoop.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsRecord.lean` | trimmed: kept 12 of 15 declarations |
| `Compute/CrossingOpsReplBody.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsReplBoundary.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsReplCopy.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsReplEnc.lean` | trimmed: kept 11 of 11 declarations |
| `Compute/CrossingOpsReplEncode.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingOpsReplFilter.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/CrossingOpsReplFind.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingOpsReplFrames.lean` | trimmed: kept 26 of 28 declarations |
| `Compute/CrossingOpsReplLists.lean` | trimmed: kept 33 of 34 declarations |
| `Compute/CrossingOpsReplLoop.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/CrossingOpsReplMark.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsReplPairs.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/CrossingOpsReplPre.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsReplRebuild.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsReplRecord.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingOpsReplace.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsResidual.lean` | trimmed: kept 3 of 7 declarations |
| `Compute/CrossingOpsResidualLists.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/CrossingOpsResidualLoop.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsResidualPass.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsResidualRebuild.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsRetainRebuild.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsRetainTest.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingOpsSelectEdges.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsSparsify.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingOpsSparsifyCount.lean` | trimmed: kept 6 of 6 declarations |
| `Compute/CrossingOpsSparsifyDense.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingOpsSparsifyForests.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/CrossingOpsSparsifyFrames.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingOpsSparsifyRetain.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsSubgraphLists.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/CrossingOpsSubgraphLoop.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingOpsSubgraphRebuild.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/CrossingTopBuild.lean` | trimmed: kept 13 of 13 declarations |
| `Compute/CrossingTopClean1.lean` | trimmed: kept 8 of 17 declarations |
| `Compute/CrossingTopClean2.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/CrossingTopCoreProved.lean` | trimmed: kept 12 of 13 declarations |
| `Compute/CrossingTopLift.lean` | trimmed: kept 3 of 27 declarations |
| `Compute/DisjointPaths.lean` | trimmed: kept 16 of 51 declarations |
| `Compute/F92Copy.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/F92GraphCopy.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/Graph.lean` | trimmed: kept 5 of 29 declarations |
| `Compute/Logic.lean` | trimmed: kept 29 of 52 declarations |
| `Compute/Menger.lean` | trimmed: kept 9 of 35 declarations |
| `Compute/MengerAugment.lean` | trimmed: kept 28 of 29 declarations |
| `Compute/Neighborhood.lean` | trimmed: kept 6 of 45 declarations |
| `Compute/Parse.lean` | trimmed: kept 46 of 66 declarations |
| `Compute/PathSystem.lean` | trimmed: kept 27 of 56 declarations |
| `Compute/PlanarityProved.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/PlanarityRam.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/PlanarityRamAdd.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/PlanarityRamArenas.lean` | trimmed: kept 7 of 7 declarations |
| `Compute/PlanarityRamBackEdge.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/PlanarityRamBoundedDiscover.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/PlanarityRamBoundedFinish.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/PlanarityRamBounds.lean` | trimmed: kept 8 of 8 declarations |
| `Compute/PlanarityRamBucket.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/PlanarityRamBucketAppend.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/PlanarityRamBucketBuild.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/PlanarityRamBucketChain.lean` | trimmed: kept 7 of 7 declarations |
| `Compute/PlanarityRamBucketContents.lean` | trimmed: kept 8 of 8 declarations |
| `Compute/PlanarityRamBucketFunction.lean` | trimmed: kept 5 of 8 declarations |
| `Compute/PlanarityRamBucketInit.lean` | trimmed: kept 8 of 9 declarations |
| `Compute/PlanarityRamBucketPush.lean` | trimmed: kept 7 of 7 declarations |
| `Compute/PlanarityRamBucketScan.lean` | trimmed: kept 6 of 6 declarations |
| `Compute/PlanarityRamComplete.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/PlanarityRamComponent.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/PlanarityRamCount.lean` | trimmed: kept 6 of 6 declarations |
| `Compute/PlanarityRamDiscover.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/PlanarityRamEdge.lean` | trimmed: kept 7 of 7 declarations |
| `Compute/PlanarityRamFinish.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/PlanarityRamFinishKey.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/PlanarityRamFrameBudget.lean` | trimmed: kept 1 of 2 declarations |
| `Compute/PlanarityRamFrameKeep.lean` | trimmed: kept 7 of 7 declarations |
| `Compute/PlanarityRamFrameRead.lean` | trimmed: kept 9 of 9 declarations |
| `Compute/PlanarityRamFrames.lean` | trimmed: kept 8 of 8 declarations |
| `Compute/PlanarityRamInit.lean` | trimmed: kept 18 of 18 declarations |
| `Compute/PlanarityRamInitialWork.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/PlanarityRamInsertPair.lean` | trimmed: kept 8 of 9 declarations |
| `Compute/PlanarityRamKeep.lean` | trimmed: kept 7 of 7 declarations |
| `Compute/PlanarityRamLayout.lean` | trimmed: kept 16 of 17 declarations |
| `Compute/PlanarityRamLow.lean` | trimmed: kept 6 of 7 declarations |
| `Compute/PlanarityRamNeighbor.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/PlanarityRamOutgoing.lean` | trimmed: kept 9 of 9 declarations |
| `Compute/PlanarityRamOutgoingAppend.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/PlanarityRamOutgoingFresh.lean` | trimmed: kept 3 of 5 declarations |
| `Compute/PlanarityRamOutgoingLoop.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/PlanarityRamOutgoingProg.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/PlanarityRamOutgoingStep.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/PlanarityRamParentPair.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/PlanarityRamPostorder.lean` | trimmed: kept 7 of 7 declarations |
| `Compute/PlanarityRamPrefix.lean` | trimmed: kept 9 of 9 declarations |
| `Compute/PlanarityRamPrepare.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/PlanarityRamRead.lean` | trimmed: kept 5 of 7 declarations |
| `Compute/PlanarityRamRoot.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/PlanarityRamRootAction.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/PlanarityRamRootsFunction.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/PlanarityRamRootsLoop.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/PlanarityRamScan.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/PlanarityRamSearch.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/PlanarityRamSearchKeep.lean` | trimmed: kept 7 of 10 declarations |
| `Compute/PlanarityRamSearchProg.lean` | trimmed: kept 11 of 11 declarations |
| `Compute/PlanarityRamShape.lean` | trimmed: kept 11 of 11 declarations |
| `Compute/PlanarityRamShapeStep.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/PlanarityRamSolveChild.lean` | trimmed: kept 15 of 15 declarations |
| `Compute/PlanarityRamSolveClaim.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/PlanarityRamSolveEdge.lean` | trimmed: kept 31 of 32 declarations |
| `Compute/PlanarityRamSolveFacts.lean` | trimmed: kept 15 of 15 declarations |
| `Compute/PlanarityRamSolveFrame.lean` | trimmed: kept 29 of 33 declarations |
| `Compute/PlanarityRamSolveList.lean` | trimmed: kept 37 of 37 declarations |
| `Compute/PlanarityRamSolveMain.lean` | trimmed: kept 10 of 10 declarations |
| `Compute/PlanarityRamSolveMerge.lean` | trimmed: kept 28 of 31 declarations |
| `Compute/PlanarityRamSolveOld.lean` | trimmed: kept 22 of 22 declarations |
| `Compute/PlanarityRamSolvePool.lean` | trimmed: kept 7 of 7 declarations |
| `Compute/PlanarityRamSolveRound.lean` | trimmed: kept 26 of 26 declarations |
| `Compute/PlanarityRamSolveTrim.lean` | trimmed: kept 25 of 27 declarations |
| `Compute/PlanarityRamSolveVertex.lean` | trimmed: kept 20 of 20 declarations |
| `Compute/PlanarityRamStep.lean` | trimmed: kept 8 of 9 declarations |
| `Compute/PlanarityRamStepInvariant.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/PlanarityRamStepRefine.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/PlanarityRamTreeChild.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/PlanarityRamUpdate.lean` | trimmed: kept 5 of 5 declarations |
| `Compute/PlanarityRamVertex.lean` | trimmed: kept 3 of 3 declarations |
| `Compute/PlanarityRamVisited.lean` | trimmed: kept 6 of 6 declarations |
| `Compute/PlanarityRamWord.lean` | trimmed: kept 2 of 2 declarations |
| `Compute/PlanarityRamWork.lean` | trimmed: kept 12 of 12 declarations |
| `Compute/Restrict.lean` | trimmed: kept 32 of 43 declarations |
| `Compute/Specs4.lean` | trimmed: kept 2 of 34 declarations |
| `Compute/SpecsCrossing.lean` | trimmed: kept 18 of 30 declarations |
| `Compute/SpecsCrossingRec.lean` | trimmed: kept 6 of 10 declarations |
| `Compute/SpecsCrossingReduction.lean` | trimmed: kept 4 of 4 declarations |
| `Compute/SpecsCrossingReductionProved.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/SpecsPlanarity.lean` | trimmed: kept 1 of 1 declarations |
| `Compute/StackQueue.lean` | trimmed: kept 13 of 20 declarations |
| `Compute/TwoPathsBfs.lean` | trimmed: kept 24 of 54 declarations |
| `Compute/TwoPathsChild.lean` | trimmed: kept 4 of 22 declarations |
| `Compute/TwoPathsChord.lean` | trimmed: kept 17 of 35 declarations |
| `Compute/TwoPathsCyc.lean` | trimmed: kept 24 of 30 declarations |
| `Compute/TwoPathsFrameEdges.lean` | trimmed: kept 32 of 32 declarations |
| `Compute/TwoPathsNorm.lean` | trimmed: kept 3 of 30 declarations |
| `Compute/TwoPathsPath.lean` | trimmed: kept 1 of 8 declarations |
| `Compute/TwoPathsReduction.lean` | trimmed: kept 6 of 7 declarations |
| `Compute/TwoPathsRotate.lean` | trimmed: kept 7 of 13 declarations |
| `Compute/TwoPathsSearch.lean` | trimmed: kept 47 of 48 declarations |
| `Compute/TwoPathsSearchWalk.lean` | trimmed: kept 16 of 17 declarations |
| `Compute/TwoPathsSep.lean` | trimmed: kept 3 of 12 declarations |
| `Compute/TwoPathsSetup.lean` | trimmed: kept 3 of 14 declarations |
| `Compute/TwoPathsSide.lean` | trimmed: kept 1 of 15 declarations |
| `Compute/TwoPathsSpec.lean` | trimmed: kept 8 of 28 declarations |
| `Compute/TwoPathsSweep.lean` | trimmed: kept 8 of 40 declarations |
| `Compute/TwoPathsSweepLoop.lean` | trimmed: kept 10 of 26 declarations |
| `Compute/TwoPathsUnion.lean` | trimmed: kept 50 of 50 declarations |
| `Compute/WhileRounds.lean` | trimmed: kept 1 of 7 declarations |
| `Crossing/BridgeCross.lean` | trimmed: kept 28 of 63 declarations |
| `Crossing/BridgeDefs.lean` | trimmed: kept 35 of 39 declarations |
| `Crossing/BridgeLemma3.lean` | trimmed: kept 12 of 13 declarations |
| `Crossing/BridgeSweep.lean` | trimmed: kept 67 of 71 declarations |
| `Crossing/CutSec2Fan.lean` | trimmed: kept 11 of 25 declarations |
| `Crossing/CutSec2Flow.lean` | trimmed: kept 29 of 42 declarations |
| `Crossing/CutSec3.lean` | trimmed: kept 31 of 31 declarations |
| `Crossing/CutSec4.lean` | trimmed: kept 3 of 8 declarations |
| `Crossing/CutSec8.lean` | trimmed: kept 8 of 9 declarations |
| `Crossing/CutSec91.lean` | trimmed: kept 16 of 18 declarations |
| `Crossing/CutSec94.lean` | trimmed: kept 27 of 29 declarations |
| `Crossing/Defs.lean` | trimmed: kept 24 of 26 declarations |
| `Crossing/DefsContract.lean` | trimmed: kept 15 of 15 declarations |
| `Crossing/DefsFlow.lean` | trimmed: kept 7 of 7 declarations |
| `Crossing/DefsForest.lean` | trimmed: kept 8 of 8 declarations |
| `Crossing/DefsHistory.lean` | trimmed: kept 4 of 4 declarations |
| `Crossing/DefsReplace.lean` | trimmed: kept 10 of 10 declarations |
| `Crossing/DefsRestore.lean` | trimmed: kept 4 of 4 declarations |
| `Crossing/LinkLift.lean` | trimmed: kept 15 of 15 declarations |
| `Crossing/LinkList.lean` | trimmed: kept 19 of 20 declarations |
| `Crossing/PlanarEuler.lean` | trimmed: kept 18 of 20 declarations |
| `Crossing/PlanarEulerFaces.lean` | trimmed: kept 21 of 22 declarations |
| `Crossing/PlanarFactT.lean` | trimmed: kept 8 of 11 declarations |
| `Crossing/PlanarLemma4.lean` | trimmed: kept 7 of 8 declarations |
| `Crossing/PlanarSubdiv.lean` | trimmed: kept 1 of 5 declarations |
| `Crossing/Sparse101.lean` | trimmed: kept 10 of 10 declarations |
| `Crossing/Sparse102.lean` | trimmed: kept 12 of 12 declarations |
| `Crossing/Sparse72.lean` | trimmed: kept 14 of 14 declarations |
| `Crossing/SparseForest.lean` | trimmed: kept 28 of 28 declarations |
| `Crossing/SparseLift.lean` | trimmed: kept 44 of 44 declarations |
| `Crossing/Statements.lean` | trimmed: kept 24 of 31 declarations |
| `Crossing/StatementsLift.lean` | trimmed: kept 1 of 1 declarations |
| `GM06/Defs.lean` | trimmed: kept 5 of 110 declarations |
| `GM06/Section3Dual.lean` | trimmed: kept 1 of 27 declarations |
| `GM09/ArcSides.lean` | trimmed: kept 1 of 21 declarations |
| `GM09/Basic.lean` | trimmed: kept 74 of 92 declarations |
| `GM09/Defs.lean` | trimmed: kept 36 of 108 declarations |
| `GM09/DiscDrawing.lean` | trimmed: kept 132 of 143 declarations |
| `GM09/NestUncrossing.lean` | trimmed: kept 3 of 63 declarations |
| `GM09/RuralClean.lean` | trimmed: kept 6 of 9 declarations |
| `GM09/RuralExtend.lean` | trimmed: kept 1 of 12 declarations |
| `GM09/Section10c.lean` | trimmed: kept 5 of 10 declarations |
| `GM09/Section11a.lean` | trimmed: kept 3 of 50 declarations |
| `GM09/Section11b.lean` | trimmed: kept 6 of 53 declarations |
| `GM09/Section2a.lean` | trimmed: kept 8 of 9 declarations |
| `GM09/Section2b.lean` | trimmed: kept 2 of 2 declarations |
| `GM09/Section2c.lean` | trimmed: kept 12 of 16 declarations |
| `GM09/Section2d.lean` | trimmed: kept 17 of 20 declarations |
| `GM09/Section2e.lean` | trimmed: kept 162 of 169 declarations |
| `GM09/Section3a.lean` | trimmed: kept 13 of 46 declarations |
| `GM09/Section9.lean` | trimmed: kept 1 of 86 declarations |
| `GM11/ArcDrawings.lean` | trimmed: kept 3 of 5 declarations |
| `GM11/Defs.lean` | trimmed: kept 8 of 85 declarations |
| `GM11/DrawingOps.lean` | trimmed: kept 1 of 3 declarations |
| `GM11/Fan.lean` | trimmed: kept 1 of 17 declarations |
| `GM11/PaintingCells.lean` | trimmed: kept 1 of 22 declarations |
| `GM11/RadialBasics.lean` | trimmed: kept 6 of 8 declarations |
| `GM11/RadialChord.lean` | trimmed: kept 6 of 11 declarations |
| `GM11/Section7.lean` | trimmed: kept 1 of 6 declarations |
| `GM11/Walks.lean` | trimmed: kept 23 of 52 declarations |
| `GM13/Defs.lean` | trimmed: kept 6 of 114 declarations |
| `GM13/Section8a.lean` | trimmed: kept 57 of 60 declarations |
| `GM19/CircleLift.lean` | trimmed: kept 4 of 10 declarations |
| `GM19/Winding.lean` | trimmed: kept 9 of 17 declarations |
| `HP25/Alternate.lean` | trimmed: kept 10 of 10 declarations |
| `HP25/Completion.lean` | trimmed: kept 11 of 12 declarations |
| `HP25/CrossTools.lean` | trimmed: kept 6 of 6 declarations |
| `HP25/CycleEdges.lean` | trimmed: kept 5 of 6 declarations |
| `HP25/Defs.lean` | trimmed: kept 5 of 7 declarations |
| `HP25/EdgeFaces.lean` | trimmed: kept 10 of 12 declarations |
| `HP25/Embedding.lean` | trimmed: kept 37 of 37 declarations |
| `HP25/Fan.lean` | trimmed: kept 8 of 9 declarations |
| `HP25/Gap43.lean` | trimmed: kept 12 of 12 declarations |
| `HP25/Gap43Core.lean` | trimmed: kept 12 of 12 declarations |
| `HP25/Gap43Plane.lean` | trimmed: kept 2 of 2 declarations |
| `HP25/Gap43Rural.lean` | trimmed: kept 10 of 15 declarations |
| `HP25/Glue.lean` | trimmed: kept 49 of 51 declarations |
| `HP25/GlueTools.lean` | trimmed: kept 8 of 8 declarations |
| `HP25/Lemma33.lean` | trimmed: kept 1 of 13 declarations |
| `HP25/Lemma41Tools.lean` | trimmed: kept 9 of 12 declarations |
| `HP25/Lemma43.lean` | trimmed: kept 1 of 5 declarations |
| `HP25/Lemma43Case1.lean` | trimmed: kept 5 of 5 declarations |
| `HP25/Lemma43Case2.lean` | trimmed: kept 7 of 7 declarations |
| `HP25/Lemma43ClaimA.lean` | trimmed: kept 11 of 11 declarations |
| `HP25/Lemma43ClaimB.lean` | trimmed: kept 9 of 9 declarations |
| `HP25/Lemma43Fan.lean` | trimmed: kept 15 of 15 declarations |
| `HP25/Lemma43Path.lean` | trimmed: kept 20 of 21 declarations |
| `HP25/Lemma43Reroute.lean` | trimmed: kept 8 of 8 declarations |
| `HP25/Lemma43Tools.lean` | trimmed: kept 13 of 13 declarations |
| `HP25/PlaneLens.lean` | trimmed: kept 1 of 1 declarations |
| `HP25/Prop22.lean` | trimmed: kept 11 of 11 declarations |
| `HP25/Prop23.lean` | trimmed: kept 1 of 21 declarations |
| `HP25/Prop31.lean` | trimmed: kept 5 of 5 declarations |
| `HP25/Prop32.lean` | trimmed: kept 4 of 5 declarations |
| `HP25/Prop34.lean` | trimmed: kept 1 of 16 declarations |
| `HP25/Prop34Tools.lean` | trimmed: kept 4 of 11 declarations |
| `HP25/Rib.lean` | trimmed: kept 7 of 7 declarations |
| `HP25/Sec5Search.lean` | trimmed: kept 11 of 77 declarations |
| `HP25/Society.lean` | trimmed: kept 17 of 20 declarations |
| `HP25/Split.lean` | trimmed: kept 4 of 9 declarations |
| `HP25/SplitTools.lean` | trimmed: kept 8 of 20 declarations |
| `HP25/Web.lean` | trimmed: kept 11 of 13 declarations |
| `HP25/WebPath.lean` | trimmed: kept 8 of 8 declarations |
| `HP25/WebSplit.lean` | trimmed: kept 6 of 8 declarations |
| `Hypergraph/Basic.lean` | trimmed: kept 2 of 19 declarations |
| `LRPlanarity/Aggregation.lean` | trimmed: kept 9 of 9 declarations |
| `LRPlanarity/Algorithm.lean` | trimmed: kept 27 of 27 declarations |
| `LRPlanarity/Alignment.lean` | trimmed: kept 10 of 10 declarations |
| `LRPlanarity/Assembly.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/Bucket.lean` | trimmed: kept 8 of 8 declarations |
| `LRPlanarity/ContourDrawing.lean` | trimmed: kept 16 of 16 declarations |
| `LRPlanarity/ContourDrawingPieces.lean` | trimmed: kept 29 of 29 declarations |
| `LRPlanarity/ContourFork.lean` | trimmed: kept 11 of 11 declarations |
| `LRPlanarity/ContourSigned.lean` | trimmed: kept 14 of 14 declarations |
| `LRPlanarity/ContourSignedOrder.lean` | trimmed: kept 24 of 24 declarations |
| `LRPlanarity/ContourTree.lean` | trimmed: kept 26 of 27 declarations |
| `LRPlanarity/ContourWord.lean` | trimmed: kept 28 of 28 declarations |
| `LRPlanarity/Defs.lean` | trimmed: kept 18 of 18 declarations |
| `LRPlanarity/DefsContour.lean` | trimmed: kept 17 of 17 declarations |
| `LRPlanarity/DefsGeometry.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/DefsSummary.lean` | trimmed: kept 10 of 10 declarations |
| `LRPlanarity/ExteriorK5.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/ExteriorK5Assembly.lean` | trimmed: kept 5 of 5 declarations |
| `LRPlanarity/ExteriorK5Boundary.lean` | trimmed: kept 3 of 3 declarations |
| `LRPlanarity/ExteriorK5Construction.lean` | trimmed: kept 2 of 2 declarations |
| `LRPlanarity/ExteriorK5Spokes.lean` | trimmed: kept 5 of 5 declarations |
| `LRPlanarity/ForkOrder.lean` | trimmed: kept 19 of 19 declarations |
| `LRPlanarity/Lowpoints.lean` | trimmed: kept 6 of 6 declarations |
| `LRPlanarity/LowpointsInvariants.lean` | trimmed: kept 18 of 18 declarations |
| `LRPlanarity/Merge.lean` | trimmed: kept 28 of 28 declarations |
| `LRPlanarity/Necessity.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/NecessityGeometric.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/NecessityPolygonalContour.lean` | trimmed: kept 2 of 2 declarations |
| `LRPlanarity/Polygonalization.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/PolygonalizationApproximation.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/PolygonalizationArrangement.lean` | trimmed: kept 1 of 3 declarations |
| `LRPlanarity/PolygonalizationArrangementPaths.lean` | trimmed: kept 5 of 5 declarations |
| `LRPlanarity/PolygonalizationDiscs.lean` | trimmed: kept 3 of 3 declarations |
| `LRPlanarity/PolygonalizationEdges.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/PolygonalizationFinitePieces.lean` | trimmed: kept 3 of 3 declarations |
| `LRPlanarity/PolygonalizationLoopErasure.lean` | trimmed: kept 2 of 2 declarations |
| `LRPlanarity/PolygonalizationMiddle.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/PolygonalizationNeighborhoods.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/PolygonalizationPorts.lean` | trimmed: kept 3 of 3 declarations |
| `LRPlanarity/PolygonalizationRadial.lean` | trimmed: kept 4 of 4 declarations |
| `LRPlanarity/PolygonalizationSegmentGraph.lean` | trimmed: kept 6 of 6 declarations |
| `LRPlanarity/PolygonalizationTails.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/Search.lean` | trimmed: kept 15 of 15 declarations |
| `LRPlanarity/SearchInvariants.lean` | trimmed: kept 63 of 71 declarations |
| `LRPlanarity/Solver.lean` | trimmed: kept 11 of 11 declarations |
| `LRPlanarity/SolverFormula.lean` | trimmed: kept 38 of 42 declarations |
| `LRPlanarity/SolverInvariants.lean` | trimmed: kept 52 of 62 declarations |
| `LRPlanarity/Statements.lean` | trimmed: kept 24 of 25 declarations |
| `LRPlanarity/Sufficiency.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeDrawing.lean` | trimmed: kept 35 of 36 declarations |
| `LRPlanarity/TreeDrawingWord.lean` | trimmed: kept 51 of 52 declarations |
| `LRPlanarity/TreeNeighborhoodArcCut.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodArcExits.lean` | trimmed: kept 2 of 2 declarations |
| `LRPlanarity/TreeNeighborhoodBoundary.lean` | trimmed: kept 2 of 2 declarations |
| `LRPlanarity/TreeNeighborhoodBoundaryContour.lean` | trimmed: kept 4 of 4 declarations |
| `LRPlanarity/TreeNeighborhoodBoundaryGap.lean` | trimmed: kept 3 of 3 declarations |
| `LRPlanarity/TreeNeighborhoodBoundaryNonalternation.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodBoundaryOrder.lean` | trimmed: kept 2 of 2 declarations |
| `LRPlanarity/TreeNeighborhoodBoundaryParameters.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodBoundaryPorts.lean` | trimmed: kept 1 of 2 declarations |
| `LRPlanarity/TreeNeighborhoodBoundaryReplacement.lean` | trimmed: kept 6 of 6 declarations |
| `LRPlanarity/TreeNeighborhoodBoundaryTransport.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodCenterlines.lean` | trimmed: kept 7 of 8 declarations |
| `LRPlanarity/TreeNeighborhoodContourAppend.lean` | trimmed: kept 6 of 6 declarations |
| `LRPlanarity/TreeNeighborhoodContourEvents.lean` | trimmed: kept 2 of 2 declarations |
| `LRPlanarity/TreeNeighborhoodContourForest.lean` | trimmed: kept 4 of 4 declarations |
| `LRPlanarity/TreeNeighborhoodContourMultiplicity.lean` | trimmed: kept 2 of 2 declarations |
| `LRPlanarity/TreeNeighborhoodContourRecursion.lean` | trimmed: kept 4 of 4 declarations |
| `LRPlanarity/TreeNeighborhoodContourSplice.lean` | trimmed: kept 2 of 2 declarations |
| `LRPlanarity/TreeNeighborhoodDirections.lean` | trimmed: kept 3 of 3 declarations |
| `LRPlanarity/TreeNeighborhoodDrawingPolygons.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodDrawingStrips.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodFacets.lean` | trimmed: kept 4 of 4 declarations |
| `LRPlanarity/TreeNeighborhoodForest.lean` | trimmed: kept 3 of 4 declarations |
| `LRPlanarity/TreeNeighborhoodGluing.lean` | trimmed: kept 2 of 2 declarations |
| `LRPlanarity/TreeNeighborhoodInteriors.lean` | trimmed: kept 4 of 4 declarations |
| `LRPlanarity/TreeNeighborhoodLeafGeometry.lean` | trimmed: kept 2 of 2 declarations |
| `LRPlanarity/TreeNeighborhoodLeafOrder.lean` | trimmed: kept 6 of 6 declarations |
| `LRPlanarity/TreeNeighborhoodMarkedComponent.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodMarkedLeaf.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodMarkedSplice.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodMarkedTree.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodMarkerGeometry.lean` | trimmed: kept 6 of 6 declarations |
| `LRPlanarity/TreeNeighborhoodOrderedSplice.lean` | trimmed: kept 2 of 2 declarations |
| `LRPlanarity/TreeNeighborhoodParentContour.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodParentFamily.lean` | trimmed: kept 3 of 3 declarations |
| `LRPlanarity/TreeNeighborhoodParentTubes.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodPartialContour.lean` | trimmed: kept 4 of 6 declarations |
| `LRPlanarity/TreeNeighborhoodPartialEvents.lean` | trimmed: kept 5 of 6 declarations |
| `LRPlanarity/TreeNeighborhoodPathPorts.lean` | trimmed: kept 3 of 4 declarations |
| `LRPlanarity/TreeNeighborhoodPathTube.lean` | trimmed: kept 11 of 12 declarations |
| `LRPlanarity/TreeNeighborhoodPathTubeDisc.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodPathTubeInterior.lean` | trimmed: kept 4 of 4 declarations |
| `LRPlanarity/TreeNeighborhoodPathTubeSeparation.lean` | trimmed: kept 2 of 2 declarations |
| `LRPlanarity/TreeNeighborhoodPlacement.lean` | trimmed: kept 5 of 6 declarations |
| `LRPlanarity/TreeNeighborhoodPolygonalComponent.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodPolygons.lean` | trimmed: kept 10 of 10 declarations |
| `LRPlanarity/TreeNeighborhoodPorts.lean` | trimmed: kept 4 of 5 declarations |
| `LRPlanarity/TreeNeighborhoodRootMarkers.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodStripCoordinates.lean` | trimmed: kept 6 of 7 declarations |
| `LRPlanarity/TreeNeighborhoodStripSeparation.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodStrips.lean` | trimmed: kept 13 of 16 declarations |
| `LRPlanarity/TreeNeighborhoodSubdividedContour.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodSubdivision.lean` | trimmed: kept 2 of 2 declarations |
| `LRPlanarity/TreeNeighborhoodSubdivisionPaths.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodSubdivisionSeparation.lean` | trimmed: kept 3 of 3 declarations |
| `LRPlanarity/TreeNeighborhoodSymmetricStrips.lean` | trimmed: kept 1 of 1 declarations |
| `LRPlanarity/TreeNeighborhoodTwoEnds.lean` | trimmed: kept 1 of 2 declarations |
| `LRPlanarity/TreeNeighborhoodUnion.lean` | trimmed: kept 3 of 3 declarations |
| `LRPlanarity/Trim.lean` | trimmed: kept 23 of 23 declarations |
| `Menger/SimpleGraph.lean` | trimmed: kept 21 of 21 declarations |
| `Statement.lean` | trimmed: kept 1 of 3 declarations |
| `Surface/ArcDisc.lean` | trimmed: kept 3 of 11 declarations |
| `Surface/ArcErase.lean` | trimmed: kept 16 of 21 declarations |
| `Surface/ArcInPath.lean` | trimmed: kept 10 of 10 declarations |
| `Surface/ArcPlane.lean` | trimmed: kept 7 of 7 declarations |
| `Surface/ArcTools.lean` | trimmed: kept 14 of 14 declarations |
| `Surface/Cap.lean` | trimmed: kept 3 of 17 declarations |
| `Surface/ChartCells.lean` | trimmed: kept 3 of 20 declarations |
| `Surface/Circle.lean` | trimmed: kept 29 of 59 declarations |
| `Surface/CrossCut.lean` | trimmed: kept 25 of 25 declarations |
| `Surface/Crossing.lean` | trimmed: kept 10 of 10 declarations |
| `Surface/Cuffs.lean` | trimmed: kept 5 of 10 declarations |
| `Surface/CutTree.lean` | trimmed: kept 16 of 16 declarations |
| `Surface/Defs.lean` | trimmed: kept 24 of 79 declarations |
| `Surface/DiscArcs.lean` | trimmed: kept 9 of 18 declarations |
| `Surface/DiscGrow.lean` | trimmed: kept 10 of 19 declarations |
| `Surface/DiscMerge.lean` | trimmed: kept 2 of 19 declarations |
| `Surface/DiscPolygon.lean` | trimmed: kept 1 of 5 declarations |
| `Surface/DiscUnion.lean` | trimmed: kept 8 of 10 declarations |
| `Surface/DiscsInSurface.lean` | trimmed: kept 3 of 7 declarations |
| `Surface/DomainHomeo.lean` | trimmed: kept 19 of 19 declarations |
| `Surface/DomainPair.lean` | trimmed: kept 12 of 12 declarations |
| `Surface/EdgeLens.lean` | trimmed: kept 14 of 16 declarations |
| `Surface/EdgeLoop.lean` | trimmed: kept 2 of 14 declarations |
| `Surface/Fan.lean` | trimmed: kept 1 of 9 declarations |
| `Surface/Gluing.lean` | trimmed: kept 2 of 9 declarations |
| `Surface/InvarianceOfDomain.lean` | trimmed: kept 9 of 9 declarations |
| `Surface/Jordan.lean` | trimmed: kept 1 of 10 declarations |
| `Surface/JordanDomain.lean` | trimmed: kept 9 of 9 declarations |
| `Surface/JordanPlane.lean` | trimmed: kept 25 of 25 declarations |
| `Surface/Lunes.lean` | trimmed: kept 12 of 70 declarations |
| `Surface/Mesh.lean` | trimmed: kept 8 of 8 declarations |
| `Surface/MeshLine.lean` | trimmed: kept 6 of 6 declarations |
| `Surface/OpenDisc.lean` | trimmed: kept 2 of 15 declarations |
| `Surface/PlaneDisc.lean` | trimmed: kept 20 of 27 declarations |
| `Surface/PlaneLog.lean` | trimmed: kept 17 of 18 declarations |
| `Surface/PlaneOrientation.lean` | trimmed: kept 11 of 57 declarations |
| `Surface/PlaneSeparation.lean` | trimmed: kept 10 of 11 declarations |
| `Surface/Schoenflies.lean` | trimmed: kept 16 of 18 declarations |
| `Surface/SphereDisc.lean` | trimmed: kept 1 of 24 declarations |
| `Surface/SurfaceGraph.lean` | trimmed: kept 9 of 17 declarations |
| `Surface/TopologyStatements.lean` | trimmed: kept 5 of 42 declarations |
| `Surface/TriPath.lean` | trimmed: kept 3 of 3 declarations |
| `Surface/Triangulate.lean` | trimmed: kept 1 of 9 declarations |

</details>

## openai/math

[https://github.com/openai/math](https://github.com/openai/math) at [`0a7d702ba75db81ba09de7600adeefcd637588c1`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `lean/OAI/Computability/QuantumFactoring/BitStackAdder.lean` | `OAI/Computability/QuantumFactoring/BitStackAdder.lean` | No | trimmed: kept 22 of 22 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackBasicProcedures.lean` | `OAI/Computability/QuantumFactoring/BitStackBasicProcedures.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackBinaryBasics.lean` | `OAI/Computability/QuantumFactoring/BitStackBinaryBasics.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackBooleans.lean` | `OAI/Computability/QuantumFactoring/BitStackBooleans.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackChoice.lean` | `OAI/Computability/QuantumFactoring/BitStackChoice.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackComposition.lean` | `OAI/Computability/QuantumFactoring/BitStackComposition.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackConstants.lean` | `OAI/Computability/QuantumFactoring/BitStackConstants.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackDivision.lean` | `OAI/Computability/QuantumFactoring/BitStackDivision.lean` | No | trimmed: kept 16 of 16 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackFold.lean` | `OAI/Computability/QuantumFactoring/BitStackFold.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackFrames.lean` | `OAI/Computability/QuantumFactoring/BitStackFrames.lean` | No | trimmed: kept 12 of 13 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackGCD.lean` | `OAI/Computability/QuantumFactoring/BitStackGCD.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackIncrement.lean` | `OAI/Computability/QuantumFactoring/BitStackIncrement.lean` | No | trimmed: kept 12 of 13 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackIntegers.lean` | `OAI/Computability/QuantumFactoring/BitStackIntegers.lean` | No | trimmed: kept 18 of 18 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackIteration.lean` | `OAI/Computability/QuantumFactoring/BitStackIteration.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackListCode.lean` | `OAI/Computability/QuantumFactoring/BitStackListCode.lean` | No | trimmed: kept 14 of 15 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackListFold.lean` | `OAI/Computability/QuantumFactoring/BitStackListFold.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackListIndex.lean` | `OAI/Computability/QuantumFactoring/BitStackListIndex.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackListLength.lean` | `OAI/Computability/QuantumFactoring/BitStackListLength.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackListOps.lean` | `OAI/Computability/QuantumFactoring/BitStackListOps.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackLists.lean` | `OAI/Computability/QuantumFactoring/BitStackLists.lean` | No | trimmed: kept 7 of 8 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackMultiplier.lean` | `OAI/Computability/QuantumFactoring/BitStackMultiplier.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackNaturals.lean` | `OAI/Computability/QuantumFactoring/BitStackNaturals.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackProcedures.lean` | `OAI/Computability/QuantumFactoring/BitStackProcedures.lean` | No | trimmed: kept 3 of 5 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackProducts.lean` | `OAI/Computability/QuantumFactoring/BitStackProducts.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackPrograms.lean` | `OAI/Computability/QuantumFactoring/BitStackPrograms.lean` | No | trimmed: kept 4 of 21 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackQuotation.lean` | `OAI/Computability/QuantumFactoring/BitStackQuotation.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackRationalDivision.lean` | `OAI/Computability/QuantumFactoring/BitStackRationalDivision.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackRationalFloor.lean` | `OAI/Computability/QuantumFactoring/BitStackRationalFloor.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackRationals.lean` | `OAI/Computability/QuantumFactoring/BitStackRationals.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackRelabel.lean` | `OAI/Computability/QuantumFactoring/BitStackRelabel.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackSubtractor.lean` | `OAI/Computability/QuantumFactoring/BitStackSubtractor.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackSums.lean` | `OAI/Computability/QuantumFactoring/BitStackSums.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackTabulate.lean` | `OAI/Computability/QuantumFactoring/BitStackTabulate.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackUnary.lean` | `OAI/Computability/QuantumFactoring/BitStackUnary.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Computability/QuantumFactoring/BitStackWords.lean` | `OAI/Computability/QuantumFactoring/BitStackWords.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Computability/QuantumFactoring/Procedure.lean` | `OAI/Computability/QuantumFactoring/Procedure.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Computability/QuantumFactoring/ProcedureFurther.lean` | `OAI/Computability/QuantumFactoring/ProcedureFurther.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/AddressHorner.lean` | `OAI/Optimization/LinearProgramming/BitRAM/AddressHorner.lean` | No | trimmed: kept 12 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/Boot.lean` | `OAI/Optimization/LinearProgramming/BitRAM/Boot.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/ConfiguredEntry.lean` | `OAI/Optimization/LinearProgramming/BitRAM/ConfiguredEntry.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/Dispatch.lean` | `OAI/Optimization/LinearProgramming/BitRAM/Dispatch.lean` | No | trimmed: kept 10 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/DispatchCompiler.lean` | `OAI/Optimization/LinearProgramming/BitRAM/DispatchCompiler.lean` | No | trimmed: kept 4 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/DispatchFrame.lean` | `OAI/Optimization/LinearProgramming/BitRAM/DispatchFrame.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/DispatchLoop.lean` | `OAI/Optimization/LinearProgramming/BitRAM/DispatchLoop.lean` | No | trimmed: kept 4 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/DispatchPrefix.lean` | `OAI/Optimization/LinearProgramming/BitRAM/DispatchPrefix.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/DispatchPrefixFacts.lean` | `OAI/Optimization/LinearProgramming/BitRAM/DispatchPrefixFacts.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/DispatchResumable.lean` | `OAI/Optimization/LinearProgramming/BitRAM/DispatchResumable.lean` | No | trimmed: kept 10 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/DispatchResumeFrame.lean` | `OAI/Optimization/LinearProgramming/BitRAM/DispatchResumeFrame.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/DispatchSource.lean` | `OAI/Optimization/LinearProgramming/BitRAM/DispatchSource.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/FragmentControl.lean` | `OAI/Optimization/LinearProgramming/BitRAM/FragmentControl.lean` | No | trimmed: kept 9 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/FragmentFrame.lean` | `OAI/Optimization/LinearProgramming/BitRAM/FragmentFrame.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/FragmentLoop.lean` | `OAI/Optimization/LinearProgramming/BitRAM/FragmentLoop.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/Heap.lean` | `OAI/Optimization/LinearProgramming/BitRAM/Heap.lean` | No | trimmed: kept 30 of 31 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/HeapAccess.lean` | `OAI/Optimization/LinearProgramming/BitRAM/HeapAccess.lean` | No | trimmed: kept 8 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/HeapPush.lean` | `OAI/Optimization/LinearProgramming/BitRAM/HeapPush.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/HistoryMonotone.lean` | `OAI/Optimization/LinearProgramming/BitRAM/HistoryMonotone.lean` | No | trimmed: kept 9 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/IndexScript.lean` | `OAI/Optimization/LinearProgramming/BitRAM/IndexScript.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/NativeInstall.lean` | `OAI/Optimization/LinearProgramming/BitRAM/NativeInstall.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/NativeLinked.lean` | `OAI/Optimization/LinearProgramming/BitRAM/NativeLinked.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/NativeMetadataEffect.lean` | `OAI/Optimization/LinearProgramming/BitRAM/NativeMetadataEffect.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/NativePending.lean` | `OAI/Optimization/LinearProgramming/BitRAM/NativePending.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/NativePriceEpoch.lean` | `OAI/Optimization/LinearProgramming/BitRAM/NativePriceEpoch.lean` | No | trimmed: kept 8 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/NativePriceFields.lean` | `OAI/Optimization/LinearProgramming/BitRAM/NativePriceFields.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/NativePriceRange.lean` | `OAI/Optimization/LinearProgramming/BitRAM/NativePriceRange.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/NativeService.lean` | `OAI/Optimization/LinearProgramming/BitRAM/NativeService.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/Ops.lean` | `OAI/Optimization/LinearProgramming/BitRAM/Ops.lean` | No | trimmed: kept 15 of 19 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/PacketLayout.lean` | `OAI/Optimization/LinearProgramming/BitRAM/PacketLayout.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/PacketWrite.lean` | `OAI/Optimization/LinearProgramming/BitRAM/PacketWrite.lean` | No | trimmed: kept 12 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/ReachablePrice.lean` | `OAI/Optimization/LinearProgramming/BitRAM/ReachablePrice.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/Receive.lean` | `OAI/Optimization/LinearProgramming/BitRAM/Receive.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/ReceiveBody.lean` | `OAI/Optimization/LinearProgramming/BitRAM/ReceiveBody.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/ReceiveInput.lean` | `OAI/Optimization/LinearProgramming/BitRAM/ReceiveInput.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/ReceiveLoop.lean` | `OAI/Optimization/LinearProgramming/BitRAM/ReceiveLoop.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/ReceiveReply.lean` | `OAI/Optimization/LinearProgramming/BitRAM/ReceiveReply.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/BitRAM/ServiceRaw.lean` | `OAI/Optimization/LinearProgramming/BitRAM/ServiceRaw.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/AdaptiveRequests.lean` | `OAI/Optimization/LinearProgramming/Compression/AdaptiveRequests.lean` | No | trimmed: kept 10 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/AddressCapacity.lean` | `OAI/Optimization/LinearProgramming/Compression/AddressCapacity.lean` | No | trimmed: kept 11 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/AffineRAM.lean` | `OAI/Optimization/LinearProgramming/Compression/AffineRAM.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/AffineRAMInput.lean` | `OAI/Optimization/LinearProgramming/Compression/AffineRAMInput.lean` | No | trimmed: kept 8 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/AffineRows.lean` | `OAI/Optimization/LinearProgramming/Compression/AffineRows.lean` | No | trimmed: kept 20 of 20 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/AffineValue.lean` | `OAI/Optimization/LinearProgramming/Compression/AffineValue.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/AllSmallCacheCall.lean` | `OAI/Optimization/LinearProgramming/Compression/AllSmallCacheCall.lean` | No | trimmed: kept 3 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/Basic.lean` | `OAI/Optimization/LinearProgramming/Compression/Basic.lean` | No | trimmed: kept 16 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryAddressDigits.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryAddressDigits.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryCanonical.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryCanonical.lean` | No | trimmed: kept 5 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryDivisionBlock.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryDivisionBlock.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryDivisionCore.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryDivisionCore.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryFramedReturn.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryFramedReturn.lean` | No | trimmed: kept 5 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryGCD.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryGCD.lean` | No | trimmed: kept 9 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryGCDConcrete.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryGCDConcrete.lean` | No | trimmed: kept 2 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryGCDRAM.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryGCDRAM.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryPacketParts.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryPacketParts.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryPacketPromote.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryPacketPromote.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryPublicDenominator.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryPublicDenominator.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryPublicEmit.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryPublicEmit.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryPublicLayout.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryPublicLayout.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryPublicNumerator.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryPublicNumerator.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryPublicWidth.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryPublicWidth.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryReducedScalars.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryReducedScalars.lean` | No | trimmed: kept 9 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryRestoreFrame.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryRestoreFrame.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinarySerialization.lean` | `OAI/Optimization/LinearProgramming/Compression/BinarySerialization.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryUnpackCounter.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryUnpackCounter.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryUnpackHeader.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryUnpackHeader.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryUnpackLayout.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryUnpackLayout.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryUnpackStage.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryUnpackStage.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryUnpackWords.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryUnpackWords.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryWidthRAM.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryWidthRAM.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryWireAdapter.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryWireAdapter.lean` | No | trimmed: kept 5 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryWireComponents.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryWireComponents.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryWireLinked.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryWireLinked.lean` | No | trimmed: kept 6 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BinaryWireTags.lean` | `OAI/Optimization/LinearProgramming/Compression/BinaryWireTags.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BitBudget.lean` | `OAI/Optimization/LinearProgramming/Compression/BitBudget.lean` | No | trimmed: kept 27 of 28 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/BlockFootprint.lean` | `OAI/Optimization/LinearProgramming/Compression/BlockFootprint.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/Bound.lean` | `OAI/Optimization/LinearProgramming/Compression/Bound.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/CachePadBounds.lean` | `OAI/Optimization/LinearProgramming/Compression/CachePadBounds.lean` | No | trimmed: kept 1 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/CachedForms.lean` | `OAI/Optimization/LinearProgramming/Compression/CachedForms.lean` | No | trimmed: kept 2 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/CachedSign.lean` | `OAI/Optimization/LinearProgramming/Compression/CachedSign.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/CallableCapacityTerm.lean` | `OAI/Optimization/LinearProgramming/Compression/CallableCapacityTerm.lean` | No | trimmed: kept 4 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/CallableDirectProxy.lean` | `OAI/Optimization/LinearProgramming/Compression/CallableDirectProxy.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/CallableProxyOffset.lean` | `OAI/Optimization/LinearProgramming/Compression/CallableProxyOffset.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/CallableQueryBound.lean` | `OAI/Optimization/LinearProgramming/Compression/CallableQueryBound.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/CallableReentrantOffset.lean` | `OAI/Optimization/LinearProgramming/Compression/CallableReentrantOffset.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/CallableReentrantProxy.lean` | `OAI/Optimization/LinearProgramming/Compression/CallableReentrantProxy.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/CircuitMachine.lean` | `OAI/Optimization/LinearProgramming/Compression/CircuitMachine.lean` | No | trimmed: kept 2 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/Commit.lean` | `OAI/Optimization/LinearProgramming/Compression/Commit.lean` | No | trimmed: kept 5 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/CommitCap.lean` | `OAI/Optimization/LinearProgramming/Compression/CommitCap.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/CommitOracle.lean` | `OAI/Optimization/LinearProgramming/Compression/CommitOracle.lean` | No | trimmed: kept 3 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/CommitProgram.lean` | `OAI/Optimization/LinearProgramming/Compression/CommitProgram.lean` | No | trimmed: kept 5 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/CommitQueryCost.lean` | `OAI/Optimization/LinearProgramming/Compression/CommitQueryCost.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ComputedEpoch.lean` | `OAI/Optimization/LinearProgramming/Compression/ComputedEpoch.lean` | No | trimmed: kept 4 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ComputedProxyOperands.lean` | `OAI/Optimization/LinearProgramming/Compression/ComputedProxyOperands.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/Counting.lean` | `OAI/Optimization/LinearProgramming/Compression/Counting.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/DetCircuit.lean` | `OAI/Optimization/LinearProgramming/Compression/DetCircuit.lean` | No | trimmed: kept 12 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/DetRamBits.lean` | `OAI/Optimization/LinearProgramming/Compression/DetRamBits.lean` | No | trimmed: kept 1 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/Determinants.lean` | `OAI/Optimization/LinearProgramming/Compression/Determinants.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/DyadicCallable.lean` | `OAI/Optimization/LinearProgramming/Compression/DyadicCallable.lean` | No | trimmed: kept 2 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/Elimination.lean` | `OAI/Optimization/LinearProgramming/Compression/Elimination.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/Epoch.lean` | `OAI/Optimization/LinearProgramming/Compression/Epoch.lean` | No | trimmed: kept 7 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/Fiber.lean` | `OAI/Optimization/LinearProgramming/Compression/Fiber.lean` | No | trimmed: kept 11 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/FiberProjection.lean` | `OAI/Optimization/LinearProgramming/Compression/FiberProjection.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/GeneratorInsertState.lean` | `OAI/Optimization/LinearProgramming/Compression/GeneratorInsertState.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/GeneratorMove.lean` | `OAI/Optimization/LinearProgramming/Compression/GeneratorMove.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/GeneratorShift.lean` | `OAI/Optimization/LinearProgramming/Compression/GeneratorShift.lean` | No | trimmed: kept 14 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/IngressCore.lean` | `OAI/Optimization/LinearProgramming/Compression/IngressCore.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/IngressIndex.lean` | `OAI/Optimization/LinearProgramming/Compression/IngressIndex.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/IngressPointers.lean` | `OAI/Optimization/LinearProgramming/Compression/IngressPointers.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/IngressPrefix.lean` | `OAI/Optimization/LinearProgramming/Compression/IngressPrefix.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/IngressTail.lean` | `OAI/Optimization/LinearProgramming/Compression/IngressTail.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerClock.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerClock.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerControl.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerControl.lean` | No | trimmed: kept 18 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerCoordinates.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerCoordinates.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerCostEnvelope.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerCostEnvelope.lean` | No | trimmed: kept 13 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerGraph.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerGraph.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerMachine.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerMachine.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerNative.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerNative.lean` | No | trimmed: kept 1 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerNativeInput.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerNativeInput.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerNativeRound.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerNativeRound.lean` | No | trimmed: kept 1 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerNativeSemantics.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerNativeSemantics.lean` | No | trimmed: kept 11 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerNativeWords.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerNativeWords.lean` | No | trimmed: kept 9 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerPackets.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerPackets.lean` | No | trimmed: kept 21 of 21 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerParameterSize.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerParameterSize.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerPhases.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerPhases.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerRAMAdapter.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerRAMAdapter.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerRoundRows.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerRoundRows.lean` | No | trimmed: kept 17 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerSession.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerSession.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerSessionGraph.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerSessionGraph.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerSessionRound.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerSessionRound.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerSessionSizes.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerSessionSizes.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerSessionTransport.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerSessionTransport.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerValueSizes.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerValueSizes.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerVectors.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerVectors.lean` | No | trimmed: kept 22 of 22 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/InnerWire.lean` | `OAI/Optimization/LinearProgramming/Compression/InnerWire.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/Mass.lean` | `OAI/Optimization/LinearProgramming/Compression/Mass.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MetadataDivide.lean` | `OAI/Optimization/LinearProgramming/Compression/MetadataDivide.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MetadataFinish.lean` | `OAI/Optimization/LinearProgramming/Compression/MetadataFinish.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MetadataInput.lean` | `OAI/Optimization/LinearProgramming/Compression/MetadataInput.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MetadataNat.lean` | `OAI/Optimization/LinearProgramming/Compression/MetadataNat.lean` | Yes | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MetadataPacket.lean` | `OAI/Optimization/LinearProgramming/Compression/MetadataPacket.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MetadataRepeat.lean` | `OAI/Optimization/LinearProgramming/Compression/MetadataRepeat.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MetadataStart.lean` | `OAI/Optimization/LinearProgramming/Compression/MetadataStart.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorAssignments.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorAssignments.lean` | Yes | trimmed: kept 10 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorBatch.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorBatch.lean` | No | trimmed: kept 1 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorBatchBounds.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorBatchBounds.lean` | No | trimmed: kept 2 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorBatchHeader.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorBatchHeader.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorBatchLoop.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorBatchLoop.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorDetBounds.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorDetBounds.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorDetFrame.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorDetFrame.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorDetRAM.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorDetRAM.lean` | No | trimmed: kept 4 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorDetSetup.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorDetSetup.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorIndex.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorIndex.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorLoad.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorLoad.lean` | No | trimmed: kept 15 of 21 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorLoadCell.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorLoadCell.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorLoadData.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorLoadData.lean` | No | trimmed: kept 16 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorLoadInput.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorLoadInput.lean` | No | trimmed: kept 3 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorNative.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorNative.lean` | Yes | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorOrder.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorOrder.lean` | No | trimmed: kept 5 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorProxyCache.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorProxyCache.lean` | No | trimmed: kept 9 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheAllocate.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheAllocate.lean` | No | trimmed: kept 12 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheBits.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheBits.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheCall.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheCall.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheComplexity.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheComplexity.lean` | No | trimmed: kept 4 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheFromPositive.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheFromPositive.lean` | No | trimmed: kept 6 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheLayout.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheLayout.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorProxyCachePlan.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorProxyCachePlan.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorProxyCachePrepare.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorProxyCachePrepare.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheScale.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheScale.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheStart.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheStart.lean` | No | trimmed: kept 2 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheStore.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheStore.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheVisit.lean` | `OAI/Optimization/LinearProgramming/Compression/MinorProxyCacheVisit.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/NativeCache.lean` | `OAI/Optimization/LinearProgramming/Compression/NativeCache.lean` | No | trimmed: kept 8 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/NumericMinorROM.lean` | `OAI/Optimization/LinearProgramming/Compression/NumericMinorROM.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/NumericROMBounds.lean` | `OAI/Optimization/LinearProgramming/Compression/NumericROMBounds.lean` | No | trimmed: kept 17 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/NumericROMCore.lean` | `OAI/Optimization/LinearProgramming/Compression/NumericROMCore.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/NumericROMLogic.lean` | `OAI/Optimization/LinearProgramming/Compression/NumericROMLogic.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/NumericROMPorts.lean` | `OAI/Optimization/LinearProgramming/Compression/NumericROMPorts.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/NumericROMScatter.lean` | `OAI/Optimization/LinearProgramming/Compression/NumericROMScatter.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/NumericROMSetup.lean` | `OAI/Optimization/LinearProgramming/Compression/NumericROMSetup.lean` | No | trimmed: kept 17 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/OfflineBudget.lean` | `OAI/Optimization/LinearProgramming/Compression/OfflineBudget.lean` | No | trimmed: kept 4 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/Online.lean` | `OAI/Optimization/LinearProgramming/Compression/Online.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ParameterPolynomialRAM.lean` | `OAI/Optimization/LinearProgramming/Compression/ParameterPolynomialRAM.lean` | No | trimmed: kept 22 of 35 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ParameterPowerRAM.lean` | `OAI/Optimization/LinearProgramming/Compression/ParameterPowerRAM.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ParameterRAM.lean` | `OAI/Optimization/LinearProgramming/Compression/ParameterRAM.lean` | No | trimmed: kept 20 of 35 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PhysicalRestart.lean` | `OAI/Optimization/LinearProgramming/Compression/PhysicalRestart.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PhysicalRestartCode.lean` | `OAI/Optimization/LinearProgramming/Compression/PhysicalRestartCode.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PowerBits.lean` | `OAI/Optimization/LinearProgramming/Compression/PowerBits.lean` | No | trimmed: kept 8 of 27 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PowerPairCaller.lean` | `OAI/Optimization/LinearProgramming/Compression/PowerPairCaller.lean` | No | trimmed: kept 2 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PowerPairData.lean` | `OAI/Optimization/LinearProgramming/Compression/PowerPairData.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PowerPairPacking.lean` | `OAI/Optimization/LinearProgramming/Compression/PowerPairPacking.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PowerPairPackingRational.lean` | `OAI/Optimization/LinearProgramming/Compression/PowerPairPackingRational.lean` | No | trimmed: kept 1 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PowerPairPackingRun.lean` | `OAI/Optimization/LinearProgramming/Compression/PowerPairPackingRun.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PowerPairWords.lean` | `OAI/Optimization/LinearProgramming/Compression/PowerPairWords.lean` | No | trimmed: kept 19 of 19 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PowerTape.lean` | `OAI/Optimization/LinearProgramming/Compression/PowerTape.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PowerTapeBuild.lean` | `OAI/Optimization/LinearProgramming/Compression/PowerTapeBuild.lean` | No | trimmed: kept 6 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PowerTapeCombined.lean` | `OAI/Optimization/LinearProgramming/Compression/PowerTapeCombined.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PowerTapeEncoder.lean` | `OAI/Optimization/LinearProgramming/Compression/PowerTapeEncoder.lean` | No | trimmed: kept 43 of 46 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PowerTapeRAM.lean` | `OAI/Optimization/LinearProgramming/Compression/PowerTapeRAM.lean` | No | trimmed: kept 55 of 63 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PreparedWindow.lean` | `OAI/Optimization/LinearProgramming/Compression/PreparedWindow.lean` | No | trimmed: kept 10 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProcessRefinement.lean` | `OAI/Optimization/LinearProgramming/Compression/ProcessRefinement.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/Projection.lean` | `OAI/Optimization/LinearProgramming/Compression/Projection.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProjectionAffineHeight.lean` | `OAI/Optimization/LinearProgramming/Compression/ProjectionAffineHeight.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProjectionCramer.lean` | `OAI/Optimization/LinearProgramming/Compression/ProjectionCramer.lean` | No | trimmed: kept 6 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProjectionCuts.lean` | `OAI/Optimization/LinearProgramming/Compression/ProjectionCuts.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProjectionOutputBits.lean` | `OAI/Optimization/LinearProgramming/Compression/ProjectionOutputBits.lean` | No | trimmed: kept 2 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProjectionRational.lean` | `OAI/Optimization/LinearProgramming/Compression/ProjectionRational.lean` | No | trimmed: kept 7 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProjectionSmallPoint.lean` | `OAI/Optimization/LinearProgramming/Compression/ProjectionSmallPoint.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProjectionVertex.lean` | `OAI/Optimization/LinearProgramming/Compression/ProjectionVertex.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/Proxy.lean` | `OAI/Optimization/LinearProgramming/Compression/Proxy.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyBoundedRun.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyBoundedRun.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyBounds.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyBounds.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyCacheCounters.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyCacheCounters.lean` | No | trimmed: kept 2 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyCachedBound.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyCachedBound.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyCost.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyCost.lean` | No | trimmed: kept 3 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyDriverMetadata.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyDriverMetadata.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyEvenCopy.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyEvenCopy.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyEvenDoubles.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyEvenDoubles.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyEvenInput.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyEvenInput.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyFieldNumerator.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyFieldNumerator.lean` | No | trimmed: kept 4 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyFuel.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyFuel.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyFuelCoefficients.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyFuelCoefficients.lean` | No | trimmed: kept 13 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyFuelQueries.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyFuelQueries.lean` | No | trimmed: kept 3 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyGridBits.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyGridBits.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyHomogeneousFuel.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyHomogeneousFuel.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyInputMove.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyInputMove.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyKernelLayout.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyKernelLayout.lean` | No | trimmed: kept 1 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyLiteralMachine.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyLiteralMachine.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyMantissaBits.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyMantissaBits.lean` | No | trimmed: kept 8 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyMantissaProgram.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyMantissaProgram.lean` | No | trimmed: kept 12 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyMemory.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyMemory.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyNormalHeader.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyNormalHeader.lean` | No | trimmed: kept 11 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyNumericCache.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyNumericCache.lean` | No | trimmed: kept 7 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyNumericComplexity.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyNumericComplexity.lean` | No | trimmed: kept 8 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyOffsetMachine.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyOffsetMachine.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyOracle.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyOracle.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyPowerOperands.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyPowerOperands.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyPrepared.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyPrepared.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyProgram.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyProgram.lean` | No | trimmed: kept 55 of 58 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyProgramBits.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyProgramBits.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyProgramFrame.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyProgramFrame.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyProgramSpec.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyProgramSpec.lean` | Yes | trimmed: kept 2 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyQueryRAM.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyQueryRAM.lean` | No | trimmed: kept 3 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyRange.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyRange.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyRangeBits.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyRangeBits.lean` | No | trimmed: kept 1 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyRangeFootprint.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyRangeFootprint.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyRangeFrame.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyRangeFrame.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyRangeMachine.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyRangeMachine.lean` | No | trimmed: kept 18 of 21 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyRangeSafety.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyRangeSafety.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyRangeSafetySteps.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyRangeSafetySteps.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyReadFootprint.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyReadFootprint.lean` | No | trimmed: kept 39 of 39 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyRegisterBits.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyRegisterBits.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyRelocation.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyRelocation.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyResidentCode.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyResidentCode.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyResidentControls.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyResidentControls.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyResidentEncode.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyResidentEncode.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyResidentInstall.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyResidentInstall.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyResidentInstallCore.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyResidentInstallCore.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyResidentLayout.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyResidentLayout.lean` | No | trimmed: kept 11 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyResidentLoop.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyResidentLoop.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxyResidentRow.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxyResidentRow.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxySeries.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxySeries.lean` | No | trimmed: kept 22 of 23 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxySeriesBits.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxySeriesBits.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxySeriesCost.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxySeriesCost.lean` | No | trimmed: kept 13 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxySeriesOperandBits.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxySeriesOperandBits.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ProxySpliceFrame.lean` | `OAI/Optimization/LinearProgramming/Compression/ProxySpliceFrame.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PublicPolicy.lean` | `OAI/Optimization/LinearProgramming/Compression/PublicPolicy.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/PublicTransport.lean` | `OAI/Optimization/LinearProgramming/Compression/PublicTransport.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RationalMinorSize.lean` | `OAI/Optimization/LinearProgramming/Compression/RationalMinorSize.lean` | No | trimmed: kept 7 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ReplyBits.lean` | `OAI/Optimization/LinearProgramming/Compression/ReplyBits.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/Representatives.lean` | `OAI/Optimization/LinearProgramming/Compression/Representatives.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/Request.lean` | `OAI/Optimization/LinearProgramming/Compression/Request.lean` | No | trimmed: kept 17 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestAlgorithm.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestAlgorithm.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestBasis.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestBasis.lean` | No | trimmed: kept 16 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestDyadic.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestDyadic.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestDyadicBudget.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestDyadicBudget.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestFamily.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestFamily.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestGraphDyadicProbe.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestGraphDyadicProbe.lean` | No | trimmed: kept 7 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestGraphExecution.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestGraphExecution.lean` | No | trimmed: kept 4 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestGraphGrid.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestGraphGrid.lean` | No | trimmed: kept 23 of 23 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestGraphInputSize.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestGraphInputSize.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestGraphNative.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestGraphNative.lean` | No | trimmed: kept 2 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestGraphPaper.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestGraphPaper.lean` | No | trimmed: kept 1 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestGraphPrepare.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestGraphPrepare.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestGraphProbe.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestGraphProbe.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestGraphRounding.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestGraphRounding.lean` | No | trimmed: kept 2 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestGraphScreen.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestGraphScreen.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestGraphTable.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestGraphTable.lean` | No | trimmed: kept 17 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestGrid.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestGrid.lean` | No | trimmed: kept 9 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestIndex.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestIndex.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestNative.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestNative.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestNativeRAM.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestNativeRAM.lean` | No | trimmed: kept 3 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestProbeClock.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestProbeClock.lean` | No | trimmed: kept 7 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestProbeDialogue.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestProbeDialogue.lean` | No | trimmed: kept 16 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestProbeSession.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestProbeSession.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestProxy.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestProxy.lean` | No | trimmed: kept 5 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestQueries.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestQueries.lean` | No | trimmed: kept 1 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestScreenCorrespondence.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestScreenCorrespondence.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestScreenData.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestScreenData.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RequestSize.lean` | `OAI/Optimization/LinearProgramming/Compression/RequestSize.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/RoundingBudgets.lean` | `OAI/Optimization/LinearProgramming/Compression/RoundingBudgets.lean` | No | trimmed: kept 27 of 33 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ScalarPowerDigits.lean` | `OAI/Optimization/LinearProgramming/Compression/ScalarPowerDigits.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ScalarPowerMarkers.lean` | `OAI/Optimization/LinearProgramming/Compression/ScalarPowerMarkers.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ScalarPowerToken.lean` | `OAI/Optimization/LinearProgramming/Compression/ScalarPowerToken.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ScalarPowerWidth.lean` | `OAI/Optimization/LinearProgramming/Compression/ScalarPowerWidth.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/Separation.lean` | `OAI/Optimization/LinearProgramming/Compression/Separation.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SeparationBasic.lean` | `OAI/Optimization/LinearProgramming/Compression/SeparationBasic.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SeparationDominance.lean` | `OAI/Optimization/LinearProgramming/Compression/SeparationDominance.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SeparationLogs.lean` | `OAI/Optimization/LinearProgramming/Compression/SeparationLogs.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceAddressPlan.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceAddressPlan.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceBound.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceBound.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceBranch.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceBranch.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceBudget.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceBudget.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceCandidateDet.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceCandidateDet.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceCanonicalIndex.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceCanonicalIndex.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceCanonicalWords.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceCanonicalWords.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceClean.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceClean.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceClearAddress.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceClearAddress.lean` | No | trimmed: kept 19 of 19 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceCommitGenerator.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceCommitGenerator.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceContract.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceContract.lean` | Yes | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceCopy.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceCopy.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceDecision.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceDecision.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceDetHeader.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceDetHeader.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceDetHeaderTransfer.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceDetHeaderTransfer.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceDetLayout.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceDetLayout.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceDetPointers.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceDetPointers.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceFrame.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceFrame.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceGather.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceGather.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceGatherLoop.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceGatherLoop.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceGatherPointers.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceGatherPointers.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceGeneratorLookup.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceGeneratorLookup.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceGeneratorTable.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceGeneratorTable.lean` | No | trimmed: kept 16 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceHistory.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceHistory.lean` | No | trimmed: kept 8 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceImplementation.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceImplementation.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceIngress.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceIngress.lean` | No | trimmed: kept 5 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceInit.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceInit.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceInspect.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceInspect.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceInspectBounds.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceInspectBounds.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceInspectGather.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceInspectGather.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceInspectNative.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceInspectNative.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceInspectProgram.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceInspectProgram.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceInspected.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceInspected.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceInvoke.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceInvoke.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceLookupProgram.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceLookupProgram.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceMagnitudeView.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceMagnitudeView.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceNumericSpec.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceNumericSpec.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceParameters.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceParameters.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServicePosition.lean` | `OAI/Optimization/LinearProgramming/Compression/ServicePosition.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServicePost.lean` | `OAI/Optimization/LinearProgramming/Compression/ServicePost.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServicePrepare.lean` | `OAI/Optimization/LinearProgramming/Compression/ServicePrepare.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServicePrepareProgram.lean` | `OAI/Optimization/LinearProgramming/Compression/ServicePrepareProgram.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceProgram.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceProgram.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceReadHeader.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceReadHeader.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceResources.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceResources.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceReturn.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceReturn.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceSave.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceSave.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceSimulation.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceSimulation.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceSlotCompare.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceSlotCompare.lean` | Yes | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceSlotCursor.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceSlotCursor.lean` | No | trimmed: kept 12 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceSlotLex.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceSlotLex.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceSlotMoves.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceSlotMoves.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceSlotPair.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceSlotPair.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceSlotScan.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceSlotScan.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceSlotWarm.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceSlotWarm.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceSlotWord.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceSlotWord.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceStageArray.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceStageArray.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceStageSlot.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceStageSlot.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceStageSlotBlock.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceStageSlotBlock.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceStart.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceStart.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceState.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceState.lean` | No | trimmed: kept 7 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceTableAddress.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceTableAddress.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceTableInsert.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceTableInsert.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceTableInsertMoves.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceTableInsertMoves.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceTableOrder.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceTableOrder.lean` | No | trimmed: kept 8 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceTableScan.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceTableScan.lean` | Yes | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/ServiceTheorem.lean` | `OAI/Optimization/LinearProgramming/Compression/ServiceTheorem.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireAddressEnvelope.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireAddressEnvelope.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireBounds.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireBounds.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireCached.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireCached.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireCallback.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireCallback.lean` | No | trimmed: kept 7 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireCallerBound.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireCallerBound.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireCost.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireCost.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireField.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireField.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireHighShell.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireHighShell.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireImplements.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireImplements.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireInitialResident.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireInitialResident.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireInitialResidentBound.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireInitialResidentBound.lean` | No | trimmed: kept 11 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireInitialResidentTerms.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireInitialResidentTerms.lean` | No | trimmed: kept 16 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireInvoke.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireInvoke.lean` | No | trimmed: kept 2 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireNumericFootprint.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireNumericFootprint.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireNumericService.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireNumericService.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireOuterJob.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireOuterJob.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireOuterNormalize.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireOuterNormalize.lean` | No | trimmed: kept 10 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireOuterStage.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireOuterStage.lean` | No | trimmed: kept 9 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWirePolynomial.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWirePolynomial.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWirePorts.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWirePorts.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireProtocol.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireProtocol.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWirePublicPorts.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWirePublicPorts.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireRead.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireRead.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireRepeat.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireRepeat.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireReply.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireReply.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireResidentData.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireResidentData.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireResidentHigh.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireResidentHigh.lean` | No | trimmed: kept 2 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireResidentLow.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireResidentLow.lean` | No | trimmed: kept 14 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireReturnedShell.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireReturnedShell.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireReusable.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireReusable.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireRowWindow.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireRowWindow.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireService.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireService.lean` | No | trimmed: kept 2 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireShellFrames.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireShellFrames.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireTagProgram.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireTagProgram.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SignWireWindow.lean` | `OAI/Optimization/LinearProgramming/Compression/SignWireWindow.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/Signed.lean` | `OAI/Optimization/LinearProgramming/Compression/Signed.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SmallAffineMachine.lean` | `OAI/Optimization/LinearProgramming/Compression/SmallAffineMachine.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SmallProxy.lean` | `OAI/Optimization/LinearProgramming/Compression/SmallProxy.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SmallProxyCacheFrame.lean` | `OAI/Optimization/LinearProgramming/Compression/SmallProxyCacheFrame.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SmallProxyCachePack.lean` | `OAI/Optimization/LinearProgramming/Compression/SmallProxyCachePack.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SmallProxyPack.lean` | `OAI/Optimization/LinearProgramming/Compression/SmallProxyPack.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SmallProxyPackFramed.lean` | `OAI/Optimization/LinearProgramming/Compression/SmallProxyPackFramed.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SmallProxyPackHeader.lean` | `OAI/Optimization/LinearProgramming/Compression/SmallProxyPackHeader.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SmallProxyPackLane.lean` | `OAI/Optimization/LinearProgramming/Compression/SmallProxyPackLane.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SmallProxyRAM.lean` | `OAI/Optimization/LinearProgramming/Compression/SmallProxyRAM.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SmallProxyTapeLayout.lean` | `OAI/Optimization/LinearProgramming/Compression/SmallProxyTapeLayout.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SymbolicAddressLoops.lean` | `OAI/Optimization/LinearProgramming/Compression/SymbolicAddressLoops.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SymbolicAreas.lean` | `OAI/Optimization/LinearProgramming/Compression/SymbolicAreas.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SymbolicCacheFrame.lean` | `OAI/Optimization/LinearProgramming/Compression/SymbolicCacheFrame.lean` | No | trimmed: kept 1 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SymbolicPackingBounds.lean` | `OAI/Optimization/LinearProgramming/Compression/SymbolicPackingBounds.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SymbolicQueryCall.lean` | `OAI/Optimization/LinearProgramming/Compression/SymbolicQueryCall.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SymbolicQueryLayout.lean` | `OAI/Optimization/LinearProgramming/Compression/SymbolicQueryLayout.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SymbolicQueryTime.lean` | `OAI/Optimization/LinearProgramming/Compression/SymbolicQueryTime.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SymbolicResidentLayout.lean` | `OAI/Optimization/LinearProgramming/Compression/SymbolicResidentLayout.lean` | No | trimmed: kept 12 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SymbolicSerialize.lean` | `OAI/Optimization/LinearProgramming/Compression/SymbolicSerialize.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SymbolicWorkspaceAddress.lean` | `OAI/Optimization/LinearProgramming/Compression/SymbolicWorkspaceAddress.lean` | No | trimmed: kept 9 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/SymbolicWorkspaceAllocator.lean` | `OAI/Optimization/LinearProgramming/Compression/SymbolicWorkspaceAllocator.lean` | No | trimmed: kept 7 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/TaggedClock.lean` | `OAI/Optimization/LinearProgramming/Compression/TaggedClock.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/UniformBirdCell.lean` | `OAI/Optimization/LinearProgramming/Compression/UniformBirdCell.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/UniformBirdCellData.lean` | `OAI/Optimization/LinearProgramming/Compression/UniformBirdCellData.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/UniformBirdFinish.lean` | `OAI/Optimization/LinearProgramming/Compression/UniformBirdFinish.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/UniformBirdInput.lean` | `OAI/Optimization/LinearProgramming/Compression/UniformBirdInput.lean` | No | trimmed: kept 7 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/UniformBirdIterations.lean` | `OAI/Optimization/LinearProgramming/Compression/UniformBirdIterations.lean` | No | trimmed: kept 16 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/UniformBirdScan.lean` | `OAI/Optimization/LinearProgramming/Compression/UniformBirdScan.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/UniformBirdStage.lean` | `OAI/Optimization/LinearProgramming/Compression/UniformBirdStage.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/UniformBirdTerm.lean` | `OAI/Optimization/LinearProgramming/Compression/UniformBirdTerm.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/UniformDet.lean` | `OAI/Optimization/LinearProgramming/Compression/UniformDet.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/UniformDetFrame.lean` | `OAI/Optimization/LinearProgramming/Compression/UniformDetFrame.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Compression/UniformIndex.lean` | `OAI/Optimization/LinearProgramming/Compression/UniformIndex.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Contract/AppAnalysis.lean` | `OAI/Optimization/LinearProgramming/Contract/AppAnalysis.lean` | No | trimmed: kept 1 of 23 declarations |
| `lean/OAI/Optimization/LinearProgramming/Contract/AppOracleMachine.lean` | `OAI/Optimization/LinearProgramming/Contract/AppOracleMachine.lean` | No | trimmed: kept 7 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Contraction/BisectionRAMDecode.lean` | `OAI/Optimization/LinearProgramming/Contraction/BisectionRAMDecode.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Contraction/Dyadic.lean` | `OAI/Optimization/LinearProgramming/Contraction/Dyadic.lean` | No | trimmed: kept 8 of 21 declarations |
| `lean/OAI/Optimization/LinearProgramming/Contraction/DyadicRange.lean` | `OAI/Optimization/LinearProgramming/Contraction/DyadicRange.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Contraction/MachineCore.lean` | `OAI/Optimization/LinearProgramming/Contraction/MachineCore.lean` | No | trimmed: kept 3 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Contraction/MachineExchange.lean` | `OAI/Optimization/LinearProgramming/Contraction/MachineExchange.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/Augmented.lean` | `OAI/Optimization/LinearProgramming/Elimination/Augmented.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/Basic.lean` | `OAI/Optimization/LinearProgramming/Elimination/Basic.lean` | No | trimmed: kept 14 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/Mask.lean` | `OAI/Optimization/LinearProgramming/Elimination/Mask.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/MaskSolve.lean` | `OAI/Optimization/LinearProgramming/Elimination/MaskSolve.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/Solve.lean` | `OAI/Optimization/LinearProgramming/Elimination/Solve.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/SolveEquiv.lean` | `OAI/Optimization/LinearProgramming/Elimination/SolveEquiv.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformAccess.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformAccess.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformBasisLayout.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformBasisLayout.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformBounds.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformBounds.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformChoose.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformChoose.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformDecision.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformDecision.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformFlag.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformFlag.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformInitialize.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformInitialize.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformInverseLayout.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformInverseLayout.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformInverseVector.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformInverseVector.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformMaskCell.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformMaskCell.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformMaskTable.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformMaskTable.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformProbe.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformProbe.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformRebuild.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformRebuild.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformRowBasis.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformRowBasis.lean` | No | trimmed: kept 5 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformScan.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformScan.lean` | No | trimmed: kept 10 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformSolve.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformSolve.lean` | No | trimmed: kept 10 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformSolveBits.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformSolveBits.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformTabulate.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformTabulate.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformTimeBound.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformTimeBound.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformValues.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformValues.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Elimination/UniformVectorMask.lean` | `OAI/Optimization/LinearProgramming/Elimination/UniformVectorMask.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Farkas/Basic.lean` | `OAI/Optimization/LinearProgramming/Farkas/Basic.lean` | No | trimmed: kept 7 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Farkas/Sparse.lean` | `OAI/Optimization/LinearProgramming/Farkas/Sparse.lean` | No | trimmed: kept 5 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Farkas/Subspace.lean` | `OAI/Optimization/LinearProgramming/Farkas/Subspace.lean` | No | trimmed: kept 4 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Feasibility.lean` | `OAI/Optimization/LinearProgramming/Feasibility.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/FieldTransfer/Execution.lean` | `OAI/Optimization/LinearProgramming/FieldTransfer/Execution.lean` | No | trimmed: kept 5 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/FieldTransfer/ProxyPacking.lean` | `OAI/Optimization/LinearProgramming/FieldTransfer/ProxyPacking.lean` | No | trimmed: kept 1 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/FieldTransfer/ProxyPackingLayout.lean` | `OAI/Optimization/LinearProgramming/FieldTransfer/ProxyPackingLayout.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/FieldTransfer/ProxyPackingPrimitives.lean` | `OAI/Optimization/LinearProgramming/FieldTransfer/ProxyPackingPrimitives.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/FieldTransfer/ProxyPackingRun.lean` | `OAI/Optimization/LinearProgramming/FieldTransfer/ProxyPackingRun.lean` | No | trimmed: kept 9 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/FieldTransfer/ProxyRange.lean` | `OAI/Optimization/LinearProgramming/FieldTransfer/ProxyRange.lean` | No | trimmed: kept 5 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Games/RecoveryMachineHeight.lean` | `OAI/Optimization/LinearProgramming/Games/RecoveryMachineHeight.lean` | No | trimmed: kept 1 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Games/RecoveryMachineWire.lean` | `OAI/Optimization/LinearProgramming/Games/RecoveryMachineWire.lean` | No | trimmed: kept 3 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Games/StochasticPreprocessArithmetic.lean` | `OAI/Optimization/LinearProgramming/Games/StochasticPreprocessArithmetic.lean` | No | trimmed: kept 7 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/Admissible.lean` | `OAI/Optimization/LinearProgramming/Geometry/Admissible.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/AfterPrefix.lean` | `OAI/Optimization/LinearProgramming/Geometry/AfterPrefix.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/AfterPrefixCode.lean` | `OAI/Optimization/LinearProgramming/Geometry/AfterPrefixCode.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/Basic.lean` | `OAI/Optimization/LinearProgramming/Geometry/Basic.lean` | No | trimmed: kept 10 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderBatchCode.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderBatchCode.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderBatchCore.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderBatchCore.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderBatchFrame.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderBatchFrame.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderBatchInput.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderBatchInput.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderBatchRAM.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderBatchRAM.lean` | No | trimmed: kept 2 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderCandidate.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderCandidate.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderCandidateControl.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderCandidateControl.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderCandidateMarked.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderCandidateMarked.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderColumns.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderColumns.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderDescriptors.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderDescriptors.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderDetRAM.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderDetRAM.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderExchange.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderExchange.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderFixedService.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderFixedService.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderLayout.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderLayout.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderLocalBudget.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderLocalBudget.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderMarkedBatch.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderMarkedBatch.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderMarkedExchange.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderMarkedExchange.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderMembership.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderMembership.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderPackedState.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderPackedState.lean` | No | trimmed: kept 15 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderPacket.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderPacket.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderPacketColumns.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderPacketColumns.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderPacketHeader.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderPacketHeader.lean` | No | trimmed: kept 15 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderProtocol.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderProtocol.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderRecord.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderRecord.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderRows.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderRows.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderScan.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderScan.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderScanLoop.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderScanLoop.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderScanLoopMarked.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderScanLoopMarked.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderScanMarked.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderScanMarked.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderScatter.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderScatter.lean` | No | trimmed: kept 30 of 30 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderSchedule.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderSchedule.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderService.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderService.lean` | No | trimmed: kept 12 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderServiceHistory.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderServiceHistory.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderServiceLive.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderServiceLive.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderServiceRuns.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderServiceRuns.lean` | No | trimmed: kept 4 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderStream.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderStream.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderTable.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderTable.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderTailColumns.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderTailColumns.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderWire.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderWire.lean` | No | trimmed: kept 8 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/BorderWords.lean` | `OAI/Optimization/LinearProgramming/Geometry/BorderWords.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/CanonicalMinorQuery.lean` | `OAI/Optimization/LinearProgramming/Geometry/CanonicalMinorQuery.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/CircuitFamily.lean` | `OAI/Optimization/LinearProgramming/Geometry/CircuitFamily.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/Circuits.lean` | `OAI/Optimization/LinearProgramming/Geometry/Circuits.lean` | No | trimmed: kept 10 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/Clipping.lean` | `OAI/Optimization/LinearProgramming/Geometry/Clipping.lean` | No | trimmed: kept 16 of 20 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/ColumnBasis.lean` | `OAI/Optimization/LinearProgramming/Geometry/ColumnBasis.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/ComparatorAccuracy.lean` | `OAI/Optimization/LinearProgramming/Geometry/ComparatorAccuracy.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/ConcreteOracle.lean` | `OAI/Optimization/LinearProgramming/Geometry/ConcreteOracle.lean` | No | trimmed: kept 2 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/Exponential.lean` | `OAI/Optimization/LinearProgramming/Geometry/Exponential.lean` | No | trimmed: kept 19 of 20 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/FrameControl.lean` | `OAI/Optimization/LinearProgramming/Geometry/FrameControl.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/FrankWolfe.lean` | `OAI/Optimization/LinearProgramming/Geometry/FrankWolfe.lean` | No | trimmed: kept 44 of 49 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/FrankWolfeDenominator.lean` | `OAI/Optimization/LinearProgramming/Geometry/FrankWolfeDenominator.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/FrankWolfePartialBits.lean` | `OAI/Optimization/LinearProgramming/Geometry/FrankWolfePartialBits.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/FrankWolfeRAM.lean` | `OAI/Optimization/LinearProgramming/Geometry/FrankWolfeRAM.lean` | No | trimmed: kept 5 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/FrankWolfeRAMBits.lean` | `OAI/Optimization/LinearProgramming/Geometry/FrankWolfeRAMBits.lean` | No | trimmed: kept 10 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/FrankWolfeRAMGradient.lean` | `OAI/Optimization/LinearProgramming/Geometry/FrankWolfeRAMGradient.lean` | No | trimmed: kept 13 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/FrankWolfeRAMIO.lean` | `OAI/Optimization/LinearProgramming/Geometry/FrankWolfeRAMIO.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/FrankWolfeRAMPreservation.lean` | `OAI/Optimization/LinearProgramming/Geometry/FrankWolfeRAMPreservation.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/FrankWolfeRAMRounds.lean` | `OAI/Optimization/LinearProgramming/Geometry/FrankWolfeRAMRounds.lean` | No | trimmed: kept 6 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/FrankWolfeRAMSetup.lean` | `OAI/Optimization/LinearProgramming/Geometry/FrankWolfeRAMSetup.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/FrankWolfeRAMUpdate.lean` | `OAI/Optimization/LinearProgramming/Geometry/FrankWolfeRAMUpdate.lean` | No | trimmed: kept 18 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/GramAlgorithm.lean` | `OAI/Optimization/LinearProgramming/Geometry/GramAlgorithm.lean` | No | trimmed: kept 20 of 28 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/GramEncoding.lean` | `OAI/Optimization/LinearProgramming/Geometry/GramEncoding.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/GramEntries.lean` | `OAI/Optimization/LinearProgramming/Geometry/GramEntries.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/GramRAMBits.lean` | `OAI/Optimization/LinearProgramming/Geometry/GramRAMBits.lean` | No | trimmed: kept 1 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/Hidden.lean` | `OAI/Optimization/LinearProgramming/Geometry/Hidden.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/LabelBasis.lean` | `OAI/Optimization/LinearProgramming/Geometry/LabelBasis.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/LabelBatchInputs.lean` | `OAI/Optimization/LinearProgramming/Geometry/LabelBatchInputs.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/LabelBits.lean` | `OAI/Optimization/LinearProgramming/Geometry/LabelBits.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/LabelBuffers.lean` | `OAI/Optimization/LinearProgramming/Geometry/LabelBuffers.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/LabelControl.lean` | `OAI/Optimization/LinearProgramming/Geometry/LabelControl.lean` | No | trimmed: kept 5 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/LabelHeader.lean` | `OAI/Optimization/LinearProgramming/Geometry/LabelHeader.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/LabelInputsUse.lean` | `OAI/Optimization/LinearProgramming/Geometry/LabelInputsUse.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/LabelMarked.lean` | `OAI/Optimization/LinearProgramming/Geometry/LabelMarked.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/LabelProcedureCode.lean` | `OAI/Optimization/LinearProgramming/Geometry/LabelProcedureCode.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/LabelRAMCode.lean` | `OAI/Optimization/LinearProgramming/Geometry/LabelRAMCode.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/LabelResult.lean` | `OAI/Optimization/LinearProgramming/Geometry/LabelResult.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/LabelTheorem.lean` | `OAI/Optimization/LinearProgramming/Geometry/LabelTheorem.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MarkedCore.lean` | `OAI/Optimization/LinearProgramming/Geometry/MarkedCore.lean` | No | trimmed: kept 11 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MarkedLabelControl.lean` | `OAI/Optimization/LinearProgramming/Geometry/MarkedLabelControl.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MarkedNames.lean` | `OAI/Optimization/LinearProgramming/Geometry/MarkedNames.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MarkedRun.lean` | `OAI/Optimization/LinearProgramming/Geometry/MarkedRun.lean` | No | trimmed: kept 16 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MarkedSegments.lean` | `OAI/Optimization/LinearProgramming/Geometry/MarkedSegments.lean` | No | trimmed: kept 14 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MatrixBits.lean` | `OAI/Optimization/LinearProgramming/Geometry/MatrixBits.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinimalSupport.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinimalSupport.lean` | No | trimmed: kept 9 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinorDirectBody.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinorDirectBody.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinorDirectHead.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinorDirectHead.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinorDirectPark.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinorDirectPark.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinorDirectTail.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinorDirectTail.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinorDirectWord.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinorDirectWord.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinorExactInstall.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinorExactInstall.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinorExactPacket.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinorExactPacket.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinorKeys.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinorKeys.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinorNativeCall.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinorNativeCall.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinorNativeReply.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinorNativeReply.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinorNativeTail.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinorNativeTail.lean` | No | trimmed: kept 8 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinorQuery.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinorQuery.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinorQueryExecute.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinorQueryExecute.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinorReplyMemory.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinorReplyMemory.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinorServiceExchange.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinorServiceExchange.lean` | No | trimmed: kept 1 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/MinorSite.lean` | `OAI/Optimization/LinearProgramming/Geometry/MinorSite.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/NamedRequests.lean` | `OAI/Optimization/LinearProgramming/Geometry/NamedRequests.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/Oracle.lean` | `OAI/Optimization/LinearProgramming/Geometry/Oracle.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/OracleAssembly.lean` | `OAI/Optimization/LinearProgramming/Geometry/OracleAssembly.lean` | No | trimmed: kept 4 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/OracleBounds.lean` | `OAI/Optimization/LinearProgramming/Geometry/OracleBounds.lean` | No | trimmed: kept 8 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/OracleBudget.lean` | `OAI/Optimization/LinearProgramming/Geometry/OracleBudget.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/OracleBudgetAlgebra.lean` | `OAI/Optimization/LinearProgramming/Geometry/OracleBudgetAlgebra.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/OracleConcreteBounds.lean` | `OAI/Optimization/LinearProgramming/Geometry/OracleConcreteBounds.lean` | No | trimmed: kept 5 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/OracleQueryHistory.lean` | `OAI/Optimization/LinearProgramming/Geometry/OracleQueryHistory.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/OracleSegments.lean` | `OAI/Optimization/LinearProgramming/Geometry/OracleSegments.lean` | No | trimmed: kept 40 of 40 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/OracleUnique.lean` | `OAI/Optimization/LinearProgramming/Geometry/OracleUnique.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/OrderedScanKernel.lean` | `OAI/Optimization/LinearProgramming/Geometry/OrderedScanKernel.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/Pivot.lean` | `OAI/Optimization/LinearProgramming/Geometry/Pivot.lean` | No | trimmed: kept 22 of 24 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotAlwaysFrame.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotAlwaysFrame.lean` | No | trimmed: kept 15 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotBasis.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotBasis.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotBudgets.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotBudgets.lean` | No | trimmed: kept 1 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotCellRAM.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotCellRAM.lean` | No | trimmed: kept 17 of 20 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotCorrespondence.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotCorrespondence.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotMarkedPrefix.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotMarkedPrefix.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotPrefixContract.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotPrefixContract.lean` | No | trimmed: kept 14 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotPrefixLayout.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotPrefixLayout.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotPrefixMemory.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotPrefixMemory.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotPrefixRAM.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotPrefixRAM.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotPrefixSemantics.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotPrefixSemantics.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotPrefixTrace.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotPrefixTrace.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotPrepareRAM.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotPrepareRAM.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotQueries.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotQueries.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotRAM.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotRAM.lean` | No | trimmed: kept 25 of 27 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotRounding.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotRounding.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PivotStageRAM.lean` | `OAI/Optimization/LinearProgramming/Geometry/PivotStageRAM.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PostGram.lean` | `OAI/Optimization/LinearProgramming/Geometry/PostGram.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PostPivotLayout.lean` | `OAI/Optimization/LinearProgramming/Geometry/PostPivotLayout.lean` | No | trimmed: kept 8 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PowerGridRAM.lean` | `OAI/Optimization/LinearProgramming/Geometry/PowerGridRAM.lean` | No | trimmed: kept 15 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PowerOracle.lean` | `OAI/Optimization/LinearProgramming/Geometry/PowerOracle.lean` | No | trimmed: kept 5 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PowerRAM.lean` | `OAI/Optimization/LinearProgramming/Geometry/PowerRAM.lean` | No | trimmed: kept 18 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PowerRangeRAM.lean` | `OAI/Optimization/LinearProgramming/Geometry/PowerRangeRAM.lean` | No | trimmed: kept 16 of 19 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PriceStep.lean` | `OAI/Optimization/LinearProgramming/Geometry/PriceStep.lean` | No | trimmed: kept 7 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PriceStepNamed.lean` | `OAI/Optimization/LinearProgramming/Geometry/PriceStepNamed.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/PriceStepRAM.lean` | `OAI/Optimization/LinearProgramming/Geometry/PriceStepRAM.lean` | No | trimmed: kept 1 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/Projection.lean` | `OAI/Optimization/LinearProgramming/Geometry/Projection.lean` | No | trimmed: kept 30 of 31 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/Query.lean` | `OAI/Optimization/LinearProgramming/Geometry/Query.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/QueryKeys.lean` | `OAI/Optimization/LinearProgramming/Geometry/QueryKeys.lean` | No | trimmed: kept 6 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/RationalSubspace.lean` | `OAI/Optimization/LinearProgramming/Geometry/RationalSubspace.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/RawLabelCopy.lean` | `OAI/Optimization/LinearProgramming/Geometry/RawLabelCopy.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/RawLabelTape.lean` | `OAI/Optimization/LinearProgramming/Geometry/RawLabelTape.lean` | No | trimmed: kept 4 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/RecordedHistory.lean` | `OAI/Optimization/LinearProgramming/Geometry/RecordedHistory.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/RegisteredCircuits.lean` | `OAI/Optimization/LinearProgramming/Geometry/RegisteredCircuits.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/RegisteredPivot.lean` | `OAI/Optimization/LinearProgramming/Geometry/RegisteredPivot.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/ResidualBitsCommon.lean` | `OAI/Optimization/LinearProgramming/Geometry/ResidualBitsCommon.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/ResidualFWLayout.lean` | `OAI/Optimization/LinearProgramming/Geometry/ResidualFWLayout.lean` | No | trimmed: kept 19 of 19 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/ResidualPass.lean` | `OAI/Optimization/LinearProgramming/Geometry/ResidualPass.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/RoundedPass.lean` | `OAI/Optimization/LinearProgramming/Geometry/RoundedPass.lean` | No | trimmed: kept 4 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/RowRAM.lean` | `OAI/Optimization/LinearProgramming/Geometry/RowRAM.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/SealedSignRecovery.lean` | `OAI/Optimization/LinearProgramming/Geometry/SealedSignRecovery.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/SubspaceDecision.lean` | `OAI/Optimization/LinearProgramming/Geometry/SubspaceDecision.lean` | No | trimmed: kept 1 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/TaylorRAM.lean` | `OAI/Optimization/LinearProgramming/Geometry/TaylorRAM.lean` | No | trimmed: kept 28 of 32 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/TaylorSetup.lean` | `OAI/Optimization/LinearProgramming/Geometry/TaylorSetup.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/Triangular.lean` | `OAI/Optimization/LinearProgramming/Geometry/Triangular.lean` | Yes | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/UniformCofactor.lean` | `OAI/Optimization/LinearProgramming/Geometry/UniformCofactor.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/UniformCopy.lean` | `OAI/Optimization/LinearProgramming/Geometry/UniformCopy.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/UniformCopyTable.lean` | `OAI/Optimization/LinearProgramming/Geometry/UniformCopyTable.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/UniformGramCore.lean` | `OAI/Optimization/LinearProgramming/Geometry/UniformGramCore.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/UniformGramInput.lean` | `OAI/Optimization/LinearProgramming/Geometry/UniformGramInput.lean` | No | trimmed: kept 17 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/UniformGramLayout.lean` | `OAI/Optimization/LinearProgramming/Geometry/UniformGramLayout.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/UniformGramProducts.lean` | `OAI/Optimization/LinearProgramming/Geometry/UniformGramProducts.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/UniformGramTimeBound.lean` | `OAI/Optimization/LinearProgramming/Geometry/UniformGramTimeBound.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/UniformGramTranspose.lean` | `OAI/Optimization/LinearProgramming/Geometry/UniformGramTranspose.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/UniformInverse.lean` | `OAI/Optimization/LinearProgramming/Geometry/UniformInverse.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/UniformProduct.lean` | `OAI/Optimization/LinearProgramming/Geometry/UniformProduct.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/UniformResidual.lean` | `OAI/Optimization/LinearProgramming/Geometry/UniformResidual.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/UniformTable.lean` | `OAI/Optimization/LinearProgramming/Geometry/UniformTable.lean` | No | trimmed: kept 18 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/VMPacketCopy.lean` | `OAI/Optimization/LinearProgramming/Geometry/VMPacketCopy.lean` | No | trimmed: kept 16 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/VMPacketPhysical.lean` | `OAI/Optimization/LinearProgramming/Geometry/VMPacketPhysical.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/WinningAssignment.lean` | `OAI/Optimization/LinearProgramming/Geometry/WinningAssignment.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/WireConsensus.lean` | `OAI/Optimization/LinearProgramming/Geometry/WireConsensus.lean` | No | trimmed: kept 3 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/WireEpoch.lean` | `OAI/Optimization/LinearProgramming/Geometry/WireEpoch.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/WireMinorService.lean` | `OAI/Optimization/LinearProgramming/Geometry/WireMinorService.lean` | No | trimmed: kept 2 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/WirePredicates.lean` | `OAI/Optimization/LinearProgramming/Geometry/WirePredicates.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/WirePriceCall.lean` | `OAI/Optimization/LinearProgramming/Geometry/WirePriceCall.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/WirePriceHistory.lean` | `OAI/Optimization/LinearProgramming/Geometry/WirePriceHistory.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/WirePriceSlice.lean` | `OAI/Optimization/LinearProgramming/Geometry/WirePriceSlice.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Geometry/WordService.lean` | `OAI/Optimization/LinearProgramming/Geometry/WordService.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/Bisection.lean` | `OAI/Optimization/LinearProgramming/Lattice/Bisection.lean` | No | trimmed: kept 10 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitArithmetic.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitArithmetic.lean` | No | trimmed: kept 23 of 23 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitArithmeticBridge.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitArithmeticBridge.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitBasicCodes.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitBasicCodes.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitBirdDet.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitBirdDet.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitBirdDetFormula.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitBirdDetFormula.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitBirdGrowth.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitBirdGrowth.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitBirdStep.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitBirdStep.lean` | No | trimmed: kept 13 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitClearRows.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitClearRows.lean` | No | trimmed: kept 16 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitColumn.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitColumn.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitColumnNative.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitColumnNative.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitDriverRows.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitDriverRows.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitDriverWire.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitDriverWire.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitGramRead.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitGramRead.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitGuarded.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitGuarded.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitInitCorrespondence.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitInitCorrespondence.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitInitialState.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitInitialState.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitList.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitList.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitMatrix.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitMatrix.lean` | No | trimmed: kept 8 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitMatrixProcedures.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitMatrixProcedures.lean` | No | trimmed: kept 9 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitMatrixWord.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitMatrixWord.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitNativeFold.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitNativeFold.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitProbe.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitProbe.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitProbeCodes.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitProbeCodes.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitProbeControl.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitProbeControl.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitProbeCorrect.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitProbeCorrect.lean` | No | trimmed: kept 8 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitProbeDyadic.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitProbeDyadic.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitProbeMaximum.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitProbeMaximum.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitProbeRatios.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitProbeRatios.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitProbeTags.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitProbeTags.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitProbeTrace.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitProbeTrace.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitProbeTypes.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitProbeTypes.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitProbeWidth.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitProbeWidth.lean` | No | trimmed: kept 31 of 31 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitProbeWidthEncoding.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitProbeWidthEncoding.lean` | No | trimmed: kept 23 of 27 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitProjector.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitProjector.lean` | No | trimmed: kept 3 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitProjectorData.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitProjectorData.lean` | No | trimmed: kept 30 of 30 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitProjectorProcedures.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitProjectorProcedures.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitProjectorSize.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitProjectorSize.lean` | No | trimmed: kept 12 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRadix.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRadix.lean` | No | trimmed: kept 8 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRadixGrowth.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRadixGrowth.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRationalNative.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRationalNative.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRationalRows.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRationalRows.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRoundCodes.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRoundCodes.lean` | No | trimmed: kept 2 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRoundControl.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRoundControl.lean` | No | trimmed: kept 5 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRoundDialogue.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRoundDialogue.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRoundPacketSize.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRoundPacketSize.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRoundRuntimeCore.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRoundRuntimeCore.lean` | No | trimmed: kept 9 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRoundSemantic.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRoundSemantic.lean` | No | trimmed: kept 1 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRoundSemanticCore.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRoundSemanticCore.lean` | No | trimmed: kept 7 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRoundSemanticDigit.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRoundSemanticDigit.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRoundSession.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRoundSession.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRoundState.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRoundState.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRoundTrace.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRoundTrace.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRoundWidthCore.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRoundWidthCore.lean` | No | trimmed: kept 15 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRoundWidthEnv.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRoundWidthEnv.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRoundingKernels.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRoundingKernels.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitRoundingMachine.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitRoundingMachine.lean` | No | trimmed: kept 1 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitSelectorBridge.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitSelectorBridge.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitSelectorConstants.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitSelectorConstants.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitSelectorNative.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitSelectorNative.lean` | No | trimmed: kept 3 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitSelectorPost.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitSelectorPost.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitSelectorPre.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitSelectorPre.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitSelectorSize.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitSelectorSize.lean` | No | trimmed: kept 3 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitState.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitState.lean` | No | trimmed: kept 23 of 23 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitSwap.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitSwap.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitSwapNative.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitSwapNative.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitSwapNuPacked.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitSwapNuPacked.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitSwapPacking.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitSwapPacking.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitSwapPrefix.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitSwapPrefix.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitSwapRead.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitSwapRead.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/BitTables.lean` | `OAI/Optimization/LinearProgramming/Lattice/BitTables.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/DirectionLoop.lean` | `OAI/Optimization/LinearProgramming/Lattice/DirectionLoop.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/Dirichlet.lean` | `OAI/Optimization/LinearProgramming/Lattice/Dirichlet.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/DirichletGraph.lean` | `OAI/Optimization/LinearProgramming/Lattice/DirichletGraph.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/DirichletReduction.lean` | `OAI/Optimization/LinearProgramming/Lattice/DirichletReduction.lean` | No | trimmed: kept 8 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/DyadicEntrySize.lean` | `OAI/Optimization/LinearProgramming/Lattice/DyadicEntrySize.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/Induction.lean` | `OAI/Optimization/LinearProgramming/Lattice/Induction.lean` | No | trimmed: kept 2 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLL.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLL.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLBitLoop.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLBitLoop.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLBitLoopNative.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLBitLoopNative.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLBitNative.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLBitNative.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLBitSpace.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLBitSpace.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLBitSweep.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLBitSweep.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLBitSweepNative.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLBitSweepNative.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLBitTime.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLBitTime.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLBitWidth.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLBitWidth.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLColumnTrace.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLColumnTrace.lean` | No | trimmed: kept 5 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLComplexity.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLComplexity.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLIndependence.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLIndependence.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLLoopNative.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLLoopNative.lean` | No | trimmed: kept 15 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLNative.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLNative.lean` | No | trimmed: kept 10 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLRational.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLRational.lean` | No | trimmed: kept 2 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLReachNative.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLReachNative.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLReduction.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLReduction.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLRounding.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLRounding.lean` | No | trimmed: kept 2 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLRowHeight.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLRowHeight.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLRowOrigin.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLRowOrigin.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLScale.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLScale.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLStateNative.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLStateNative.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLSwap.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLSwap.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLSwapCost.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLSwapCost.lean` | No | trimmed: kept 28 of 41 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLSwapNative.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLSwapNative.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LLLWire.lean` | `OAI/Optimization/LinearProgramming/Lattice/LLLWire.lean` | No | trimmed: kept 1 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/LoopBudget.lean` | `OAI/Optimization/LinearProgramming/Lattice/LoopBudget.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/NativeColumnHeight.lean` | `OAI/Optimization/LinearProgramming/Lattice/NativeColumnHeight.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/NativeColumnValidity.lean` | `OAI/Optimization/LinearProgramming/Lattice/NativeColumnValidity.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/NativeInnerBits.lean` | `OAI/Optimization/LinearProgramming/Lattice/NativeInnerBits.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/NativeNearest.lean` | `OAI/Optimization/LinearProgramming/Lattice/NativeNearest.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/NativeNearestPublic.lean` | `OAI/Optimization/LinearProgramming/Lattice/NativeNearestPublic.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/NativePassFrame.lean` | `OAI/Optimization/LinearProgramming/Lattice/NativePassFrame.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/NativeReachHeight.lean` | `OAI/Optimization/LinearProgramming/Lattice/NativeReachHeight.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/NativeRowHeight.lean` | `OAI/Optimization/LinearProgramming/Lattice/NativeRowHeight.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/NativeStorageBound.lean` | `OAI/Optimization/LinearProgramming/Lattice/NativeStorageBound.lean` | No | trimmed: kept 7 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/NativeStoredBits.lean` | `OAI/Optimization/LinearProgramming/Lattice/NativeStoredBits.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/Oracle.lean` | `OAI/Optimization/LinearProgramming/Lattice/Oracle.lean` | No | trimmed: kept 7 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/OracleQuerySize.lean` | `OAI/Optimization/LinearProgramming/Lattice/OracleQuerySize.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/OracleRows.lean` | `OAI/Optimization/LinearProgramming/Lattice/OracleRows.lean` | No | trimmed: kept 13 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/Precision.lean` | `OAI/Optimization/LinearProgramming/Lattice/Precision.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/Projection.lean` | `OAI/Optimization/LinearProgramming/Lattice/Projection.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/ProjectionGram.lean` | `OAI/Optimization/LinearProgramming/Lattice/ProjectionGram.lean` | No | trimmed: kept 21 of 21 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/ProjectionMatrix.lean` | `OAI/Optimization/LinearProgramming/Lattice/ProjectionMatrix.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/ProjectionTable.lean` | `OAI/Optimization/LinearProgramming/Lattice/ProjectionTable.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/QuerySize.lean` | `OAI/Optimization/LinearProgramming/Lattice/QuerySize.lean` | No | trimmed: kept 13 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/QueryTheorem.lean` | `OAI/Optimization/LinearProgramming/Lattice/QueryTheorem.lean` | No | trimmed: kept 1 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/QueryTree.lean` | `OAI/Optimization/LinearProgramming/Lattice/QueryTree.lean` | No | trimmed: kept 20 of 20 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/QueryWire.lean` | `OAI/Optimization/LinearProgramming/Lattice/QueryWire.lean` | No | trimmed: kept 10 of 19 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/Radix.lean` | `OAI/Optimization/LinearProgramming/Lattice/Radix.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/RadixRAMCell.lean` | `OAI/Optimization/LinearProgramming/Lattice/RadixRAMCell.lean` | No | trimmed: kept 1 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/Rounding.lean` | `OAI/Optimization/LinearProgramming/Lattice/Rounding.lean` | No | trimmed: kept 2 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/Selection.lean` | `OAI/Optimization/LinearProgramming/Lattice/Selection.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/ShortSelector.lean` | `OAI/Optimization/LinearProgramming/Lattice/ShortSelector.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/ShortSelectorCore.lean` | `OAI/Optimization/LinearProgramming/Lattice/ShortSelectorCore.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Lattice/SizeReduction.lean` | `OAI/Optimization/LinearProgramming/Lattice/SizeReduction.lean` | No | trimmed: kept 4 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/NativePrice/BitRAM.lean` | `OAI/Optimization/LinearProgramming/NativePrice/BitRAM.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/NativePrice/Bounds.lean` | `OAI/Optimization/LinearProgramming/NativePrice/Bounds.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/NativePrice/Designation.lean` | `OAI/Optimization/LinearProgramming/NativePrice/Designation.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/NativePrice/Horner.lean` | `OAI/Optimization/LinearProgramming/NativePrice/Horner.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/NativePrice/NatRAM.lean` | `OAI/Optimization/LinearProgramming/NativePrice/NatRAM.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/NativePrice/PacketBits.lean` | `OAI/Optimization/LinearProgramming/NativePrice/PacketBits.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/NativePrice/PacketRAM.lean` | `OAI/Optimization/LinearProgramming/NativePrice/PacketRAM.lean` | No | trimmed: kept 6 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/NativePrice/RatRAM.lean` | `OAI/Optimization/LinearProgramming/NativePrice/RatRAM.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/NativePrice/Scan.lean` | `OAI/Optimization/LinearProgramming/NativePrice/Scan.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/NativePrice/Tape.lean` | `OAI/Optimization/LinearProgramming/NativePrice/Tape.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/NativePrice/VectorRAM.lean` | `OAI/Optimization/LinearProgramming/NativePrice/VectorRAM.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/NormalSubspace/Boot.lean` | `OAI/Optimization/LinearProgramming/NormalSubspace/Boot.lean` | No | trimmed: kept 7 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/NormalSubspace/Calls.lean` | `OAI/Optimization/LinearProgramming/NormalSubspace/Calls.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/NormalSubspace/FiniteRun.lean` | `OAI/Optimization/LinearProgramming/NormalSubspace/FiniteRun.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/NormalSubspace/Geometry.lean` | `OAI/Optimization/LinearProgramming/NormalSubspace/Geometry.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/NormalSubspace/InputBits.lean` | `OAI/Optimization/LinearProgramming/NormalSubspace/InputBits.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/NormalSubspace/Joined.lean` | `OAI/Optimization/LinearProgramming/NormalSubspace/Joined.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/NormalSubspace/Main.lean` | `OAI/Optimization/LinearProgramming/NormalSubspace/Main.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/NormalSubspace/OuterBank.lean` | `OAI/Optimization/LinearProgramming/NormalSubspace/OuterBank.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/NormalSubspace/OuterHeader.lean` | `OAI/Optimization/LinearProgramming/NormalSubspace/OuterHeader.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/NormalSubspace/OuterStage.lean` | `OAI/Optimization/LinearProgramming/NormalSubspace/OuterStage.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/NormalSubspace/Placement.lean` | `OAI/Optimization/LinearProgramming/NormalSubspace/Placement.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/NormalSubspace/Spec.lean` | `OAI/Optimization/LinearProgramming/NormalSubspace/Spec.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/NormalSubspace/Unconditional.lean` | `OAI/Optimization/LinearProgramming/NormalSubspace/Unconditional.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/NormalSubspace/Window.lean` | `OAI/Optimization/LinearProgramming/NormalSubspace/Window.lean` | No | trimmed: kept 7 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Optimization.lean` | `OAI/Optimization/LinearProgramming/Optimization.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/Arithmetic.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/Arithmetic.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/ArithmeticEncoding.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/ArithmeticEncoding.lean` | No | trimmed: kept 8 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/BitStack.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/BitStack.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/CampaignPlay.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/CampaignPlay.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/Companion.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/Companion.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/Compiler.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/Compiler.lean` | No | trimmed: kept 20 of 20 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/CompilerIO.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/CompilerIO.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/CompilerProof.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/CompilerProof.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/Compression.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/Compression.lean` | No | trimmed: kept 20 of 20 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/Dialogue.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/Dialogue.lean` | No | trimmed: kept 28 of 28 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/DialogueDeployment.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/DialogueDeployment.lean` | No | trimmed: kept 6 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/DialogueProof.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/DialogueProof.lean` | No | trimmed: kept 7 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/GuardedIteration.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/GuardedIteration.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/IndexOrder.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/IndexOrder.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/Machine.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/Machine.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/NativeAll.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/NativeAll.lean` | Yes | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/NativePublic.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/NativePublic.lean` | Yes | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/PaddedDialogue.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/PaddedDialogue.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/PolynomialFuel.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/PolynomialFuel.lean` | No | trimmed: kept 13 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/PriceEncoding.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/PriceEncoding.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/PriceGame.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/PriceGame.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/PriceRealization.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/PriceRealization.lean` | No | trimmed: kept 8 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/PriceUniform.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/PriceUniform.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/ReplyDeterminism.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/ReplyDeterminism.lean` | No | trimmed: kept 8 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/SessionBound.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/SessionBound.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/SubstitutionResources.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/SubstitutionResources.lean` | No | trimmed: kept 3 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/UnaryBootstrap.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/UnaryBootstrap.lean` | No | trimmed: kept 23 of 23 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/WordDialogue.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/WordDialogue.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/OracleSpec/WordDialogueDeployment.lean` | `OAI/Optimization/LinearProgramming/OracleSpec/WordDialogueDeployment.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/Campaign.lean` | `OAI/Optimization/LinearProgramming/PriceGame/Campaign.lean` | No | trimmed: kept 20 of 22 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/CampaignRecovery.lean` | `OAI/Optimization/LinearProgramming/PriceGame/CampaignRecovery.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/CampaignRounds.lean` | `OAI/Optimization/LinearProgramming/PriceGame/CampaignRounds.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/CampaignWeightCost.lean` | `OAI/Optimization/LinearProgramming/PriceGame/CampaignWeightCost.lean` | No | trimmed: kept 7 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/CatalogueGrid.lean` | `OAI/Optimization/LinearProgramming/PriceGame/CatalogueGrid.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/Charging.lean` | `OAI/Optimization/LinearProgramming/PriceGame/Charging.lean` | No | trimmed: kept 24 of 24 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingActualProbe.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingActualProbe.lean` | No | trimmed: kept 4 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingColdLists.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingColdLists.lean` | No | trimmed: kept 19 of 19 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingColdOrder.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingColdOrder.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingColdRanges.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingColdRanges.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingColdSkeletons.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingColdSkeletons.lean` | No | trimmed: kept 6 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingDeep.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingDeep.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingExpertsAllocation.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingExpertsAllocation.lean` | No | trimmed: kept 16 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingFeedback.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingFeedback.lean` | No | trimmed: kept 5 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingInduction.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingInduction.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingProbe.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingProbe.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingQuantile.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingQuantile.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingRecordedAllocation.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingRecordedAllocation.lean` | No | trimmed: kept 2 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingSampling.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingSampling.lean` | No | trimmed: kept 18 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingSamplingBand.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingSamplingBand.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingSkeleton.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingSkeleton.lean` | No | trimmed: kept 21 of 23 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingState.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingState.lean` | Yes | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingTransfer.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingTransfer.lean` | No | trimmed: kept 41 of 42 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingTransferScores.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingTransferScores.lean` | No | trimmed: kept 13 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingTransferSplit.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingTransferSplit.lean` | No | trimmed: kept 18 of 20 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ChargingTrial.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ChargingTrial.lean` | No | trimmed: kept 10 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/Complexity.lean` | `OAI/Optimization/LinearProgramming/PriceGame/Complexity.lean` | No | trimmed: kept 9 of 21 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/Computation.lean` | `OAI/Optimization/LinearProgramming/PriceGame/Computation.lean` | No | trimmed: kept 23 of 29 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ComputationIO.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ComputationIO.lean` | No | trimmed: kept 4 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlAssemblyDeploy.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlAssemblyDeploy.lean` | No | trimmed: kept 2 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlAssemblyLoops.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlAssemblyLoops.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlAssemblyMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlAssemblyMachine.lean` | No | trimmed: kept 6 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlAssemblySpec.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlAssemblySpec.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlAssemblyValue.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlAssemblyValue.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlAssemblyWire.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlAssemblyWire.lean` | No | trimmed: kept 32 of 32 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlBoundedFeedback.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlBoundedFeedback.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaign.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaign.lean` | No | trimmed: kept 10 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignArrayBounds.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignArrayBounds.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignCommon.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignCommon.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignData.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignData.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignDriver.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignDriver.lean` | No | trimmed: kept 5 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignFields.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignFields.lean` | No | trimmed: kept 32 of 34 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignGuardIntersection.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignGuardIntersection.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignGuarded.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignGuarded.lean` | No | trimmed: kept 7 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignInit.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignInit.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignInner.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignInner.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignInnerRoot.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignInnerRoot.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignInnerType.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignInnerType.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignMarked.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignMarked.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignMarkedSource.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignMarkedSource.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignNative.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignNative.lean` | No | trimmed: kept 13 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignPhysical.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignPhysical.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignPhysicalComplete.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignPhysicalComplete.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignPower.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignPower.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignReplay.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignReplay.lean` | No | trimmed: kept 2 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignSafe.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignSafe.lean` | No | trimmed: kept 1 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignScoreGuard.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignScoreGuard.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignSourceRuns.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignSourceRuns.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignTrace.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignTrace.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignTransition.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignTransition.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignTrialMarks.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignTrialMarks.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignVotes.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignVotes.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignWeights.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignWeights.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignWireBounds.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignWireBounds.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignWireCursor.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignWireCursor.lean` | No | trimmed: kept 11 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignWireGuard.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignWireGuard.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignWireHistory.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignWireHistory.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignWirePolynomial.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCampaignWirePolynomial.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCollapseMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCollapseMachine.lean` | No | trimmed: kept 16 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlCollapseRefines.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlCollapseRefines.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlData.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlData.lean` | No | trimmed: kept 20 of 21 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlDispatchMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlDispatchMachine.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlEncoding.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlEncoding.lean` | No | trimmed: kept 4 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlEncodingBounds.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlEncodingBounds.lean` | No | trimmed: kept 20 of 21 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlEncodingGuard.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlEncodingGuard.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlEncodingPackets.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlEncodingPackets.lean` | No | trimmed: kept 20 of 20 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlEncodingPad.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlEncodingPad.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlEncodingPopulation.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlEncodingPopulation.lean` | No | trimmed: kept 7 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlEncodingShape.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlEncodingShape.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlEncodingState.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlEncodingState.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlEndpoint.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlEndpoint.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlEntryMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlEntryMachine.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlExchanges.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlExchanges.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlFeedback.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlFeedback.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlFeedbackMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlFeedbackMachine.lean` | No | trimmed: kept 18 of 20 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlFeedbackOrder.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlFeedbackOrder.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlFeedbackRefines.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlFeedbackRefines.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlGuardDeterminism.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlGuardDeterminism.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlLeafAddresses.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlLeafAddresses.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlLeafMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlLeafMachine.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlLeafTags.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlLeafTags.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlListMedian.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlListMedian.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlListMedianOrder.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlListMedianOrder.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlPhaseMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlPhaseMachine.lean` | No | trimmed: kept 34 of 34 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlPhysicalPhase.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlPhysicalPhase.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlPrefix.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlPrefix.lean` | No | trimmed: kept 13 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareBids.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareBids.lean` | No | trimmed: kept 18 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareBudget.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareBudget.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareConcrete.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareConcrete.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareFrame.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareFrame.lean` | No | trimmed: kept 30 of 30 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareProgram.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareProgram.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareReadout.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareReadout.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareSemantics.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareSemantics.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareTableSpec.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareTableSpec.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareTables.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareTables.lean` | No | trimmed: kept 21 of 21 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareWeightsMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlPrepareWeightsMachine.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlRatListSum.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlRatListSum.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlReplayBound.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlReplayBound.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlReplayBox.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlReplayBox.lean` | No | trimmed: kept 16 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlReplayLoop.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlReplayLoop.lean` | No | trimmed: kept 2 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlReplayMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlReplayMachine.lean` | No | trimmed: kept 23 of 23 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlReplaySource.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlReplaySource.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlReplaySourceWidth.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlReplaySourceWidth.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlReplayWidth.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlReplayWidth.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlScalarMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlScalarMachine.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlScanMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlScanMachine.lean` | No | trimmed: kept 17 of 21 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlScoreQuantize.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlScoreQuantize.lean` | No | trimmed: kept 4 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlSession.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlSession.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlSign.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlSign.lean` | No | trimmed: kept 1 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialArrayTree.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialArrayTree.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialAssemble.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialAssemble.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialCore.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialCore.lean` | No | trimmed: kept 18 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialCost.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialCost.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialEnvelope.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialEnvelope.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialFinish.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialFinish.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialFinishCorrect.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialFinishCorrect.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialFinishMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialFinishMachine.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialGainMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialGainMachine.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialGainWire.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialGainWire.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialGuarded.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialGuarded.lean` | No | trimmed: kept 4 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialLiveKernel.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialLiveKernel.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialLiveParts.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialLiveParts.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialMachine.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialMarked.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialMarked.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialMarkedSchedule.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialMarkedSchedule.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialNative.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialNative.lean` | No | trimmed: kept 2 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialNativeBase.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialNativeBase.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialNativeCorrect.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialNativeCorrect.lean` | No | trimmed: kept 1 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialPackets.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialPackets.lean` | No | trimmed: kept 27 of 27 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialPrepare.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialPrepare.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialRefinement.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialRefinement.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialRefinementBase.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialRefinementBase.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialResultWire.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialResultWire.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialRoundWidth.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialRoundWidth.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialScan.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialScan.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialSchedule.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialSchedule.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialSchedulePrefix.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialSchedulePrefix.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialSourceCaps.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialSourceCaps.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialSourceGuarded.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialSourceGuarded.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialSourceMarks.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialSourceMarks.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialSourceNode.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialSourceNode.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialSourceWeight.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialSourceWeight.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialSourceWire.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialSourceWire.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialStepData.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialStepData.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialStepFeedback.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialStepFeedback.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialStepMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialStepMachine.lean` | No | trimmed: kept 1 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialStepPhases.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialStepPhases.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialStepWire.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialStepWire.lean` | No | trimmed: kept 38 of 38 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialUniform.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialUniform.lean` | No | trimmed: kept 2 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlTrialWeightWire.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlTrialWeightWire.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlWeightFolds.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlWeightFolds.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlWire.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlWire.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlWireCampaign.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlWireCampaign.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlWireCombined.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlWireCombined.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlWireFormula.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlWireFormula.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlWireState.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlWireState.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ControlWireTrial.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ControlWireTrial.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/Experts.lean` | `OAI/Optimization/LinearProgramming/PriceGame/Experts.lean` | No | trimmed: kept 29 of 29 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/ExtremalSign.lean` | `OAI/Optimization/LinearProgramming/PriceGame/ExtremalSign.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/FixedShare.lean` | `OAI/Optimization/LinearProgramming/PriceGame/FixedShare.lean` | No | trimmed: kept 24 of 25 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/FixedShareActualAllReplies.lean` | `OAI/Optimization/LinearProgramming/PriceGame/FixedShareActualAllReplies.lean` | No | trimmed: kept 7 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/FixedShareActualBounds.lean` | `OAI/Optimization/LinearProgramming/PriceGame/FixedShareActualBounds.lean` | No | trimmed: kept 9 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/FixedShareCombinedWire.lean` | `OAI/Optimization/LinearProgramming/PriceGame/FixedShareCombinedWire.lean` | No | trimmed: kept 17 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/FixedShareCursorWire.lean` | `OAI/Optimization/LinearProgramming/PriceGame/FixedShareCursorWire.lean` | No | trimmed: kept 8 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/FixedSharePopulationWire.lean` | `OAI/Optimization/LinearProgramming/PriceGame/FixedSharePopulationWire.lean` | No | trimmed: kept 10 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/FixedShareScore.lean` | `OAI/Optimization/LinearProgramming/PriceGame/FixedShareScore.lean` | No | trimmed: kept 11 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/Learning.lean` | `OAI/Optimization/LinearProgramming/PriceGame/Learning.lean` | No | trimmed: kept 13 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningAdaptive.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningAdaptive.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningAddressMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningAddressMachine.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningArityMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningArityMachine.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningBatchMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningBatchMachine.lean` | No | trimmed: kept 9 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningBits.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningBits.lean` | No | trimmed: kept 8 of 19 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningCatalog.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningCatalog.lean` | No | trimmed: kept 8 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningCellMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningCellMachine.lean` | No | trimmed: kept 2 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningCells.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningCells.lean` | No | trimmed: kept 8 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningConstraints.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningConstraints.lean` | No | trimmed: kept 20 of 20 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningCount.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningCount.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningCutCode.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningCutCode.lean` | No | trimmed: kept 15 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningCutMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningCutMachine.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningExperts.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningExperts.lean` | No | trimmed: kept 19 of 21 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningFoldMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningFoldMachine.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningGenerationCost.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningGenerationCost.lean` | No | trimmed: kept 9 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningGenerationCostComplete.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningGenerationCostComplete.lean` | No | trimmed: kept 6 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningGenerationCostHistorical.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningGenerationCostHistorical.lean` | No | trimmed: kept 10 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningGenerationCostObservations.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningGenerationCostObservations.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningGenerationCostOrdering.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningGenerationCostOrdering.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningGenerationCostSolver.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningGenerationCostSolver.lean` | No | trimmed: kept 5 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningGenerationCostSource.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningGenerationCostSource.lean` | No | trimmed: kept 2 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningGeneratorWire.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningGeneratorWire.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningGroupingIndex.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningGroupingIndex.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningGroupingList.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningGroupingList.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningGroupingRows.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningGroupingRows.lean` | No | trimmed: kept 19 of 21 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningGroupingSort.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningGroupingSort.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningGroupingSupport.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningGroupingSupport.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningOrderingReference.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningOrderingReference.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningPackedNormalize.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningPackedNormalize.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningPackedTestMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningPackedTestMachine.lean` | No | trimmed: kept 26 of 27 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningPackedTests.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningPackedTests.lean` | No | trimmed: kept 16 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningPathMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningPathMachine.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningPaths.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningPaths.lean` | No | trimmed: kept 31 of 41 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningPolynomial.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningPolynomial.lean` | No | trimmed: kept 15 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningPool.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningPool.lean` | No | trimmed: kept 13 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningRawMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningRawMachine.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningRepresentatives.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningRepresentatives.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningReset.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningReset.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningSelections.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningSelections.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningSkeleton.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningSkeleton.lean` | No | trimmed: kept 28 of 33 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/LearningVecMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/LearningVecMachine.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/Majority.lean` | `OAI/Optimization/LinearProgramming/PriceGame/Majority.lean` | No | trimmed: kept 9 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/Market.lean` | `OAI/Optimization/LinearProgramming/PriceGame/Market.lean` | No | trimmed: kept 10 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketActionsMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketActionsMachine.lean` | No | trimmed: kept 11 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentBits.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentBits.lean` | No | trimmed: kept 7 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentMachineAmplitude.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentMachineAmplitude.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentMachineBridge.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentMachineBridge.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentMachineCodec.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentMachineCodec.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentMachineEncoding.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentMachineEncoding.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentMachineRun.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentMachineRun.lean` | No | trimmed: kept 21 of 22 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentMachineSolution.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentMachineSolution.lean` | No | trimmed: kept 2 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentMachineStep.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentMachineStep.lean` | No | trimmed: kept 36 of 37 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentMachineTerminal.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentMachineTerminal.lean` | No | trimmed: kept 28 of 30 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentPath.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentPath.lean` | No | trimmed: kept 5 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentRoutes.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentRoutes.lean` | No | trimmed: kept 10 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentSolver.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentSolver.lean` | No | trimmed: kept 26 of 26 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentUnit.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketAugmentUnit.lean` | No | trimmed: kept 13 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketBid.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketBid.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketBitStack.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketBitStack.lean` | No | trimmed: kept 10 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketBitStackBridge.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketBitStackBridge.lean` | No | trimmed: kept 17 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketBitStackCanonical.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketBitStackCanonical.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketBitStackCanonicalCore.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketBitStackCanonicalCore.lean` | No | trimmed: kept 12 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketBitStackInput.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketBitStackInput.lean` | No | trimmed: kept 1 of 43 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketBitStackReadout.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketBitStackReadout.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketBitStackTable.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketBitStackTable.lean` | No | trimmed: kept 43 of 44 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketClearMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketClearMachine.lean` | No | trimmed: kept 10 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketCompute.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketCompute.lean` | No | trimmed: kept 11 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketContextMap.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketContextMap.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketDenominator.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketDenominator.lean` | No | trimmed: kept 3 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketExecutablePrices.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketExecutablePrices.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketExistence.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketExistence.lean` | No | trimmed: kept 6 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachine.lean` | No | trimmed: kept 16 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineAllocation.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineAllocation.lean` | No | trimmed: kept 38 of 38 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineAllocationSpec.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineAllocationSpec.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineCanonicalOutput.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineCanonicalOutput.lean` | No | trimmed: kept 1 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineGraph.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineGraph.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineModel.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineModel.lean` | No | trimmed: kept 16 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineOutput.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineOutput.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineOutputProgram.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineOutputProgram.lean` | No | trimmed: kept 2 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineOutputSpec.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineOutputSpec.lean` | No | trimmed: kept 2 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachinePaths.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachinePaths.lean` | No | trimmed: kept 19 of 24 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineRows.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketFlowMachineRows.lean` | No | trimmed: kept 31 of 32 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketGraph.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketGraph.lean` | No | trimmed: kept 29 of 29 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketGrid.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketGrid.lean` | No | trimmed: kept 5 of 32 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketInitializeBridge.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketInitializeBridge.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketInitializeMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketInitializeMachine.lean` | No | trimmed: kept 19 of 20 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketInputsMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketInputsMachine.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketLCMMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketLCMMachine.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketNumberBounds.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketNumberBounds.lean` | No | trimmed: kept 12 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketOptimum.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketOptimum.lean` | No | trimmed: kept 12 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketOptimumDual.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketOptimumDual.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketOutputsMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketOutputsMachine.lean` | No | trimmed: kept 14 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketPotentials.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketPotentials.lean` | No | trimmed: kept 47 of 57 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketPotentialsCost.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketPotentialsCost.lean` | No | trimmed: kept 18 of 47 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketScheduleMachine.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketScheduleMachine.lean` | No | trimmed: kept 23 of 23 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketSchedulePadding.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketSchedulePadding.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MarketSolverBounds.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MarketSolverBounds.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/Model.lean` | `OAI/Optimization/LinearProgramming/PriceGame/Model.lean` | No | trimmed: kept 8 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/Moment.lean` | `OAI/Optimization/LinearProgramming/PriceGame/Moment.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MomentConstants.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MomentConstants.lean` | Yes | trimmed: kept 19 of 20 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MomentGroups.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MomentGroups.lean` | Yes | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MomentLocal.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MomentLocal.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MomentLocalCost.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MomentLocalCost.lean` | No | trimmed: kept 3 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MomentRational.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MomentRational.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MomentScoreBound.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MomentScoreBound.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MomentThreshold.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MomentThreshold.lean` | No | trimmed: kept 11 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/MomentTrial.lean` | `OAI/Optimization/LinearProgramming/PriceGame/MomentTrial.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/OracleTrialCount.lean` | `OAI/Optimization/LinearProgramming/PriceGame/OracleTrialCount.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/Phases.lean` | `OAI/Optimization/LinearProgramming/PriceGame/Phases.lean` | No | trimmed: kept 17 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/PhasesIds.lean` | `OAI/Optimization/LinearProgramming/PriceGame/PhasesIds.lean` | No | trimmed: kept 6 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/PhasesOrder.lean` | `OAI/Optimization/LinearProgramming/PriceGame/PhasesOrder.lean` | No | trimmed: kept 13 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/PhasesSegment.lean` | `OAI/Optimization/LinearProgramming/PriceGame/PhasesSegment.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/PhasesTrace.lean` | `OAI/Optimization/LinearProgramming/PriceGame/PhasesTrace.lean` | No | trimmed: kept 12 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/RecursiveRecovery.lean` | `OAI/Optimization/LinearProgramming/PriceGame/RecursiveRecovery.lean` | No | trimmed: kept 3 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/Schedule.lean` | `OAI/Optimization/LinearProgramming/PriceGame/Schedule.lean` | No | trimmed: kept 31 of 33 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/Skeletons.lean` | `OAI/Optimization/LinearProgramming/PriceGame/Skeletons.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/States.lean` | `OAI/Optimization/LinearProgramming/PriceGame/States.lean` | No | trimmed: kept 15 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/StatesChargingScores.lean` | `OAI/Optimization/LinearProgramming/PriceGame/StatesChargingScores.lean` | No | trimmed: kept 9 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/StatesCommunication.lean` | `OAI/Optimization/LinearProgramming/PriceGame/StatesCommunication.lean` | No | trimmed: kept 2 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/StatesFeedback.lean` | `OAI/Optimization/LinearProgramming/PriceGame/StatesFeedback.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/StatesMass.lean` | `OAI/Optimization/LinearProgramming/PriceGame/StatesMass.lean` | No | trimmed: kept 20 of 24 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/StatesOracle.lean` | `OAI/Optimization/LinearProgramming/PriceGame/StatesOracle.lean` | No | trimmed: kept 12 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/StatesReachable.lean` | `OAI/Optimization/LinearProgramming/PriceGame/StatesReachable.lean` | No | trimmed: kept 39 of 45 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/StatesRestart.lean` | `OAI/Optimization/LinearProgramming/PriceGame/StatesRestart.lean` | No | trimmed: kept 1 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/StatesRounding.lean` | `OAI/Optimization/LinearProgramming/PriceGame/StatesRounding.lean` | No | trimmed: kept 16 of 22 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialCachedGrid.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialCachedGrid.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialComparisons.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialComparisons.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecution.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecution.lean` | No | trimmed: kept 9 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionAssemble.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionAssemble.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionAssembleFacts.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionAssembleFacts.lean` | No | trimmed: kept 8 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionCharge.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionCharge.lean` | No | trimmed: kept 3 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionChargeView.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionChargeView.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionChildren.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionChildren.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionComplexity.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionComplexity.lean` | No | trimmed: kept 11 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionInduction.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionInduction.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionMarket.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionMarket.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionMarketBounds.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionMarketBounds.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionPackets.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionPackets.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionReaches.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionReaches.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionSchedule.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionSchedule.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionSize.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionSize.lean` | No | trimmed: kept 11 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionStep.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionStep.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionTypes.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionTypes.lean` | No | trimmed: kept 22 of 22 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionWeightCost.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionWeightCost.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionWeightSize.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionWeightSize.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionWeights.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialExecutionWeights.lean` | No | trimmed: kept 5 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialLogDepth.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialLogDepth.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialMarketDataBounds.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialMarketDataBounds.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialMarketFractionSize.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialMarketFractionSize.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialPathGrid.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialPathGrid.lean` | No | trimmed: kept 16 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialQueryArithmetic.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialQueryArithmetic.lean` | No | trimmed: kept 10 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialQueryGrid.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialQueryGrid.lean` | No | trimmed: kept 13 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialQueryTraces.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialQueryTraces.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialRecursiveWeightBounds.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialRecursiveWeightBounds.lean` | No | trimmed: kept 7 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialWeightArithmetic.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialWeightArithmetic.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/TrialWireBound.lean` | `OAI/Optimization/LinearProgramming/PriceGame/TrialWireBound.lean` | No | trimmed: kept 11 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/VertexEncoding.lean` | `OAI/Optimization/LinearProgramming/PriceGame/VertexEncoding.lean` | No | trimmed: kept 1 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PriceGame/WeightCapPolynomial.lean` | `OAI/Optimization/LinearProgramming/PriceGame/WeightCapPolynomial.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/ArrayRAM.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/ArrayRAM.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/Bits.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/Bits.lean` | Yes | trimmed: kept 21 of 21 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/BridgeLayout.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/BridgeLayout.lean` | No | trimmed: kept 18 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/CodeLayout.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/CodeLayout.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/CompactDecoder.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/CompactDecoder.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/CopyRAM.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/CopyRAM.lean` | No | trimmed: kept 16 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/DecoderExit.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/DecoderExit.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/DecoderHeader.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/DecoderHeader.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/DecoderMath.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/DecoderMath.lean` | No | trimmed: kept 11 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/Ending.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/Ending.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/EndingCost.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/EndingCost.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/Finite.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/Finite.lean` | No | trimmed: kept 4 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/FirstCertificate.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/FirstCertificate.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/FrameOptimization.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/FrameOptimization.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/FrameOptimizationBits.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/FrameOptimizationBits.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/FrameOptimizationCompose.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/FrameOptimizationCompose.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/Gather.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/Gather.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/GatherPlan.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/GatherPlan.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/InputSize.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/InputSize.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/InvokeJoint.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/InvokeJoint.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/JointCell.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/JointCell.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/JointDatum.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/JointDatum.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/JointEncoder.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/JointEncoder.lean` | No | trimmed: kept 9 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/JointFrame.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/JointFrame.lean` | No | trimmed: kept 3 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/JointTraversal.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/JointTraversal.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/Layout.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/Layout.lean` | No | trimmed: kept 18 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/Matrix.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/Matrix.lean` | No | trimmed: kept 6 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/OptimalDecoder.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/OptimalDecoder.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/OutputSetup.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/OutputSetup.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/PassesRAM.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/PassesRAM.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/RAMBudget.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/RAMBudget.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/Raw.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/Raw.lean` | No | trimmed: kept 2 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/Ray.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/Ray.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/RayDecoder.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/RayDecoder.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/SavedPair.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/SavedPair.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/ScanRAM.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/ScanRAM.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/SecondOptimum.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/SecondOptimum.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/SecondRay.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/SecondRay.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/StageJoint.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/StageJoint.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/PrimalDual/UnpackFirst.lean` | `OAI/Optimization/LinearProgramming/PrimalDual/UnpackFirst.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/Array.lean` | `OAI/Optimization/LinearProgramming/RAM/Array.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/ArrayFill.lean` | `OAI/Optimization/LinearProgramming/RAM/ArrayFill.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/Basic.lean` | `GroupOptimization/LP/Basic.lean` | Yes | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/Call.lean` | `OAI/Optimization/LinearProgramming/RAM/Call.lean` | No | trimmed: kept 13 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallFrameView.lean` | `OAI/Optimization/LinearProgramming/RAM/CallFrameView.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallHeader.lean` | `OAI/Optimization/LinearProgramming/RAM/CallHeader.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallMemory.lean` | `OAI/Optimization/LinearProgramming/RAM/CallMemory.lean` | No | trimmed: kept 13 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallPrepared.lean` | `OAI/Optimization/LinearProgramming/RAM/CallPrepared.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableBase.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableBase.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableBoot.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableBoot.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableBootAddress.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableBootAddress.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableBootEven.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableBootEven.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableBootFill.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableBootFill.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableBootOps.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableBootOps.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableBootRestore.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableBootRestore.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableBootSave.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableBootSave.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableBootScalar.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableBootScalar.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableBootScalarStage.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableBootScalarStage.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableBootScatter.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableBootScatter.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableControl.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableControl.lean` | No | trimmed: kept 11 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableDecision.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableDecision.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableFallthrough.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableFallthrough.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableFiniteInput.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableFiniteInput.lean` | No | trimmed: kept 11 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableInvoke.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableInvoke.lean` | No | trimmed: kept 7 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableLPBoot.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableLPBoot.lean` | No | trimmed: kept 2 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableLocal.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableLocal.lean` | No | trimmed: kept 14 of 16 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableLocalFrame.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableLocalFrame.lean` | No | trimmed: kept 14 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableLocalRun.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableLocalRun.lean` | No | trimmed: kept 1 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableOddBase.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableOddBase.lean` | No | trimmed: kept 20 of 20 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableOddBlock.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableOddBlock.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableOddCalls.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableOddCalls.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableOddCounter.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableOddCounter.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableOddLeaf.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableOddLeaf.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableOddMemory.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableOddMemory.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableOddSingle.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableOddSingle.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallablePrepare.lean` | `OAI/Optimization/LinearProgramming/RAM/CallablePrepare.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallablePrepareBase.lean` | `OAI/Optimization/LinearProgramming/RAM/CallablePrepareBase.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallablePrepareHigh.lean` | `OAI/Optimization/LinearProgramming/RAM/CallablePrepareHigh.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallablePrepareLow.lean` | `OAI/Optimization/LinearProgramming/RAM/CallablePrepareLow.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallablePrepareStep.lean` | `OAI/Optimization/LinearProgramming/RAM/CallablePrepareStep.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallablePublicDecision.lean` | `OAI/Optimization/LinearProgramming/RAM/CallablePublicDecision.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableRawTapes.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableRawTapes.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableReentrant.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableReentrant.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableResume.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableResume.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableReturn.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableReturn.lean` | No | trimmed: kept 11 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableScalarReturn.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableScalarReturn.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableScopedAccess.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableScopedAccess.lean` | No | trimmed: kept 18 of 19 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableScopedClamp.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableScopedClamp.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableScopedRun.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableScopedRun.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableScopedSteps.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableScopedSteps.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableTwoBoot.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableTwoBoot.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableTwoHeader.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableTwoHeader.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/CallableWindow.lean` | `OAI/Optimization/LinearProgramming/RAM/CallableWindow.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/Code.lean` | `OAI/Optimization/LinearProgramming/RAM/Code.lean` | No | trimmed: kept 23 of 23 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/EvalWeaken.lean` | `OAI/Optimization/LinearProgramming/RAM/EvalWeaken.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/Execution.lean` | `OAI/Optimization/LinearProgramming/RAM/Execution.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/Footprint.lean` | `OAI/Optimization/LinearProgramming/RAM/Footprint.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/FrameClear.lean` | `OAI/Optimization/LinearProgramming/RAM/FrameClear.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/FrameFirst.lean` | `OAI/Optimization/LinearProgramming/RAM/FrameFirst.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/FrameFirstBounds.lean` | `OAI/Optimization/LinearProgramming/RAM/FrameFirstBounds.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/FrameFirstCall.lean` | `OAI/Optimization/LinearProgramming/RAM/FrameFirstCall.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/FrameFirstHeader.lean` | `OAI/Optimization/LinearProgramming/RAM/FrameFirstHeader.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/FrameHeaders.lean` | `OAI/Optimization/LinearProgramming/RAM/FrameHeaders.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/FramePack.lean` | `OAI/Optimization/LinearProgramming/RAM/FramePack.lean` | No | trimmed: kept 4 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/FrameReady.lean` | `OAI/Optimization/LinearProgramming/RAM/FrameReady.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/FrameStatic.lean` | `OAI/Optimization/LinearProgramming/RAM/FrameStatic.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/Layout.lean` | `OAI/Optimization/LinearProgramming/RAM/Layout.lean` | No | trimmed: kept 6 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/Loops.lean` | `OAI/Optimization/LinearProgramming/RAM/Loops.lean` | No | trimmed: kept 28 of 31 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/MatVec.lean` | `OAI/Optimization/LinearProgramming/RAM/MatVec.lean` | No | trimmed: kept 8 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/MinorLoadLoops.lean` | `OAI/Optimization/LinearProgramming/RAM/MinorLoadLoops.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/NatCast.lean` | `OAI/Optimization/LinearProgramming/RAM/NatCast.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/RAMArithmetic.lean` | `OAI/Optimization/LinearProgramming/RAM/RAMArithmetic.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/RAMCount.lean` | `OAI/Optimization/LinearProgramming/RAM/RAMCount.lean` | No | trimmed: kept 10 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/RAMDatum.lean` | `OAI/Optimization/LinearProgramming/RAM/RAMDatum.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/RAMFrame.lean` | `OAI/Optimization/LinearProgramming/RAM/RAMFrame.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/RAMIndex.lean` | `OAI/Optimization/LinearProgramming/RAM/RAMIndex.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/RAMPolynomial.lean` | `OAI/Optimization/LinearProgramming/RAM/RAMPolynomial.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/SafeRun.lean` | `OAI/Optimization/LinearProgramming/RAM/SafeRun.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/StrideCopy.lean` | `OAI/Optimization/LinearProgramming/RAM/StrideCopy.lean` | No | trimmed: kept 15 of 15 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/TapeBits.lean` | `OAI/Optimization/LinearProgramming/RAM/TapeBits.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/TermBounds.lean` | `OAI/Optimization/LinearProgramming/RAM/TermBounds.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/RAM/UniformFootprint.lean` | `OAI/Optimization/LinearProgramming/RAM/UniformFootprint.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/BankRead.lean` | `OAI/Optimization/LinearProgramming/Recovery/BankRead.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/BitEpoch.lean` | `OAI/Optimization/LinearProgramming/Recovery/BitEpoch.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/BundleSelect.lean` | `OAI/Optimization/LinearProgramming/Recovery/BundleSelect.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/ConstraintBases.lean` | `OAI/Optimization/LinearProgramming/Recovery/ConstraintBases.lean` | No | trimmed: kept 10 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/ConstraintBits.lean` | `OAI/Optimization/LinearProgramming/Recovery/ConstraintBits.lean` | No | trimmed: kept 1 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/DenseEncoding.lean` | `OAI/Optimization/LinearProgramming/Recovery/DenseEncoding.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/EpochHandles.lean` | `OAI/Optimization/LinearProgramming/Recovery/EpochHandles.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/EpochSetup.lean` | `OAI/Optimization/LinearProgramming/Recovery/EpochSetup.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/EquationWitness.lean` | `OAI/Optimization/LinearProgramming/Recovery/EquationWitness.lean` | No | trimmed: kept 3 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/FinalDual.lean` | `OAI/Optimization/LinearProgramming/Recovery/FinalDual.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/FinalPrimal.lean` | `OAI/Optimization/LinearProgramming/Recovery/FinalPrimal.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/FinalPrimalCode.lean` | `OAI/Optimization/LinearProgramming/Recovery/FinalPrimalCode.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/GeometricCall.lean` | `OAI/Optimization/LinearProgramming/Recovery/GeometricCall.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/GlobalCapacity.lean` | `OAI/Optimization/LinearProgramming/Recovery/GlobalCapacity.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/InitialOrientation.lean` | `OAI/Optimization/LinearProgramming/Recovery/InitialOrientation.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/InitialOrientationCall.lean` | `OAI/Optimization/LinearProgramming/Recovery/InitialOrientationCall.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/InitialOrientationCost.lean` | `OAI/Optimization/LinearProgramming/Recovery/InitialOrientationCost.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/InitialOrientationCostAddress.lean` | `OAI/Optimization/LinearProgramming/Recovery/InitialOrientationCostAddress.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/InitialOrientationCostPair.lean` | `OAI/Optimization/LinearProgramming/Recovery/InitialOrientationCostPair.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/InitialOrientationSize.lean` | `OAI/Optimization/LinearProgramming/Recovery/InitialOrientationSize.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/InitialOrientationTable.lean` | `OAI/Optimization/LinearProgramming/Recovery/InitialOrientationTable.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/InitialPair.lean` | `OAI/Optimization/LinearProgramming/Recovery/InitialPair.lean` | No | trimmed: kept 6 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/InitialPairBounds.lean` | `OAI/Optimization/LinearProgramming/Recovery/InitialPairBounds.lean` | No | trimmed: kept 9 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/InitialPairCopy.lean` | `OAI/Optimization/LinearProgramming/Recovery/InitialPairCopy.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/InitialPairCost.lean` | `OAI/Optimization/LinearProgramming/Recovery/InitialPairCost.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/InitialPairHeaders.lean` | `OAI/Optimization/LinearProgramming/Recovery/InitialPairHeaders.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/InitialPairParity.lean` | `OAI/Optimization/LinearProgramming/Recovery/InitialPairParity.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/InitialPairRun.lean` | `OAI/Optimization/LinearProgramming/Recovery/InitialPairRun.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/InitialPairShared.lean` | `OAI/Optimization/LinearProgramming/Recovery/InitialPairShared.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/InitialPairTranspose.lean` | `OAI/Optimization/LinearProgramming/Recovery/InitialPairTranspose.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/LP.lean` | `OAI/Optimization/LinearProgramming/Recovery/LP.lean` | No | trimmed: kept 6 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/Layout.lean` | `OAI/Optimization/LinearProgramming/Recovery/Layout.lean` | No | trimmed: kept 2 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/MaskedDecision.lean` | `OAI/Optimization/LinearProgramming/Recovery/MaskedDecision.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/MaskedDecisionBody.lean` | `OAI/Optimization/LinearProgramming/Recovery/MaskedDecisionBody.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/MaskedInput.lean` | `OAI/Optimization/LinearProgramming/Recovery/MaskedInput.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/MaskedLayout.lean` | `OAI/Optimization/LinearProgramming/Recovery/MaskedLayout.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/MaskedPairBounds.lean` | `OAI/Optimization/LinearProgramming/Recovery/MaskedPairBounds.lean` | No | trimmed: kept 8 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/MaskedPreparationCost.lean` | `OAI/Optimization/LinearProgramming/Recovery/MaskedPreparationCost.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/MaskedProgram.lean` | `OAI/Optimization/LinearProgramming/Recovery/MaskedProgram.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/MaskedProgramCode.lean` | `OAI/Optimization/LinearProgramming/Recovery/MaskedProgramCode.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/MaskedTable.lean` | `OAI/Optimization/LinearProgramming/Recovery/MaskedTable.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/Matrix.lean` | `OAI/Optimization/LinearProgramming/Recovery/Matrix.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/MeasuredLoop.lean` | `OAI/Optimization/LinearProgramming/Recovery/MeasuredLoop.lean` | Yes | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/MinorInline.lean` | `OAI/Optimization/LinearProgramming/Recovery/MinorInline.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/NumericCall.lean` | `OAI/Optimization/LinearProgramming/Recovery/NumericCall.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/OddBoundary.lean` | `OAI/Optimization/LinearProgramming/Recovery/OddBoundary.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/OddEpochAdvance.lean` | `OAI/Optimization/LinearProgramming/Recovery/OddEpochAdvance.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/OddEpochControl.lean` | `OAI/Optimization/LinearProgramming/Recovery/OddEpochControl.lean` | No | trimmed: kept 9 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/OddEpochModel.lean` | `OAI/Optimization/LinearProgramming/Recovery/OddEpochModel.lean` | No | trimmed: kept 16 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/OddEpochRun.lean` | `OAI/Optimization/LinearProgramming/Recovery/OddEpochRun.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/OddEpochStep.lean` | `OAI/Optimization/LinearProgramming/Recovery/OddEpochStep.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/OddReply.lean` | `OAI/Optimization/LinearProgramming/Recovery/OddReply.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/OracleInline.lean` | `OAI/Optimization/LinearProgramming/Recovery/OracleInline.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/OracleLayout.lean` | `OAI/Optimization/LinearProgramming/Recovery/OracleLayout.lean` | No | trimmed: kept 21 of 25 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/OracleSteps.lean` | `OAI/Optimization/LinearProgramming/Recovery/OracleSteps.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/Output.lean` | `OAI/Optimization/LinearProgramming/Recovery/Output.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PackedRows.lean` | `OAI/Optimization/LinearProgramming/Recovery/PackedRows.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairAccess.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairAccess.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairBuilder.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairBuilder.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairBuilderBounds.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairBuilderBounds.lean` | No | trimmed: kept 16 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairBuilderCall.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairBuilderCall.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairBuilderExport.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairBuilderExport.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairBuilderHeaders.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairBuilderHeaders.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairBuilderIO.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairBuilderIO.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairBuilderLayout.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairBuilderLayout.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairBuilderMeta.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairBuilderMeta.lean` | No | trimmed: kept 19 of 19 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairBuilderNumeric.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairBuilderNumeric.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairBuilderProgram.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairBuilderProgram.lean` | No | trimmed: kept 24 of 24 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairBuilderPublish.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairBuilderPublish.lean` | No | trimmed: kept 10 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairBuilderWorkers.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairBuilderWorkers.lean` | No | trimmed: kept 11 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairTime.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairTime.lean` | No | trimmed: kept 2 of 2 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairTimePolynomial.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairTimePolynomial.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairWidth.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairWidth.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PairWidthAlgebra.lean` | `OAI/Optimization/LinearProgramming/Recovery/PairWidthAlgebra.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PhysicalEpoch.lean` | `OAI/Optimization/LinearProgramming/Recovery/PhysicalEpoch.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PhysicalRestart.lean` | `OAI/Optimization/LinearProgramming/Recovery/PhysicalRestart.lean` | Yes | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PhysicalSupport.lean` | `OAI/Optimization/LinearProgramming/Recovery/PhysicalSupport.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/Presentation.lean` | `OAI/Optimization/LinearProgramming/Recovery/Presentation.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PriceEnvironment.lean` | `OAI/Optimization/LinearProgramming/Recovery/PriceEnvironment.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PriceHandler.lean` | `OAI/Optimization/LinearProgramming/Recovery/PriceHandler.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PriceMatrices.lean` | `OAI/Optimization/LinearProgramming/Recovery/PriceMatrices.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PriceResponse.lean` | `OAI/Optimization/LinearProgramming/Recovery/PriceResponse.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PriceReturn.lean` | `OAI/Optimization/LinearProgramming/Recovery/PriceReturn.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PriceTransfer.lean` | `OAI/Optimization/LinearProgramming/Recovery/PriceTransfer.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PrimalHeader.lean` | `OAI/Optimization/LinearProgramming/Recovery/PrimalHeader.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PrimalTable.lean` | `OAI/Optimization/LinearProgramming/Recovery/PrimalTable.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PrimalTableCode.lean` | `OAI/Optimization/LinearProgramming/Recovery/PrimalTableCode.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PrincipalFinish.lean` | `OAI/Optimization/LinearProgramming/Recovery/PrincipalFinish.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PrincipalHeight.lean` | `OAI/Optimization/LinearProgramming/Recovery/PrincipalHeight.lean` | No | trimmed: kept 9 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PrincipalMath.lean` | `OAI/Optimization/LinearProgramming/Recovery/PrincipalMath.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PrincipalProgram.lean` | `OAI/Optimization/LinearProgramming/Recovery/PrincipalProgram.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PrincipalRegisters.lean` | `OAI/Optimization/LinearProgramming/Recovery/PrincipalRegisters.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PrincipalRuntime.lean` | `OAI/Optimization/LinearProgramming/Recovery/PrincipalRuntime.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PrincipalTime.lean` | `OAI/Optimization/LinearProgramming/Recovery/PrincipalTime.lean` | No | trimmed: kept 18 of 18 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PrincipalWitnessReady.lean` | `OAI/Optimization/LinearProgramming/Recovery/PrincipalWitnessReady.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PublicInput.lean` | `OAI/Optimization/LinearProgramming/Recovery/PublicInput.lean` | No | trimmed: kept 10 of 10 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/Publish.lean` | `OAI/Optimization/LinearProgramming/Recovery/Publish.lean` | No | trimmed: kept 3 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/PublishOdd.lean` | `OAI/Optimization/LinearProgramming/Recovery/PublishOdd.lean` | No | trimmed: kept 7 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/ResidualROM.lean` | `OAI/Optimization/LinearProgramming/Recovery/ResidualROM.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/Restart.lean` | `OAI/Optimization/LinearProgramming/Recovery/Restart.lean` | No | trimmed: kept 9 of 23 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/RowGather.lean` | `OAI/Optimization/LinearProgramming/Recovery/RowGather.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/RowIndex.lean` | `OAI/Optimization/LinearProgramming/Recovery/RowIndex.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/Slack.lean` | `OAI/Optimization/LinearProgramming/Recovery/Slack.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/SlackRAM.lean` | `OAI/Optimization/LinearProgramming/Recovery/SlackRAM.lean` | No | trimmed: kept 14 of 14 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/SubspaceAccess.lean` | `OAI/Optimization/LinearProgramming/Recovery/SubspaceAccess.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/SubspaceBounds.lean` | `OAI/Optimization/LinearProgramming/Recovery/SubspaceBounds.lean` | No | trimmed: kept 12 of 12 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/SubspaceKernel.lean` | `OAI/Optimization/LinearProgramming/Recovery/SubspaceKernel.lean` | No | trimmed: kept 6 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/SupportBundle.lean` | `OAI/Optimization/LinearProgramming/Recovery/SupportBundle.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/SupportBundleContext.lean` | `OAI/Optimization/LinearProgramming/Recovery/SupportBundleContext.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/SupportContext.lean` | `OAI/Optimization/LinearProgramming/Recovery/SupportContext.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/SupportContextFrame.lean` | `OAI/Optimization/LinearProgramming/Recovery/SupportContextFrame.lean` | No | trimmed: kept 11 of 11 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/SupportFragment.lean` | `OAI/Optimization/LinearProgramming/Recovery/SupportFragment.lean` | No | trimmed: kept 4 of 9 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/SupportInit.lean` | `OAI/Optimization/LinearProgramming/Recovery/SupportInit.lean` | No | trimmed: kept 2 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/SupportRAM.lean` | `OAI/Optimization/LinearProgramming/Recovery/SupportRAM.lean` | No | trimmed: kept 11 of 17 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WireGeometry.lean` | `OAI/Optimization/LinearProgramming/Recovery/WireGeometry.lean` | No | trimmed: kept 3 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/Witness.lean` | `OAI/Optimization/LinearProgramming/Recovery/Witness.lean` | No | trimmed: kept 5 of 6 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessCall.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessCall.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessCallCode.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessCallCode.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessExport.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessExport.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessExportCore.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessExportCore.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessProgram.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessProgram.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessProgramBody.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessProgramBody.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessProgramBodyCode.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessProgramBodyCode.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessProgramCode.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessProgramCode.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessProgramData.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessProgramData.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessProgramInput.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessProgramInput.lean` | No | trimmed: kept 5 of 5 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessSolve.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessSolve.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessSolveCall.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessSolveCall.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessSolveCode.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessSolveCode.lean` | No | trimmed: kept 4 of 4 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessSolveSize.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessSolveSize.lean` | No | trimmed: kept 7 of 7 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessTable.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessTable.lean` | No | trimmed: kept 1 of 1 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessTableCells.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessTableCells.lean` | No | trimmed: kept 8 of 8 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessTableCore.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessTableCore.lean` | No | trimmed: kept 3 of 3 declarations |
| `lean/OAI/Optimization/LinearProgramming/Recovery/WitnessTableLayout.lean` | `OAI/Optimization/LinearProgramming/Recovery/WitnessTableLayout.lean` | No | trimmed: kept 13 of 13 declarations |
| `lean/OAI/Optimization/LinearProgramming/Specification.lean` | `GroupOptimization/LP/Core.lean` | Yes | trimmed: kept 9 of 10 declarations |

## leanprover/hex-arith

[https://github.com/leanprover/hex-arith](https://github.com/leanprover/hex-arith) at [`28ee623fae982665bc46301eaa50057c1ead224a`](https://github.com/leanprover/hex-arith/tree/28ee623fae982665bc46301eaa50057c1ead224a)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `HexArith/ExactDiv.lean` | `HexArith/ExactDiv.lean` | Yes | trimmed: kept 3 of 3 declarations |

## leanprover/hex-bareiss

[https://github.com/leanprover/hex-bareiss](https://github.com/leanprover/hex-bareiss) at [`fea7d537c14531b3a699530f5c7776f69f0ed9a9`](https://github.com/leanprover/hex-bareiss/tree/fea7d537c14531b3a699530f5c7776f69f0ed9a9)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `HexBareiss/Bareiss.lean` | `HexBareiss/Bareiss.lean` | Yes | trimmed: kept 89 of 118 declarations |
| `HexBareiss/BorderedMinor.lean` | `HexBareiss/BorderedMinor.lean` | No | trimmed: kept 5 of 7 declarations |

## leanprover/hex-bareiss-mathlib

[https://github.com/leanprover/hex-bareiss-mathlib](https://github.com/leanprover/hex-bareiss-mathlib) at [`cd1d120172a3476fdb43c4baf0d4e490a57d913a`](https://github.com/leanprover/hex-bareiss-mathlib/tree/cd1d120172a3476fdb43c4baf0d4e490a57d913a)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `HexBareissMathlib.lean` | `HexBareissMathlib.lean` | No | trimmed: kept 1 of 2 declarations |
| `HexBareissMathlib/Bareiss.lean` | `HexBareissMathlib/Bareiss.lean` | No | trimmed: kept 51 of 70 declarations |

## leanprover/hex-basic

[https://github.com/leanprover/hex-basic](https://github.com/leanprover/hex-basic) at [`38d0794d2a3dae4ca080b40e0694d212cc357f33`](https://github.com/leanprover/hex-basic/tree/38d0794d2a3dae4ca080b40e0694d212cc357f33)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `HexBasic.lean` | `HexBasic.lean` | No | trimmed: kept 0 of 0 declarations |
| `HexBasic/ArrayDecEq.lean` | `HexBasic/ArrayDecEq.lean` | No | trimmed: kept 1 of 4 declarations |
| `HexBasic/ExactDiv.lean` | `HexBasic/ExactDiv.lean` | No | trimmed: kept 3 of 11 declarations |
| `HexBasic/Fold.lean` | `HexBasic/Fold.lean` | No | trimmed: kept 19 of 31 declarations |
| `HexBasic/ListShim.lean` | `HexBasic/ListShim.lean` | No | trimmed: kept 1 of 1 declarations |
| `HexBasic/OfFn.lean` | `HexBasic/OfFn.lean` | No | trimmed: kept 3 of 20 declarations |
| `HexBasic/Vector/Modify.lean` | `HexBasic/Vector/Modify.lean` | No | trimmed: kept 9 of 9 declarations |

## leanprover/hex-determinant

[https://github.com/leanprover/hex-determinant](https://github.com/leanprover/hex-determinant) at [`dedc6f2f05b28ebeb66bb74c6d50f8975a67fa2e`](https://github.com/leanprover/hex-determinant/tree/dedc6f2f05b28ebeb66bb74c6d50f8975a67fa2e)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `HexDeterminant.lean` | `HexDeterminant.lean` | No | trimmed: kept 0 of 0 declarations |
| `HexDeterminant/CauchyBinet.lean` | `HexDeterminant/CauchyBinet.lean` | No | trimmed: kept 44 of 44 declarations |
| `HexDeterminant/ColumnLinear.lean` | `HexDeterminant/ColumnLinear.lean` | No | trimmed: kept 18 of 23 declarations |
| `HexDeterminant/Enumeration.lean` | `HexDeterminant/Enumeration.lean` | No | trimmed: kept 51 of 51 declarations |
| `HexDeterminant/Gram.lean` | `HexDeterminant/Gram.lean` | No | trimmed: kept 58 of 83 declarations |
| `HexDeterminant/LastRow.lean` | `HexDeterminant/LastRow.lean` | No | trimmed: kept 8 of 19 declarations |
| `HexDeterminant/Leibniz.lean` | `HexDeterminant/Leibniz.lean` | No | trimmed: kept 20 of 26 declarations |
| `HexDeterminant/Permutation.lean` | `HexDeterminant/Permutation.lean` | No | trimmed: kept 70 of 70 declarations |
| `HexDeterminant/RowOps.lean` | `HexDeterminant/RowOps.lean` | No | trimmed: kept 36 of 48 declarations |
| `HexDeterminant/Triangular.lean` | `HexDeterminant/Triangular.lean` | No | trimmed: kept 4 of 5 declarations |

## leanprover/hex-determinant-mathlib

[https://github.com/leanprover/hex-determinant-mathlib](https://github.com/leanprover/hex-determinant-mathlib) at [`001818150bfeffc8699696e5ae8733723959292b`](https://github.com/leanprover/hex-determinant-mathlib/tree/001818150bfeffc8699696e5ae8733723959292b)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `HexDeterminantMathlib/Core.lean` | `HexDeterminantMathlib/Core.lean` | No | trimmed: kept 0 of 0 declarations |
| `HexDeterminantMathlib/CorePlucker.lean` | `HexDeterminantMathlib/CorePlucker.lean` | No | trimmed: kept 22 of 49 declarations |
| `HexDeterminantMathlib/CoreTransport.lean` | `HexDeterminantMathlib/CoreTransport.lean` | No | trimmed: kept 24 of 79 declarations |
| `HexDeterminantMathlib/DesnanotJacobi.lean` | `HexDeterminantMathlib/DesnanotJacobi.lean` | Yes | trimmed: kept 24 of 24 declarations |

## leanprover/hex-gram-schmidt

[https://github.com/leanprover/hex-gram-schmidt](https://github.com/leanprover/hex-gram-schmidt) at [`b429e7229f1af397373da1da5ad1b06c8f9a8287`](https://github.com/leanprover/hex-gram-schmidt/tree/b429e7229f1af397373da1da5ad1b06c8f9a8287)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `HexGramSchmidt.lean` | `HexGramSchmidt.lean` | No | trimmed: kept 0 of 0 declarations |
| `HexGramSchmidt/Basic.lean` | `HexGramSchmidt/Basic.lean` | No | trimmed: kept 0 of 0 declarations |
| `HexGramSchmidt/Basic/IntCast.lean` | `HexGramSchmidt/Basic/IntCast.lean` | No | trimmed: kept 20 of 26 declarations |
| `HexGramSchmidt/Basic/Kernel.lean` | `HexGramSchmidt/Basic/Kernel.lean` | No | trimmed: kept 61 of 61 declarations |
| `HexGramSchmidt/Basic/Linearity.lean` | `HexGramSchmidt/Basic/Linearity.lean` | No | trimmed: kept 69 of 82 declarations |
| `HexGramSchmidt/Basic/Rat.lean` | `HexGramSchmidt/Basic/Rat.lean` | No | trimmed: kept 28 of 34 declarations |
| `HexGramSchmidt/Int.lean` | `HexGramSchmidt/Int.lean` | No | trimmed: kept 0 of 0 declarations |
| `HexGramSchmidt/Int/Canonical.lean` | `HexGramSchmidt/Int/Canonical.lean` | No | trimmed: kept 37 of 43 declarations |
| `HexGramSchmidt/Int/Combination.lean` | `HexGramSchmidt/Int/Combination.lean` | No | trimmed: kept 29 of 48 declarations |
| `HexGramSchmidt/Int/Core.lean` | `HexGramSchmidt/Int/Core.lean` | No | trimmed: kept 88 of 92 declarations |
| `HexGramSchmidt/Int/Correspondence.lean` | `HexGramSchmidt/Int/Correspondence.lean` | No | trimmed: kept 13 of 18 declarations |
| `HexGramSchmidt/Int/Invariant.lean` | `HexGramSchmidt/Int/Invariant.lean` | No | trimmed: kept 32 of 32 declarations |
| `HexGramSchmidt/Int/Scaled.lean` | `HexGramSchmidt/Int/Scaled.lean` | No | trimmed: kept 36 of 36 declarations |
| `HexGramSchmidt/Update.lean` | `HexGramSchmidt/Update.lean` | No | trimmed: kept 13 of 21 declarations |

## leanprover/hex-gram-schmidt-mathlib

[https://github.com/leanprover/hex-gram-schmidt-mathlib](https://github.com/leanprover/hex-gram-schmidt-mathlib) at [`c5c8f0561e94b06af7a05e2938ecdc07bc02d325`](https://github.com/leanprover/hex-gram-schmidt-mathlib/tree/c5c8f0561e94b06af7a05e2938ecdc07bc02d325)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `HexGramSchmidtMathlib/Basic.lean` | `HexGramSchmidtMathlib/Basic.lean` | Yes | trimmed: kept 15 of 17 declarations |
| `HexGramSchmidtMathlib/Int.lean` | `HexGramSchmidtMathlib/Int.lean` | No | trimmed: kept 0 of 0 declarations |
| `HexGramSchmidtMathlib/Int/Augmented.lean` | `HexGramSchmidtMathlib/Int/Augmented.lean` | No | trimmed: kept 19 of 20 declarations |
| `HexGramSchmidtMathlib/Int/GramDet.lean` | `HexGramSchmidtMathlib/Int/GramDet.lean` | No | trimmed: kept 63 of 63 declarations |
| `HexGramSchmidtMathlib/Int/RowAdd.lean` | `HexGramSchmidtMathlib/Int/RowAdd.lean` | No | trimmed: kept 21 of 28 declarations |
| `HexGramSchmidtMathlib/Int/Swap.lean` | `HexGramSchmidtMathlib/Int/Swap.lean` | No | trimmed: kept 19 of 20 declarations |
| `HexGramSchmidtMathlib/Update.lean` | `HexGramSchmidtMathlib/Update.lean` | No | trimmed: kept 23 of 25 declarations |

## leanprover/hex-lll

[https://github.com/leanprover/hex-lll](https://github.com/leanprover/hex-lll) at [`5676b60afa8401aea99c77091e94152d07e9c222`](https://github.com/leanprover/hex-lll/tree/5676b60afa8401aea99c77091e94152d07e9c222)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `HexLLL.lean` | `HexLLL.lean` | Yes | trimmed: kept 0 of 0 declarations |
| `HexLLL/Lattice.lean` | `HexLLL/Lattice.lean` | No | trimmed: kept 5 of 6 declarations |
| `HexLLL/Native.lean` | `HexLLL/Native.lean` | No | trimmed: kept 26 of 31 declarations |
| `HexLLL/Reduced.lean` | `HexLLL/Reduced.lean` | No | trimmed: kept 2 of 18 declarations |

## leanprover/hex-lll-theory

[https://github.com/leanprover/hex-lll-theory](https://github.com/leanprover/hex-lll-theory) at [`761108380d7bdae23181785d52703b4883388da1`](https://github.com/leanprover/hex-lll-theory/tree/761108380d7bdae23181785d52703b4883388da1)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `HexLLLMathlib/IntegerLattice.lean` | `HexLLLMathlib/IntegerLattice.lean` | No | trimmed: kept 2 of 14 declarations |
| `HexLLLMathlib/Reduction.lean` | `HexLLLMathlib/Reduction.lean` | Yes | trimmed: kept 2 of 4 declarations |
| `HexLLLMathlib/ReductionInvariant.lean` | `HexLLLMathlib/ReductionInvariant.lean` | No | trimmed: kept 55 of 58 declarations |
| `HexLLLMathlib/ShortVector.lean` | `HexLLLMathlib/ShortVector.lean` | Yes | trimmed: kept 1 of 2 declarations |
| `HexLLLMathlib/State.lean` | `HexLLLMathlib/State.lean` | No | trimmed: kept 3 of 3 declarations |

## leanprover/hex-matrix

[https://github.com/leanprover/hex-matrix](https://github.com/leanprover/hex-matrix) at [`3ce0f3dcaf3b51a23af13aa15f8524f387aa015f`](https://github.com/leanprover/hex-matrix/tree/3ce0f3dcaf3b51a23af13aa15f8524f387aa015f)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `HexMatrix.lean` | `HexMatrix.lean` | No | trimmed: kept 0 of 0 declarations |
| `HexMatrix/Basic.lean` | `HexMatrix/Basic.lean` | No | trimmed: kept 91 of 123 declarations |
| `HexMatrix/DotProduct.lean` | `HexMatrix/DotProduct.lean` | No | trimmed: kept 4 of 15 declarations |
| `HexMatrix/Elementary.lean` | `HexMatrix/Elementary.lean` | No | trimmed: kept 15 of 51 declarations |
| `HexMatrix/ElementaryAlgebra.lean` | `HexMatrix/ElementaryAlgebra.lean` | No | trimmed: kept 6 of 33 declarations |
| `HexMatrix/Gram.lean` | `HexMatrix/Gram.lean` | No | trimmed: kept 3 of 10 declarations |
| `HexMatrix/Lattice.lean` | `HexMatrix/Lattice.lean` | No | trimmed: kept 1 of 9 declarations |
| `HexMatrix/MatrixAlgebra.lean` | `HexMatrix/MatrixAlgebra.lean` | No | trimmed: kept 6 of 34 declarations |
| `HexMatrix/Submatrix.lean` | `HexMatrix/Submatrix.lean` | No | trimmed: kept 3 of 31 declarations |
| `HexMatrix/Vector/Insert.lean` | `HexMatrix/Vector/Insert.lean` | No | trimmed: kept 7 of 7 declarations |

## leanprover/hex-matrix-mathlib

[https://github.com/leanprover/hex-matrix-mathlib](https://github.com/leanprover/hex-matrix-mathlib) at [`60118ab8450fe128d4eb496ed27a83421081814a`](https://github.com/leanprover/hex-matrix-mathlib/tree/60118ab8450fe128d4eb496ed27a83421081814a)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `HexMatrixMathlib/Basic.lean` | `HexMatrixMathlib/Basic.lean` | No | trimmed: kept 2 of 7 declarations |
| `HexMatrixMathlib/Gram.lean` | `HexMatrixMathlib/Gram.lean` | No | trimmed: kept 1 of 1 declarations |
| `HexMatrixMathlib/Submatrix.lean` | `HexMatrixMathlib/Submatrix.lean` | No | trimmed: kept 1 of 2 declarations |
| `HexMatrixMathlib/Vector.lean` | `HexMatrixMathlib/Vector.lean` | No | trimmed: kept 5 of 8 declarations |

## leanprover/hex-row-reduce

[https://github.com/leanprover/hex-row-reduce](https://github.com/leanprover/hex-row-reduce) at [`e0457cf4a48eecc7c78922cef6f5f8616f0e9a42`](https://github.com/leanprover/hex-row-reduce/tree/e0457cf4a48eecc7c78922cef6f5f8616f0e9a42)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `HexRowReduce.lean` | `HexRowReduce.lean` | No | trimmed: kept 0 of 0 declarations |
| `HexRowReduce/Span.lean` | `HexRowReduce/Span.lean` | No | trimmed: kept 2 of 18 declarations |

## leanprover/hex-row-reduce-mathlib

[https://github.com/leanprover/hex-row-reduce-mathlib](https://github.com/leanprover/hex-row-reduce-mathlib) at [`22934275fd44d164042a961a7c181391eca57310`](https://github.com/leanprover/hex-row-reduce-mathlib/tree/22934275fd44d164042a961a7c181391eca57310)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `HexRowReduceMathlib/RankSpanNullspace.lean` | `HexRowReduceMathlib/RankSpanNullspace.lean` | No | trimmed: kept 1 of 11 declarations |

## cslib-community/cslib-frontier

[https://github.com/cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier) at [`6a504006935b57c5a45cc64fdf597ec883724ea5`](https://github.com/cslib-community/cslib-frontier/tree/6a504006935b57c5a45cc64fdf597ec883724ea5)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/Append.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/Append.lean` | No | trimmed: kept 1 of 1 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/Comp.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/Comp.lean` | No | trimmed: kept 2 of 6 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/CopyWord.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/CopyWord.lean` | No | trimmed: kept 6 of 6 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/Encoding.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/Encoding.lean` | No | trimmed: kept 1 of 1 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/Foldl.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/Foldl.lean` | No | trimmed: kept 1 of 1 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/Id.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/Id.lean` | No | trimmed: kept 8 of 8 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/Ite.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/Ite.lean` | No | trimmed: kept 2 of 2 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/IterateWhileLayout.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/IterateWhileLayout.lean` | No | trimmed: kept 22 of 22 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/TidyNormalForm.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/TidyNormalForm.lean` | No | trimmed: kept 1 of 1 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/Transducer.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/Transducer.lean` | No | trimmed: kept 1 of 2 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/ZipTransducer.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/ZipTransducer.lean` | No | trimmed: kept 2 of 3 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigO/Bounds.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigO/Bounds.lean` | No | trimmed: kept 11 of 14 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigO/Pi.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigO/Pi.lean` | No | trimmed: kept 3 of 6 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigO/PolyTime.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigO/PolyTime.lean` | No | trimmed: kept 1 of 1 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigOLe.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigOLe.lean` | No | trimmed: kept 17 of 19 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Degree.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Degree.lean` | No | trimmed: kept 21 of 24 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Degree/BitString.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Degree/BitString.lean` | No | trimmed: kept 3 of 4 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Degree/Bounds.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Degree/Bounds.lean` | No | trimmed: kept 5 of 7 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Degree/Primitives.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Degree/Primitives.lean` | No | trimmed: kept 5 of 6 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Fold.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Fold.lean` | No | trimmed: kept 2 of 2 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Lists.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Lists.lean` | No | trimmed: kept 15 of 25 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime.lean` | No | trimmed: kept 16 of 21 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Basic.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Basic.lean` | No | trimmed: kept 20 of 32 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/BitString.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/BitString.lean` | No | trimmed: kept 2 of 68 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Bounds.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Bounds.lean` | No | trimmed: kept 1 of 2 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Fold.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Fold.lean` | No | trimmed: kept 5 of 8 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Int/Binary.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Int/Binary.lean` | No | trimmed: kept 19 of 42 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/List.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/List.lean` | No | trimmed: kept 40 of 95 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat.lean` | No | trimmed: kept 10 of 24 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/Binary.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/Binary.lean` | No | trimmed: kept 3 of 44 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/BinaryDiv.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/BinaryDiv.lean` | No | trimmed: kept 4 of 6 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/Gcd.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/Gcd.lean` | No | trimmed: kept 16 of 38 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Option.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Option.lean` | No | trimmed: kept 1 of 5 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Pi.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Pi.lean` | No | trimmed: kept 2 of 3 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Plain.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Plain.lean` | No | trimmed: kept 10 of 13 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Rat.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Rat.lean` | No | trimmed: kept 1 of 32 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Primitives.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/Primitives.lean` | No | trimmed: kept 7 of 22 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Deterministic.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Deterministic.lean` | No | trimmed: kept 7 of 20 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Bool.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Bool.lean` | No | trimmed: kept 2 of 5 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Capabilities.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Capabilities.lean` | No | trimmed: kept 4 of 4 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Frame/Basic.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Frame/Basic.lean` | No | trimmed: kept 11 of 13 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Frame/Lookup.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Frame/Lookup.lean` | No | trimmed: kept 6 of 6 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/IntBinary.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/IntBinary.lean` | No | trimmed: kept 2 of 6 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Length.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Length.lean` | No | trimmed: kept 2 of 5 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/List.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/List.lean` | No | trimmed: kept 8 of 8 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/List/Size.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/List/Size.lean` | No | trimmed: kept 4 of 6 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Nat/Arithmetic.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Nat/Arithmetic.lean` | No | trimmed: kept 9 of 10 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Nat/Bits.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Nat/Bits.lean` | No | trimmed: kept 4 of 4 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Nat/Division.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Nat/Division.lean` | No | trimmed: kept 5 of 5 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Nat/Subtraction.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Nat/Subtraction.lean` | No | trimmed: kept 9 of 9 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Nat/Words.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Nat/Words.lean` | No | trimmed: kept 2 of 6 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Option.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Option.lean` | No | trimmed: kept 4 of 4 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Pair.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Pair.lean` | No | trimmed: kept 8 of 8 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Pi.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Pi.lean` | No | trimmed: kept 3 of 4 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Rat.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Rat.lean` | No | trimmed: kept 3 of 17 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Sum.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Sum.lean` | No | trimmed: kept 3 of 4 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Unary.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Unary.lean` | No | trimmed: kept 2 of 2 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/WordEquality.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/WordEquality.lean` | No | trimmed: kept 3 of 3 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/BinaryAddition.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/BinaryAddition.lean` | No | trimmed: kept 8 of 13 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/BinaryComparison.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/BinaryComparison.lean` | No | trimmed: kept 8 of 18 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/BinaryNormalization.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/BinaryNormalization.lean` | No | trimmed: kept 3 of 3 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/CodecWordMachines.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/CodecWordMachines.lean` | No | trimmed: kept 4 of 8 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/ConditionalMachine.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/ConditionalMachine.lean` | No | trimmed: kept 1 of 1 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/DecoderPrimitives.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/DecoderPrimitives.lean` | No | trimmed: kept 4 of 7 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/DecoderWordMachines.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/DecoderWordMachines.lean` | No | trimmed: kept 8 of 8 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/DegreeClosure.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/DegreeClosure.lean` | No | trimmed: kept 3 of 3 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/DegreeComposition.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/DegreeComposition.lean` | Yes | trimmed: kept 1 of 1 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/DegreeOptionPrimitives.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/DegreeOptionPrimitives.lean` | No | trimmed: kept 3 of 4 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/DegreePrimitives.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/DegreePrimitives.lean` | No | trimmed: kept 6 of 14 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/EqualityPrimitives.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/EqualityPrimitives.lean` | No | trimmed: kept 6 of 6 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/FoldCompiler.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/FoldCompiler.lean` | No | trimmed: kept 11 of 11 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/FrameMachines.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/FrameMachines.lean` | No | trimmed: kept 8 of 9 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelAppend.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelAppend.lean` | No | trimmed: kept 2 of 4 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelComp.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelComp.lean` | No | trimmed: kept 4 of 20 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelFacts.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelFacts.lean` | No | trimmed: kept 3 of 3 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelIte.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelIte.lean` | No | trimmed: kept 10 of 12 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelIterateWhile.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelIterateWhile.lean` | No | trimmed: kept 15 of 16 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelNormalForm.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelNormalForm.lean` | No | trimmed: kept 21 of 26 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelOnWords.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelOnWords.lean` | No | trimmed: kept 3 of 4 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelReverse.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelReverse.lean` | No | trimmed: kept 10 of 11 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelTransducer.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelTransducer.lean` | No | trimmed: kept 15 of 16 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelZeroSpace.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelZeroSpace.lean` | No | trimmed: kept 5 of 10 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelZipTransducer.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelZipTransducer.lean` | No | trimmed: kept 27 of 28 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/LinearCodecPrimitives.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/LinearCodecPrimitives.lean` | No | trimmed: kept 5 of 5 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/LinearPrimitives.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/LinearPrimitives.lean` | No | trimmed: kept 4 of 4 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/NormalForm.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/NormalForm.lean` | No | trimmed: kept 7 of 8 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/OCombinators.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/OCombinators.lean` | No | trimmed: kept 13 of 14 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/OLoops.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/OLoops.lean` | No | trimmed: kept 2 of 3 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/OOptionPrimitives.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/OOptionPrimitives.lean` | No | trimmed: kept 1 of 1 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/OPrimitives.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/OPrimitives.lean` | Yes | trimmed: kept 3 of 3 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/OneWorkTape.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/OneWorkTape.lean` | No | trimmed: kept 13 of 15 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimeBinaryDivision.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimeBinaryDivision.lean` | No | trimmed: kept 4 of 5 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimeBinaryPrimitives.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimeBinaryPrimitives.lean` | No | trimmed: kept 3 of 5 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimeListLookup.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimeListLookup.lean` | No | trimmed: kept 3 of 7 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimeListPrimitives.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimeListPrimitives.lean` | No | trimmed: kept 21 of 31 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimeListToBits.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimeListToBits.lean` | No | trimmed: kept 1 of 1 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimeLoops.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimeLoops.lean` | No | trimmed: kept 6 of 17 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimeOptionPrimitives.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimeOptionPrimitives.lean` | No | trimmed: kept 3 of 6 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimePiPrimitives.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimePiPrimitives.lean` | No | trimmed: kept 3 of 6 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimePrimitives.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/PolyTimePrimitives.lean` | No | trimmed: kept 22 of 27 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/ResourceFacts.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/ResourceFacts.lean` | No | trimmed: kept 4 of 5 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/UnaryMachines.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/UnaryMachines.lean` | No | trimmed: kept 2 of 2 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/WordMachines.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/WordMachines.lean` | No | trimmed: kept 2 of 7 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/WordPredicates.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/WordPredicates.lean` | No | trimmed: kept 3 of 3 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Machine.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Machine.lean` | No | trimmed: kept 2 of 15 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Machine/Equivalence.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Machine/Equivalence.lean` | No | trimmed: kept 5 of 29 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Machine/ExtendTapes.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Machine/ExtendTapes.lean` | No | trimmed: kept 3 of 19 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Machine/WorkCursor.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Machine/WorkCursor.lean` | No | trimmed: kept 1 of 20 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Nondeterministic.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Nondeterministic.lean` | No | trimmed: kept 2 of 2 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/Branch.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/Branch.lean` | No | trimmed: kept 5 of 7 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/ClearShadowed.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/ClearShadowed.lean` | No | trimmed: kept 12 of 14 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/ExtendTapes.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/ExtendTapes.lean` | No | trimmed: kept 5 of 6 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/ExtendTapesView.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/ExtendTapesView.lean` | No | trimmed: kept 3 of 7 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/InputFromTape.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/InputFromTape.lean` | No | trimmed: kept 12 of 14 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/MarkWork.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/MarkWork.lean` | No | trimmed: kept 4 of 4 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/OutputToTape.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/OutputToTape.lean` | No | trimmed: kept 5 of 7 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/Sequential.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/Sequential.lean` | No | trimmed: kept 4 of 8 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/Shadow.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/Shadow.lean` | No | trimmed: kept 19 of 21 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/Tidy/Basic.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/Tidy/Basic.lean` | No | trimmed: kept 3 of 3 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/Tidy/Defs.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/Tidy/Defs.lean` | No | trimmed: kept 1 of 1 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/TransformsTapes.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/TransformsTapes.lean` | No | trimmed: kept 2 of 2 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/WhileInput.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/WhileInput.lean` | No | trimmed: kept 2 of 11 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/PolyTime.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/PolyTime.lean` | No | trimmed: kept 5 of 5 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds.lean` | No | trimmed: kept 3 of 5 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Degree.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Degree.lean` | No | trimmed: kept 12 of 12 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial.lean` | No | trimmed: kept 12 of 13 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/Run.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/Run.lean` | No | trimmed: kept 7 of 13 declarations |
| `CslibFrontier/Computability/Machines/Turing/MultiTape/TapeLemmas.lean` | `CslibFrontier/Computability/Machines/Turing/MultiTape/TapeLemmas.lean` | No | trimmed: kept 20 of 22 declarations |
| `CslibFrontier/Foundations/Data/BitString/List/Binary.lean` | `CslibFrontier/Foundations/Data/BitString/List/Binary.lean` | No | trimmed: kept 4 of 20 declarations |
| `CslibFrontier/Foundations/Data/Fin/Tuple.lean` | `CslibFrontier/Foundations/Data/Fin/Tuple.lean` | No | trimmed: kept 1 of 1 declarations |
| `CslibFrontier/Foundations/Data/List/Append.lean` | `CslibFrontier/Foundations/Data/List/Append.lean` | No | trimmed: kept 1 of 12 declarations |
| `CslibFrontier/Foundations/Data/List/Fold.lean` | `CslibFrontier/Foundations/Data/List/Fold.lean` | No | trimmed: kept 2 of 6 declarations |
| `CslibFrontier/Foundations/Data/Nat/BinarySize.lean` | `CslibFrontier/Foundations/Data/Nat/BinarySize.lean` | No | trimmed: kept 5 of 11 declarations |
| `CslibFrontier/Foundations/Data/Nat/Bits.lean` | `CslibFrontier/Foundations/Data/Nat/Bits.lean` | No | trimmed: kept 4 of 11 declarations |
| `CslibFrontier/Foundations/Data/Nat/PolynomialBound/Closure.lean` | `CslibFrontier/Foundations/Data/Nat/PolynomialBound/Closure.lean` | No | trimmed: kept 6 of 18 declarations |
| `CslibFrontier/Foundations/LinearAlgebra/Matrix/Farkas.lean` | `CslibFrontier/Foundations/LinearAlgebra/Matrix/Farkas.lean` | No | trimmed: kept 2 of 4 declarations |
| `CslibFrontier/Foundations/LinearAlgebra/Matrix/FourierMotzkin.lean` | `CslibFrontier/Foundations/LinearAlgebra/Matrix/FourierMotzkin.lean` | No | trimmed: kept 16 of 16 declarations |
| `CslibFrontier/Init.lean` | `CslibFrontier/Init.lean` | No | trimmed: kept 0 of 0 declarations |
| `CslibFrontier/Tactic/EncLen.lean` | `CslibFrontier/Tactic/EncLen.lean` | No | trimmed: kept 1 of 1 declarations |
| `CslibFrontier/Tactic/LogSpace/Init.lean` | `CslibFrontier/Tactic/LogSpace/Init.lean` | No | trimmed: kept 0 of 0 declarations |
| `CslibFrontier/Tactic/PolyTime/Init.lean` | `CslibFrontier/Tactic/PolyTime/Init.lean` | No | trimmed: kept 6 of 15 declarations |

## YaelDillies/misc-yd

[https://github.com/YaelDillies/misc-yd](https://github.com/YaelDillies/misc-yd) at [`f2f1d413b681dfd7a0f0e8481aee3ab7e0bae7ba`](https://github.com/YaelDillies/misc-yd/tree/f2f1d413b681dfd7a0f0e8481aee3ab7e0bae7ba)

| Upstream path | Distributed path | Adapted before trimming | Selection |
|---|---|---|---|
| `MiscYD/AddCombi/Kneser/Kneser.lean` | `GroupOptimization/Wall/Kneser.lean` | Yes | trimmed: kept 8 of 9 declarations |
| `MiscYD/AddCombi/Kneser/MulStab.lean` | `GroupOptimization/Wall/MulStab.lean` | Yes | trimmed: kept 35 of 49 declarations |
