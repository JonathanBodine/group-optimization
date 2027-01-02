## Sections 11–14. Signed graphs and transversals

The signatures use the definitions in `GroupOptimization.DeltaModularIP.SignedCycles`.
The Note column lists related results, including partial matches. Names without a
`GroupOptimization.` prefix there start in `GroupOptimization.DeltaModularIP.Shared`.

Theorem 11.3 uses [the matrices and column masks](../Lemmas/SignedGraphsAndTransversals.lean).
The construction in the proof recovers terminal lists, adds two vertices and two
auxiliary columns, and calls the graphic host reduction of Lemma 11.2. The proof uses
the separate host embeddings and export identities of Appendix F. After setting the
fresh columns to zero and removing the auxiliary columns it assembles the charts.
The sign comparison in the proof varies the coupling signs independently in each block.
The same program must satisfy both polynomial bounds in `BitRun`. The packing numbers
are used to describe the minors and are absent from the input and requested output.
The [minor formula](../Lemmas/SignedGraphsAndTransversals.lean)
is a separate conclusion about the same output.

Definition 12.1 ([`TraceTable.Exchange`](../SignedGraphs.lean)) asks for one
step list for each pair of entries. The table has finitely many entries over any
abelian group. The circuit decomposition
uses only finite sums and differences of labels. Lemma 12.4 records such a list in
[`FlowTables.Steps`](../Lemmas/SignedGraphsAndTransversals.lean).
The three full sums recover the second entry from the first.
[`WithinMoves`](../Lemmas/SignedGraphsAndTransversals.lean) chooses a sublist
of those same steps, so the cost inequality applies to the retained moves.

Lemma 12.2(ii) gives the [root inequalities](../Shared/RootInequalities.lean)
whenever the two endpoint costs are finite. Theorem 12.5 requires the inequalities
only when all four costs are finite.

For Lemma 12.2(iv), the [challenge](../Lemmas/SignedGraphsAndTransversals.lean) and the
[public library predicate](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/Definitions.lean)
charge fraction [decoding](../Lemmas/SignedGraphsAndTransversals.lean) and search together.
For a table with at most m entries, both require at most K(m² + 1) operations
and `StrongRun` for the same cutoff. Both check the [decoded registers](../Lemmas/SignedGraphsAndTransversals.lean)
and [every primitive result](../Lemmas/SignedGraphsAndTransversals.lean)
of the search, including discarded results. The unit supplied by
[`start`](../Algorithms.lean) can pass through the three
[copy instructions](../Lemmas/SignedGraphsAndTransversals.lean).
All [arithmetic results](../Lemmas/SignedGraphsAndTransversals.lean),
including both outputs of division with remainder, must be weights, T, 2 or
endpoints `2T / 2^j` for 0 ≤ j ≤ m + 1. Each result other than a weight must fit
in `ratSize T + m + 1` bits.

In the library, [`exchangeProperty`](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/ProximityForSignedFlowsWithTables.lean)
uses the [cutoff proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/ExchangeProperty.lean)
with K = 100 and [register width](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/ComposingUnitTransfersAndPenalty.lean)
at most 2L + m + 4, where L is the maximum initial register width.
Forming 2 as 1 + 1 costs one operation. If `(t, 2t]` contains no weight, the search
[selects t from the pair (t, 2)](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/ExchangeProperty.lean).
This keeps t unchanged without computing a rational zero.

Proposition 13.7(i) uses `Cutwidth.WordPackingAtMost`, `Cutwidth.imbalance` and
`Cutwidth.width` with permutation ranks. Given only H, the algorithm
finds an optimal order and greedily hits intervals. The [cutwidth ω′](../Lemmas/SignedGraphsAndTransversals.lean) ≤ ω(a, q, b)
gives the bit-time exponent O(ω′+1) and both deletion bounds.
The [output](../Lemmas/SignedGraphsAndTransversals.lean) gives the order, a vertex set X and exactly the edges incident to X.
After either deletion the double cover is acyclic and the same switching
of V(H), equal to 1 on X, makes every remaining edge directed.

Proposition 13.9 uses `VertexLengths.P g cdl 0` for P₀. Each qualifying
[list](../Lemmas/SignedGraphsAndTransversals.lean) certifies a
[subgraph](../Shared/Flows.lean) of weight at most F₀a₀ that retains a cycle
of nonzero label after any deletion of at most cdl vertices. In Appendix M, each
deletion misses a triple with two surviving paths
or one of cdl + 1 disjoint cycles.

Theorem 14.1 and Lemmas 14.2–14.3 use [`SignedCycles.PositiveSets`](../Shared/Tests.lean),
the abbreviation for [`Transversal.Reward`](../Shared/Tests.lean),
for the standing assumptions on the ring family and reward.
In Lemma 14.3 the proof tests one primary component per prime.
[`GroupTests`](../Shared/Tests.lean) requires Boolean outputs
whose conjunction detects the group equation.

| Statement | Declaration | Status | Note | Challenge |
|---|---|---|---|---|
| **Lemma 11.1**<br>Terminal differences in connected blocks<br>`lem:signed:connected` | `GroupOptimization.DeltaModularIP.terminalDifferencesInConnectedBlocks`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/TerminalDifferencesInConnectedBlocks.lean#L167) | proved (library source) | `PortSign.readTriangle`<br>`PortSign.channelTU`<br>`PortMinor.multiple` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L723) · [Configuration](../Lemmas/SignedGraphsAndTransversals/TerminalDifferencesInConnectedBlocks.json) |
| **Lemma 11.2**<br>Graphic host reduction<br>`lem:signed:host` | `GroupOptimization.DeltaModularIP.graphicHostReduction`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/GraphicHostReduction.lean#L17) | proved (library source) | — | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L744) · [Configuration](../Lemmas/SignedGraphsAndTransversals/GraphicHostReduction.json) |
| **Theorem 11.3**<br>Three terminals and the minor set<br>`thm:signed:three` | `GroupOptimization.DeltaModularIP.threeTerminalsAndTheMinorSet`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/ThreeTerminalsAndTheMinorSet.lean#L2123) | proved (library source) | `Terminals.Frame.Valid`<br>`ThreeRead.signedDet`<br>`ThreeRead.powers`<br>`Gain.Reading.packBound` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L765) · [Configuration](../Lemmas/SignedGraphsAndTransversals/ThreeTerminalsAndTheMinorSet.json) |
| **Definition 12.1**<br>Exchange property<br>`def:tables:exchange` | `GroupOptimization.DeltaModularIP.TraceTable.Exchange`<br>[SignedGraphs.lean](../SignedGraphs.lean)<br>`def TraceTable.Exchange {G : Type} (C : TraceTable G) [AddCommGroup G] : Prop` | Definition (shared) | The table has finitely many entries over an arbitrary abelian group. The theorems retain their finite-group hypotheses.<br>`GroupOptimization.Ports.Table.Splitting` | — |
| **Lemma 12.2**<br>Exchange property<br>`lem:tables:exchange` | `GroupOptimization.DeltaModularIP.exchangeProperty`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/ExchangeProperty.lean#L1016) | proved (library source) | `FlowPrivate.stepExchange`<br>`GroupOptimization.GroupConstrainedIP.splittingAndInterpolation`<br>`GroupOptimization.GroupConstrainedIP.traceBoxes` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L787) · [Configuration](../Lemmas/SignedGraphsAndTransversals/ExchangeProperty.json) |
| **Lemma 12.3**<br>Composing unit transfers and an ℓ₁ penalty<br>`lem:tables:compose` | `GroupOptimization.DeltaModularIP.composingUnitTransfersAndPenalty`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/ComposingUnitTransfersAndPenalty.lean#L21) | proved (library source) | `Flow.Tables.tiltExchange` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L804) · [Configuration](../Lemmas/SignedGraphsAndTransversals/ComposingUnitTransfersAndPenalty.json) |
| **Lemma 12.4**<br>Proximity for signed flows with tables<br>`lem:tables:proximity` | `GroupOptimization.DeltaModularIP.proximityForSignedFlowsWithTables`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/ProximityForSignedFlowsWithTables.lean#L681) | proved (library source) | `Flow.Tables.Instance.optimalTrace` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L819) · [Configuration](../Lemmas/SignedGraphsAndTransversals/ProximityForSignedFlowsWithTables.json) |
| **Theorem 12.5**<br>Planar three-terminal networks<br>`thm:tables:planar` | `GroupOptimization.DeltaModularIP.planarThreeTerminalNetworks`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/PlanarThreeTerminalNetworks.lean#L1814) | proved (library source) | `FlowScalar.scalarPricing` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L838) · [Configuration](../Lemmas/SignedGraphsAndTransversals/PlanarThreeTerminalNetworks.json) |
| **Theorem 13.1**<br>Directed grid theorem for intersecting brambles<br>`thm:cycles:grid` | `GroupOptimization.DeltaModularIP.directedGridForIntersectingBrambles`<br>[Proof](../../../GroupOptimization/DeltaModularIP/DirectedGridAndRootedWalls.lean#L257) | proved (library source) | `GroupOptimization.Elementary.unrooted`<br>`Packing.wallRings` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L851) · [Configuration](../Lemmas/SignedGraphsAndTransversals/DirectedGridForIntersectingBrambles.json) |
| **Lemma 13.2**<br>Rooted walls<br>`lem:cycles:rooted` | `GroupOptimization.DeltaModularIP.rootedWalls`<br>[Proof](../../../GroupOptimization/DeltaModularIP/DirectedGridAndRootedWalls.lean#L271) | proved (library source) | `GroupOptimization.RootedWall.localize` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L862) · [Configuration](../Lemmas/SignedGraphsAndTransversals/RootedWalls.json) |
| **Theorem 13.3**<br>Cut theorem for signed graphs<br>`thm:cycles:cut` | `GroupOptimization.DeltaModularIP.cutTheoremForSignedGraphs`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/CutTheoremForSignedGraphs.lean#L1025) | proved (library source) | `GroupOptimization.GainGraphs.exteriorCutLaw`<br>`GroupOptimization.GainGraphs.rankDrop`<br>`GroupOptimization.GainGraphs.inverseDerivatives` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L874) · [Configuration](../Lemmas/SignedGraphsAndTransversals/CutTheoremForSignedGraphs.json) |
| **Theorem 13.4**<br>Labels of words after bounded deletion<br>`thm:cycles:words` | `GroupOptimization.DeltaModularIP.labelsOfWordsAfterBoundedDeletion`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/LabelsOfWordsAfterBoundedDeletion.lean#L238) | proved (library source) | `Flow.flowEquality`<br>`Flow.flowWalkEquality`<br>`GroupOptimization.GroupConstrainedIP.confiningPackingGains` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L887) · [Configuration](../Lemmas/SignedGraphsAndTransversals/LabelsOfWordsAfterBoundedDeletion.json) |
| **Lemma 13.5**<br>Two-interval families<br>`lem:cycles:intervals` | `GroupOptimization.DeltaModularIP.twoIntervalFamilies`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/TwoIntervalFamilies.lean#L47) | proof in source | `Piercing.twoOrders`<br>`GroupOptimization.DeltaModularIP.Shared.Piercing.twoOrders` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L899) · [Configuration](../Lemmas/SignedGraphsAndTransversals/TwoIntervalFamilies.json) |
| **Lemma 13.6**<br>Orders along tracks<br>`lem:cycles:tracks` | `GroupOptimization.DeltaModularIP.ordersAlongTracks`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/OrdersAlongTracks.lean#L17) | proof in source | `TrackNet.addTrack`<br>`TrackNet.order`<br>`GroupOptimization.DeltaModularIP.Shared.TrackNet.addTrack` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L914) · [Configuration](../Lemmas/SignedGraphsAndTransversals/OrdersAlongTracks.json) |
| **Proposition 13.7**<br>Cutwidth and balancing<br>`prop:cycles:balance` | `GroupOptimization.DeltaModularIP.cutwidthAndBalancing`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/CutwidthAndBalancing.lean#L1308) | proved (library source) | [`CutwidthOutput`](../Lemmas/SignedGraphsAndTransversals.lean#L930) requires at most (1+2ω′)(a+q) vertices X and exactly their incident edges F, at most 2ω′(1+2ω′)(a+q), where ω′ = `cutwidth H`. One switching with η = 1 on X works for both deletions.<br>`Flow.physicalFeedback`<br>`Flow.orderedBalance`<br>`Flow.BalancedDeletion` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L930) · [Configuration](../Lemmas/SignedGraphsAndTransversals/CutwidthAndBalancing.json) |
| **Proposition 13.8**<br>Binary signed flows with cut certificates<br>`prop:cycles:flows` | `GroupOptimization.DeltaModularIP.binarySignedFlowsWithCutCertificates`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/BinarySignedFlowsWithCutCertificates.lean#L780) | proved (library source) | `Flow.Cone.optimize`<br>`Flow.Cone.certificates` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L949) · [Configuration](../Lemmas/SignedGraphsAndTransversals/BinarySignedFlowsWithCutCertificates.json) |
| **Proposition 13.9**<br>Vertex lengths or a cheap subgraph that survives deletions<br>`prop:cycles:tolls` | `GroupOptimization.DeltaModularIP.vertexLengthsOrCheapSubgraph`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/VertexLengthsOrCheapSubgraph.lean#L269) | proved (library source) | `Flow.Tolls.flowToll` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L963) · [Configuration](../Lemmas/SignedGraphsAndTransversals/VertexLengthsOrCheapSubgraph.json) |
| **Lemma 13.10**<br>Ordered partitions<br>`lem:cycles:order` | `GroupOptimization.DeltaModularIP.orderedPartitions`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/OrderedPartitions.lean#L905) | proved (library source) | `Flow.Orders.flowOrder` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L984) · [Configuration](../Lemmas/SignedGraphsAndTransversals/OrderedPartitions.json) |
| **Theorem 14.1**<br>Transversals for polynomial tests<br>`thm:transv:main` | `GroupOptimization.DeltaModularIP.transversalsForPolynomialTests`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/TransversalsForPolynomialTests.lean#L23) | proved (library source) | `PolyHit.polynomialHits`<br>`PolyHit.degree_of_low` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L995) · [Configuration](../Lemmas/SignedGraphsAndTransversals/TransversalsForPolynomialTests.json) |
| **Lemma 14.2**<br>One polynomial test<br>`lem:transv:one` | `GroupOptimization.DeltaModularIP.onePolynomialTest`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/OnePolynomialTest.lean#L25) | proved (library source) | `GroupOptimization.Positive.Local.Low.transversal`<br>`GroupOptimization.CongruencySubmodular.polynomialTestForTransversal`<br>`GroupOptimization.CongruencySubmodular.unionsOfMinimalPositiveSets` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L1007) · [Configuration](../Lemmas/SignedGraphsAndTransversals/OnePolynomialTest.json) |
| **Lemma 14.3**<br>Group equations as polynomial tests<br>`lem:transv:indicator` | `GroupOptimization.DeltaModularIP.groupEquationsAsPolynomialTests`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/GroupEquationsAsPolynomialTests.lean#L138) | proved (library source) | `PolyHit.primeBit` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L1024) · [Configuration](../Lemmas/SignedGraphsAndTransversals/GroupEquationsAsPolynomialTests.json) |
| **Lemma 14.4**<br>Common values on the cube<br>`lem:transv:common` | `GroupOptimization.DeltaModularIP.commonValuesOnTheCube`<br>[Proof](../../../GroupOptimization/DeltaModularIP/Shared/CommonValuesOnTheCube.lean#L251) | proved (library source) | `PolyHit.repeatCube` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L1042) · [Configuration](../Lemmas/SignedGraphsAndTransversals/CommonValuesOnTheCube.json) |
| **Lemma 14.5**<br>Multilinear forms against a test in another characteristic<br>`lem:transv:tensor` | `GroupOptimization.DeltaModularIP.multilinearFormsAgainstATest`<br>[Proof](../../../GroupOptimization/DeltaModularIP/SignedGraphsAndTransversals/MultilinearFormsAgainstATest.lean#L61) | proved (library source) | `PolyHit.separate` | [Statement](../Lemmas/SignedGraphsAndTransversals.lean#L1055) · [Configuration](../Lemmas/SignedGraphsAndTransversals/MultilinearFormsAgainstATest.json) |
