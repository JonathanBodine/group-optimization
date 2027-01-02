## Appendix M. Binary signed flows and vertex lengths

The signatures use `SignedFlows` and `VertexLengths` in `GroupOptimization.DeltaModularIP`.
Lemma M.3 counts one optimization on the unit slice and at most m tests of the
optimal face. Each ternary LP has a time bound in its own dimensions. Its
register and reply widths may also depend on the request width. The full
computation has separate bounds in the original dimensions and input width.
Only the controller handling arbitrary LP replies may use their width in its bound.

Lemma M.5 uses the rational input of Proposition 13.9. In each of at most 4Πn
rounds, `DijkstraCode.Round` charges one search from each (v, 0) on the covering
graph. `DijkstraCode.Search` checks the executed path table at initialization
and after every update. The initializer settles the source. Each update settles
a minimum-distance candidate. A final test finds no candidates before the
program returns the source row.

For M.3 and M.5, `chargedStages` requires the controller to handle every legal
reply and charges the fixed solver on the run using its own replies.
`SolverPlan.Realized` requires a reply at each request and a continuation for
every legal reply. `SolverPlan.Served` requires the fixed solver to answer
every request reachable after any sequence of legal replies.

In M.5 the proof bounds time in terms of Π and register width in terms of
its binary length. Both bounds hold for each round reachable under any legal
tie choices, for the controller with arbitrary legal replies and for the
full run with the fixed search program.

Lemma M.7 and Equation (M.1) allow real weights and a real threshold.
Proposition 13.9 uses `VertexLengths.P g cdl 0` for the budget, four times
P_{cdl+1}. It uses `VertexLengths.Charges` for rational lengths and casts the
rational weights and scale to ℝ for `VertexLengths.SurvivingSubgraph`.
Lemma M.5 gives fewer than 3n occurrences per vertex. The certificate in
Proposition 13.9 applies to every eligible list with at most 3n per vertex.
Equation (M.1) gives the remaining case after induction on two disjoint heavy sublists.
The Note column lists related declarations.

| Statement | Declaration | Status | Note | Challenge |
|---|---|---|---|---|
| **Lemma M.1**<br>The cone of changes<br>`lem:app-flows:cone` | `GroupOptimization.DeltaModularIP.coneOfChanges`<br>[Proof](../../../GroupOptimization/DeltaModularIP/BinarySignedFlowsAndVertexLengths/ConeOfChanges.lean#L120) | proved (library source) | [`GroupOptimization.DeltaModularIP.Shared.Flow.Cone.cutCone`](../../../GroupOptimization/DeltaModularIP/Shared/Flow/Cone.lean#L2218)<br>[`GroupOptimization.DeltaModularIP.Shared.Flow.Cone.binaryValid`](../../../GroupOptimization/DeltaModularIP/Shared/Flow/Cone.lean#L2274) | [Statement](../Lemmas/BinarySignedFlowsAndVertexLengths.lean#L455) · [Configuration](../Lemmas/BinarySignedFlowsAndVertexLengths/ConeOfChanges.json) |
| **Lemma M.2**<br>A ternary extended formulation<br>`lem:app-flows:ext` | `GroupOptimization.DeltaModularIP.ternaryExtendedFormulation`<br>[Proof](../../../GroupOptimization/DeltaModularIP/BinarySignedFlowsAndVertexLengths/TernaryExtendedFormulation.lean#L231) | proved (library source) | [`GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff.usage_ok`](../../../GroupOptimization/DeltaModularIP/Shared/Flow/Tariff.lean#L855)<br>[`GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff.auxiliary`](../../../GroupOptimization/DeltaModularIP/Shared/Flow/Tariff.lean#L1262) | [Statement](../Lemmas/BinarySignedFlowsAndVertexLengths.lean#L464) · [Configuration](../Lemmas/BinarySignedFlowsAndVertexLengths/TernaryExtendedFormulation.json) |
| **Lemma M.3**<br>Improvement step<br>`lem:app-flows:step` | `GroupOptimization.DeltaModularIP.improvementStep`<br>[Proof](../../../GroupOptimization/DeltaModularIP/BinarySignedFlowsAndVertexLengths/ImprovementStep.lean#L1210) | proved (library source) | [`GroupOptimization.DeltaModularIP.Shared.Flow.Cone.step`](../../../GroupOptimization/DeltaModularIP/Shared/Flow/Tariff.lean#L1649)<br>[`GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff.optimalDensity`](../../../GroupOptimization/DeltaModularIP/Shared/Flow/Tariff.lean#L1024)<br>[`GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff.average`](../../../GroupOptimization/DeltaModularIP/Shared/Flow/Tariff.lean#L1140) | [Statement](../Lemmas/BinarySignedFlowsAndVertexLengths.lean#L476) · [Configuration](../Lemmas/BinarySignedFlowsAndVertexLengths/ImprovementStep.json) |
| **Lemma M.4**<br>Number of improvements<br>`lem:app-flows:count` | `GroupOptimization.DeltaModularIP.numberOfImprovements`<br>[Proof](../../../GroupOptimization/DeltaModularIP/BinarySignedFlowsAndVertexLengths/NumberOfImprovements.lean#L129) | proved (library source) | [`GroupOptimization.DeltaModularIP.Shared.Flow.Cone.fromStep`](../../../GroupOptimization/DeltaModularIP/Shared/Flow/Tariff.lean#L649)<br>[`GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves.path_best`](../../../GroupOptimization/DeltaModularIP/Shared/Flow/Tariff.lean#L49) | [Statement](../Lemmas/BinarySignedFlowsAndVertexLengths.lean#L494) · [Configuration](../Lemmas/BinarySignedFlowsAndVertexLengths/NumberOfImprovements.json) |
| **Lemma M.5**<br>Multiplicative weights<br>`lem:app-flows:mw` | `GroupOptimization.DeltaModularIP.multiplicativeWeights`<br>[Proof](../../../GroupOptimization/DeltaModularIP/BinarySignedFlowsAndVertexLengths/MultiplicativeWeights.lean#L1524) | proved (library source) | [`GroupOptimization.DeltaModularIP.Shared.Flow.Tolls.flowToll`](../../../GroupOptimization/DeltaModularIP/Shared/Flow/Order.lean#L1077) | [Statement](../Lemmas/BinarySignedFlowsAndVertexLengths.lean#L512) · [Configuration](../Lemmas/BinarySignedFlowsAndVertexLengths/MultiplicativeWeights.json) |
| **Lemma M.6**<br>Integral paths<br>`lem:app-flows:paths` | `GroupOptimization.DeltaModularIP.integralPaths`<br>[Proof](../../../GroupOptimization/DeltaModularIP/BinarySignedFlowsAndVertexLengths/IntegralPaths.lean#L157) | proved (library source) | — | [Statement](../Lemmas/BinarySignedFlowsAndVertexLengths.lean#L539) · [Configuration](../Lemmas/BinarySignedFlowsAndVertexLengths/IntegralPaths.json) |
| **Lemma M.7**<br>Certified cheap surviving subgraphs<br>`lem:app-flows:certify` | `GroupOptimization.DeltaModularIP.certifiedCheapSurvivingSubgraphs`<br>[Proof](../../../GroupOptimization/DeltaModularIP/BinarySignedFlowsAndVertexLengths/CertifiedCheapSurvivingSubgraphs.lean#L647) | proved (library source) | [`GroupOptimization.DeltaModularIP.Shared.Flow.Tolls.robust_of_light`](../../../GroupOptimization/DeltaModularIP/Shared/Flow/Order.lean#L898)<br>[`GroupOptimization.DeltaModularIP.Shared.Flow.Tolls.flowToll`](../../../GroupOptimization/DeltaModularIP/Shared/Flow/Order.lean#L1077) | [Statement](../Lemmas/BinarySignedFlowsAndVertexLengths.lean#L553) · [Configuration](../Lemmas/BinarySignedFlowsAndVertexLengths/CertifiedCheapSurvivingSubgraphs.json) |
| **Equation (M.1)**<br>Two disjoint heavy parts<br>`eq:app-flows:star` | `GroupOptimization.DeltaModularIP.noTwoHeavySublists`<br>[Proof](../../../GroupOptimization/DeltaModularIP/BinarySignedFlowsAndVertexLengths/NoTwoHeavySublists.lean#L22) | proved (library source) | — | [Statement](../Lemmas/BinarySignedFlowsAndVertexLengths.lean#L567) · [Configuration](../Lemmas/BinarySignedFlowsAndVertexLengths/NoTwoHeavySublists.json) |
