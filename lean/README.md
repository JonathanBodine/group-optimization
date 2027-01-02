# Group optimization in Lean

Jonathan Bodine and Phillip Kerger's formalizations are grouped by paper.

* [Paper I · Submodular Minimization under Congruence Constraints for Every Fixed Modulus](GroupOptimization/CongruencySubmodular)
* [Paper II · Strongly Polynomial Algorithms for Integer Programming beyond Total Unimodularity](GroupOptimization/GroupConstrainedIP)
* [Paper III · Trimodular integer programming](TrimodularIP)
* [Paper IV · A Strongly Polynomial Algorithm for Δ-Modular Integer Programming](GroupOptimization/DeltaModularIP)

The `GroupOptimization` library has three roots. Paper III has its own Lake library.

```lean
import GroupOptimization
import GroupOptimization.GroupConstrainedIP
import GroupOptimization.DeltaModularIP
```

## Results by paper

For a single proof, import its `solution_module` from the comparator configuration.
[formalization.yaml](formalization.yaml) lists the declarations, source files and
configurations for Papers I, II and IV. The tables below cover the main results of
Papers I and II. Each statement map also includes the lemmas and claims. See
[MODEL.md](MODEL.md) for the arithmetic machine and cost bounds.

### Paper I · `GroupOptimization.CongruencySubmodular`

[Statement map](Challenges/CongruencySubmodular/STATEMENTS.md) ·
[scope](../congruency-submodular/SCOPE.md) ·
[lemmas and claims](Challenges/CongruencySubmodular/Lemmas)

| Result | Challenge | Declaration |
|---|---|---|
| Theorem 1.1, congruence-constrained minimization | [Minimization](Challenges/CongruencySubmodular/Minimization.lean) | `minimization` |
| Theorem 1.2, positive-set transversal | [PositiveTransversal](Challenges/CongruencySubmodular/PositiveTransversal.lean) | `positiveTransversal` |
| Corollary 1.3, congruence-constrained cuts and closures | [Cuts](Challenges/CongruencySubmodular/Cuts.lean) | `cuts` |
| Proposition 4.1, exact bound for prime-power order | [PrimePower](Challenges/CongruencySubmodular/PrimePower.lean) | `primePower` |
| Corollary 5.1, several congruences with integer coefficients | [CongruencesWithIntegerCoefficients](Challenges/CongruencySubmodular/CongruencesWithIntegerCoefficients.lean) | `congruencesWithIntegerCoefficients` |
| Proposition 5.3, minimization over integer potentials | [IntegerPotentials](Challenges/CongruencySubmodular/IntegerPotentials.lean) | `integerPotentials` |
| Theorem 6.1, transversal with tables | [TransversalWithTables](Challenges/CongruencySubmodular/TransversalWithTables.lean) | `transversalWithTables` |
| Theorem 6.2, minimization with tables | [MinimizationWithTables](Challenges/CongruencySubmodular/MinimizationWithTables.lean) | `minimizationWithTables` |
| Proposition A.1, lower bound from the Witt design | [WittDesign](Challenges/CongruencySubmodular/WittDesign.lean) | `wittDesign` |
| Proposition A.2, lower bound for undirected cuts | [UndirectedCuts](Challenges/CongruencySubmodular/UndirectedCuts.lean) | `undirectedCuts` |
| Proposition C.3, exact depth with tables | [PrimeTableDepth](Challenges/CongruencySubmodular/PrimeTableDepth.lean) | `primeTableDepth` |
| Proposition C.4, representing lattice homomorphisms by chains | [LatticeHomomorphisms](Challenges/CongruencySubmodular/LatticeHomomorphisms.lean) | `latticeHomomorphisms` |
| Proposition C.5, table labels that are not additive | [NonadditiveTable](Challenges/CongruencySubmodular/NonadditiveTable.lean) | `nonadditiveTable` |
| Proposition E.1, classification of the monomial families | [MonomialFamilies](Challenges/CongruencySubmodular/MonomialFamilies.lean) | `monomialFamilies` |
| Corollary E.3, three disjoint pairs | [ThreePairs](Challenges/CongruencySubmodular/ThreePairs.lean) | `threePairs` |

### Paper II · `GroupOptimization.GroupConstrainedIP`

[Statement map](Challenges/GroupConstrainedIP/STATEMENTS.md) ·
[scope](../group-constrained-ip/SCOPE.md) ·
[lemmas and claims](Challenges/GroupConstrainedIP/Lemmas)

| Result | Challenge | Declaration |
|---|---|---|
| Theorem 1.1, TU optimization with a label constraint | [TotalUnimodularity](Challenges/GroupConstrainedIP/TotalUnimodularity.lean) | `tuOptimization` |
| Corollary 1.2, additional constraints bounded on circuits | [ConstraintsBoundedOnCircuits](Challenges/GroupConstrainedIP/ConstraintsBoundedOnCircuits.lean) | `constraintsBoundedOnCircuits` |
| Theorem 1.3, confining packing gains to a subgroup | [ConfiningPackingGains](Challenges/GroupConstrainedIP/ConfiningPackingGains.lean) | `confiningPackingGains` |
| Theorem 1.4, strictly Δ-modular integer programming | [StrictModularity](Challenges/GroupConstrainedIP/StrictModularity.lean) | `strictModularity` |
| Theorem 1.5, integer programming with a regular row matroid | [RegularRows](Challenges/GroupConstrainedIP/RegularRows.lean) | `regularRows` |
| Theorem 1.6, a TU matrix and an error of bounded rank | [BoundedRankError](Challenges/GroupConstrainedIP/BoundedRankError.lean) | `boundedRankError` |
| Corollary 1.7, matrices made TU by row and column deletions | [Deletions](Challenges/GroupConstrainedIP/Deletions.lean) | `deletions` |
| Theorem 1.8, integer programming over dilations | [Dilation](Challenges/GroupConstrainedIP/Dilation.lean) | `dilation` |
| Corollary 2.4, reduction to bounded displacements | [BoundedDisplacements](Challenges/GroupConstrainedIP/BoundedDisplacements.lean) | `boundedDisplacements` |
| Theorem 5.1, signed decomposition | [SignedDecomposition](Challenges/GroupConstrainedIP/SignedDecomposition.lean) | `signedDecomposition` |
| Corollary 5.4, inequalities and coordinate bounds | [InequalitiesAndCoordinateBounds](Challenges/GroupConstrainedIP/InequalitiesAndCoordinateBounds.lean) | `inequalitiesAndCoordinateBounds` |
| Theorem 6.1, optimization over potentials | [OptimizationOverPotentials](Challenges/GroupConstrainedIP/OptimizationOverPotentials.lean) | `optimizationOverPotentials` |
| Theorem 7.1, cut theorem for linkages with cycles | [LinkagesWithCycles](Challenges/GroupConstrainedIP/LinkagesWithCycles.lean) | `linkagesWithCycles` |
| Theorem 7.2, cycle of well-linked sets | [CycleOfWellLinkedSets](Challenges/GroupConstrainedIP/CycleOfWellLinkedSets.lean) | `cycleOfWellLinkedSets` |
| Theorem 8.1, packings or vertex lengths | [VertexLengths](Challenges/GroupConstrainedIP/VertexLengths.lean) | `vertexLengths` |
| Theorem 9.1, optimization over flows | [OptimizationOverFlows](Challenges/GroupConstrainedIP/OptimizationOverFlows.lean) | `optimizationOverFlows` |
| Corollary 9.6, flows, cycle packings, and matchings | [FlowsCyclePackingsAndMatchings](Challenges/GroupConstrainedIP/FlowsCyclePackingsAndMatchings.lean) | `flowsCyclePackingsAndMatchings` |
| Theorem 10.1, ordered equations | [OrderedEquations](Challenges/GroupConstrainedIP/OrderedEquations.lean) | `orderedEquations` |
| Corollary 10.4, constraints bounded on circuit directions | [ConstraintsBoundedOnCircuitDirections](Challenges/GroupConstrainedIP/ConstraintsBoundedOnCircuitDirections.lean) | `constraintsBoundedOnCircuitDirections` |
| Theorem 13.1, regularity with unit rows after deletions of bounded rank | [RegularityWithUnitRows](Challenges/GroupConstrainedIP/RegularityWithUnitRows.lean) | `regularityWithUnitRows` |
| Theorem 15.1, adjoining a column | [AdjoiningColumn](Challenges/GroupConstrainedIP/AdjoiningColumn.lean) | `adjoiningColumn` |
| Proposition 15.2, unknown deleted columns | [DeletedColumns](Challenges/GroupConstrainedIP/DeletedColumns.lean) | `deletedColumns` |
| Proposition 15.4, optimization after a rank-one change | [RankOneChange](Challenges/GroupConstrainedIP/RankOneChange.lean) | `rankOneChange` |
| Theorem 15.5, a restriction on all minors | [AllMinorsRestriction](Challenges/GroupConstrainedIP/AllMinorsRestriction.lean) | `allMinorsRestriction` |
| Theorem 15.6, a restriction on rank-order minors | [RankOrderMinorsRestriction](Challenges/GroupConstrainedIP/RankOrderMinorsRestriction.lean) | `rankOrderMinorsRestriction` |
| Corollary 15.7, equations with variable bounds | [EquationsWithVariableBounds](Challenges/GroupConstrainedIP/EquationsWithVariableBounds.lean) | `equationsWithVariableBounds` |
| Proposition 15.8, testing the rank-order promises | [TestingRankOrderPromises](Challenges/GroupConstrainedIP/TestingRankOrderPromises.lean) | `testingRankOrderPromises` |
| Corollary B.2, testing total unimodularity | [TestingTotalUnimodularity](Challenges/GroupConstrainedIP/TestingTotalUnimodularity.lean) | `testingTotalUnimodularity` |
| Corollary E.4, finite intervals and improving directions | [FiniteIntervals](Challenges/GroupConstrainedIP/FiniteIntervals.lean) | `finiteIntervals` |

### Paper IV · `GroupOptimization.DeltaModularIP`

[Statement map](Challenges/DeltaModularIP/STATEMENTS.md) ·
[scope](Challenges/DeltaModularIP/SCOPE.md) ·
[sections](Challenges/DeltaModularIP/PLAN.md) ·
[library modules](GroupOptimization/DeltaModularIP/README.md)

The map covers 490 comparator configurations, including six main results.
The statements and their input conventions are in [Challenges/DeltaModularIP](Challenges/DeltaModularIP/).
The 1,078 Paper IV modules include [shared definitions and theorems](GroupOptimization/DeltaModularIP/Shared/)
and section-specific helpers. The [module index](GroupOptimization/DeltaModularIP/MODULES.md)
links to the current proof locations. The Section 8 proofs use 572 modules from
[GraphMinor](SOURCES.md#graphminor).

For example, Theorem 1.3 uses the following module.

```lean
import GroupOptimization.DeltaModularIP.BoxProblemsAlongTree.TreeAlgorithm
```

## Building and checking

Use the version selected by `lean-toolchain`. From this directory run

```sh
lake exe cache get
lake build
lake check
```

To run the build, the axiom check and all 627 comparisons in a Linux container,
use `../verify.sh`.

For Paper IV alone, run `../verify-delta-modular.sh`. It combines the 490 configurations into one comparison in a temporary working copy.

The sandboxed checks require Linux with bubblewrap. Each JSON configuration names
one theorem in a challenge module and the expected solution module. For example,

```sh
lake comparator --config Challenges/CongruencySubmodular/PositiveTransversal.json
```

To run every comparison in a shell that stops on the first error, use

```sh
set -e
find Challenges -name '*.json' -type f | sort | while IFS= read -r config; do
  lake comparator --config "$config"
done
```

[Challenges.Model](Challenges/Model.lean) depends only on Mathlib and supplies the
machine definitions to both the statements and the proofs. The challenges use Mathlib, this shared module and
statement-side definitions for recurring data. [Tables.lean](Challenges/GroupConstrainedIP/Tables.lean)
defines finite tables, TU realization and splitting. Each JSON file selects
one theorem with a proof hole. Support modules contain definitions only.
`lake build Challenges` checks all the statements. Load each separately because
they use the same names as the solutions. The default build includes the model
and the library. The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`.

## Dependencies and license

The direct Lake dependencies are Mathlib, CSLib and Batteries. The manifest pins
them and their upstream dependencies. The remaining proof sources are included
in this tree. [SOURCES.md](SOURCES.md) lists the third-party files, their revisions
and modifications. See [NOTICE](NOTICE) and [LICENSE](LICENSE) for attribution
and the Apache 2.0 license.
