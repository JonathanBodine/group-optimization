# Proof dependencies

The [standalone challenge](challenge-general-delta.lean) states Theorem 1.1.
The [named statement](GeneralDeltaChallenges/AstraMain.lean) imports
only Paper II's definitions and the [proof](GeneralDeltaIP/AstraMain/Theorem.lean)
is `Astra.labelledIP`. It uses the previously verified
`Paper.S1.boxSolver` for labelled boxes.

```mermaid
flowchart TD
  boxes["Paper.S1.boxSolver"] --> rank["Labelled.algorithm"]
  rank --> challenge["Theorem 1.1 · Astra.labelledIP"]
  boxes --> prep["Basis or equation input"]
  prep --> box["Theorem 1.2 · Astra.boxOptimization"]
  box --> signed["Theorem C · Astra.signedBox"]
  boxes --> pricing["Corollary 1.4 · Astra.boxPricing"]
  width["Finite endpoint test"] --> tree["Theorem 1.3 · Astra.Shore.spacesAlongTree"]
  join["Unrooted tree solver and light-shore bound"] --> tree
  recover["Bounded distance and regular recovery"] --> regular["Theorem A · Astra.nearRegular"]
  approx["Theorem B · Astra.Approx.approximation"] --> conclusion["Corollary 3.2"]
  regular --> conclusion
```

Follow the [paper index](PAPER.md) for the numbered results and the
[proof notes](DIFFERENCES.md) for changes of argument. The
[verification records](verification/README.md) give the exact dependencies
of each declaration, including proofs outside the closure of Theorem 1.1.

## Underlying solver and other routes

The unlabelled, full-column-rank theorem is
[`generalDelta`](GeneralDeltaIP/Solution/Results.lean#L22).
Its [statement](GeneralDeltaChallenges/Main.lean) depends only on Paper II.
The rest of these notes describes this route through the supporting
library. The diagram shows mathematical dependencies. The
[full registry](STATEMENTS.md) lists individual proof steps.

```mermaid
flowchart TD
  recover["Clique.recover"] --> marked["Clique.Covers"]
  drawing["Terminal.graphicCore"] --> marked
  drawing --> joins["Pair.JoinBound"]
  marked --> cases
  joins --> cases
  marked --> cells
  panels["Mark.graphStep"] --> exteriors["Mark.exteriors"]
  exteriors --> bad["Wing.markBound"]
  bad --> two["Flag.restoreTwo"]
  two --> internal["Flag.internalBound"]
  internal --> cells["Clique.cellRoute"]
  grid["Grid.excludedBound"] --> patch["Wall.patchBound"]
  keep["Prune.regularGrid"] --> patch
  patch --> excluded
  both["Device.twoCompressions"] --> excluded
  first["WallGraph.firstStep"] --> wall
  gridPair["Rooms.prepare"] --> clean["Rectangle.clean"]
  gridPair --> markedGrid["Blocks.dense"]
  markedGrid --> config["Torso.config"]
  clean --> config
  config --> second["WallGraph.secondCompression"]
  second --> wall
  wall["Wall.crossing"] --> excluded
  excluded --> cells
  cells --> distance
  excluded["Clique.excluded"] --> cases
  cases["Clique.reduction"] --> distance
  charts["Uniform chart rank bound"] <-->|"RankError.chartBound"| distance
  distance["boundedDistance"] --> assembly
  cut["Table cuts"] --> tables["Flow.tablePricing"]
  order["Ordered subgroup recursion"] --> tables
  tables --> flow["Terminals.flowPricing"]
  flow --> price["Pricing.remaining"]
  potential["Terminals.potentialPricing"] --> price
  price --> assembly
  small["Δ ≤ 3 via the trimodular theorem"] --> assembly
  short["One short binary query and recovery"] --> assembly
  assembly["assembly"] --> goal["generalDelta"]
  assembly --> replay["ReplayableAt"]
  assembly --> rational["FractionalAt"]
```

## Starting at the unlabelled theorem

[The final assembly](GeneralDeltaIP/Solution/Results.lean) discharges all
hypotheses for the main route. [Main](GeneralDeltaIP/Main.lean) and
[the structural assembly](GeneralDeltaIP/CliqueMain/Results.lean)
provide these alternative entry points.

| Entry | Sufficient input |
| --- | --- |
| [`afterComparison`](GeneralDeltaIP/Comparison/Consequences.lean) | Short-input pricing at caps at least four with group order bounded by the cap. |
| `assembly` | A uniform distance bound at every positive cap and short-input pricing for every distance at caps at least four. |
| `chartRoute` | For each cap at least four, a bound in all binary identity charts and short-input pricing at that one bound. |
| `cliqueRoute` | A marked cell comparison for large cliques, a distance bound for pair joins, the excluded-clique distance conclusion, and remaining pricing. The pair-join bound is now proved. |
| `parentRoute` | Parent recovery, the excluded-clique distance conclusion and remaining pricing. |
| [`excludedRoute`](GeneralDeltaIP/CliqueRecover/Results.lean) | The excluded-clique distance conclusion and remaining pricing. |

An even narrower entry is [`Pricing.narrowRoute`](GeneralDeltaIP/Narrow/Route.lean).
It suffices to cover the distances of the left kernels `ker(Aᵀ)` of promised matrices
with one threshold per cap, with a pricing program at that threshold.
[Kernel realization](GeneralDeltaIP/Kernels/Results.lean) proves that the
set of required thresholds is exactly the same as for arbitrary finite
rational spaces with the specified cap.

The terms `D`, `g` and `a` in [pricing](GeneralDeltaChallenges/Pricing.lean)
bound the normalized cap, order of the input group and binary distance to
a regular space. No evidence of these promises is supplied to the program.
The [restricted route](GeneralDeltaChallenges/Narrow.lean) needs only
`g = D`. The label table, pins, target and objective are part of the input.

## The algorithmic direction

1. [Window preprocessing](GeneralDeltaIP/Window/Program.lean) uses the
   original inequality rows. The [pivot and encoding](GeneralDeltaIP/Encoding/Short.lean)
   give actual programs that make at most one short binary query and
   recover an answer from any correct reply. The proof covers immediate
   outcomes and improving directions.
2. [The pricing equivalence](GeneralDeltaIP/Narrow/Strong.lean) separates
   entry bounds from the cap promise, and cost width from the other input
   widths. [Cap-one pricing](GeneralDeltaIP/Uniform/Solver.lean) is complete.
3. For [supplied comparisons](GeneralDeltaChallenges/ComparisonGains.lean),
   use the [intersection estimate](GeneralDeltaIP/Intersection/Results.lean),
   [branch equations](GeneralDeltaChallenges/Branches.lean) and bounded
   [gain rows](GeneralDeltaIP/ComparisonGains/Results.lean). These are
   mathematical existence and size results.
4. [Interpolation](GeneralDeltaIP/Interpolation/Results.lean) uses the
   splitting and lattice hypotheses stated in [Halving](GeneralDeltaChallenges/Halving.lean).
   The [threshold theorem](GeneralDeltaIP/Threshold/Results.lean) then
   turns exact optimization into tests of lower bounds. [The search](GeneralDeltaIP/FiberPricing/Results.lean)
   combines those tests with coordinate pinning. Its oracle assumptions and
   iteration counts are explicit. The [restricted LP program](GeneralDeltaIP/StoredLP/Results.lean)
   solves the price inequalities once they are encoded.
5. [Executable pricing](GeneralDeltaIP/FiberCode/Results.lean) implements
   those loops on the integer machine. [Uniform transfer](GeneralDeltaIP/RegularPricing/Uniform.lean)
   makes a single program work on an entire class of encoded tasks.
   [Regular factors](GeneralDeltaIP/RegularPricing/Results.lean) use the
   [residue table](GeneralDeltaIP/FactorTable/Results.lean) and cap-one
   equations. For [one independent gain over TU equations](GeneralDeltaIP/RegularPricing/Single.lean)
   the minor bound supplies both the lattice and splitting hypotheses.
6. For a supplied TU basis, the [comparison program](GeneralDeltaIP/Supplied/Results.lean)
   constructs complementary rows, enumerates the possible branch values,
   validates each returned candidate and compares their objectives. The
   [equation interface](GeneralDeltaIP/Guided/Results.lean) takes just the
   Paper II input and the comparison, including when there are no variables.
7. [The guided IP solver](GeneralDeltaIP/GuideProgram/Results.lean) takes
   the original inequalities and a TU comparison on the original row
   labels. It copies the comparison onto the bit blocks, then solves the
   short problem and decodes its answer. The result is unconditional
   within the promises of [`GuidedIP`](GeneralDeltaChallenges/AllGains.lean)
   for any fixed gain bound. [The same assembly](GeneralDeltaIP/AllGains/Results.lean)
   proves that a procedure finding a suitable guide for each input at
   caps at least four would suffice for the general theorem.

## Pricing near a supplied decomposition

[An encoded comparison](GeneralDeltaChallenges/BasePricing.lean)
passes its presentation and any auxiliary data to the pricing program.

1. [Two charts](GeneralDeltaIP/DisplayTransfer/Build.lean) bound the
   entries of the branch equations and the gain rows. The stacked
   minor calculation uses [a saturated basis](GeneralDeltaIP/ChangeTop/Results.lean)
   for the proof while retaining the original input rows at run time.
2. [Residue pricing](GeneralDeltaIP/DisplayFactor/Results.lean) calls
   the supplied algorithm with an extended group table. [Transfer](GeneralDeltaIP/DisplayTransfer/Results.lean)
   needs only base pricing and conformal splitting for the comparison class.
3. [The two-block program](GeneralDeltaIP/PairPricing/Results.lean)
   tries each target on the first part, using the complementary one on
   the second. It validates the combined word against the original
   equations. [The mixed system](GeneralDeltaIP/PairPricing/Transfer.lean)
   uses a pricing routine for each of its two displayed factors.
4. [Signed incidence data](GeneralDeltaIP/ReadingProgram/Results.lean)
   suffice for the potential factor. [The regular factor](GeneralDeltaIP/RegularBase/Results.lean)
   uses cap-one equations with no auxiliary data. Together they give
   pricing near a displayed direct sum without a signed flow factor.
   [Flow pricing](GeneralDeltaIP/Solution/Results.lean#L10) covers the other orientation.

[The signed comparison program](GeneralDeltaIP/TerminalProduct/Results.lean)
now constructs a product from the original equation matrix. Each leaf
can be in either orientation and can contain private TU rows. The
potential solver for a grounded incidence matrix covers the case
without such private rows. The [product transfer](GeneralDeltaIP/BaseFactors/Results.lean)
uses one algorithm per orientation for an individual factor including
its private rows.

## Recursion and original-row displays

[The cap recursion](GeneralDeltaIP/CapRecursion/Results.lean) accepts
a uniform matrix procedure producing either a cut of bounded order with
two nonregular private sections, or auxiliary data for a separate base
solver. The [cut program](GeneralDeltaIP/CutPrice/Results.lean) handles
the former. The projected systems use at most half the cap and the
original group bound. [The induction](GeneralDeltaChallenges/CapRecursion.lean)
allows the distance threshold to grow along the recursion. The final proof
uses signed comparisons and avoids requiring this case distinction.

[The original-row interface](GeneralDeltaChallenges/DisplayIP.lean)
accepts short data accompanying the inequality matrix. After replication
the program can still read those data and can map each new coordinate
back to its original row. [Path subdivision](GeneralDeltaChallenges/Subdivision.lean)
implements this for signed potential comparisons. [The pricing call](GeneralDeltaIP/ExtraCall/Results.lean)
charges for the extra data, including register widths. [The assembly](GeneralDeltaIP/DisplayIP/Results.lean)
returns to the dimension-only time bound for unlabelled IP.

When at most k rows are exceptional, [the comparison finder](GeneralDeltaIP/CoreFind/Results.lean)
tests the rows, selects independent columns of an orientation, and keeps
the corresponding columns of the signed matrix. [The cap proof](GeneralDeltaIP/CoreNear/Minors.lean)
and [the distance proof](GeneralDeltaIP/CoreNear/Results.lean)
are independent of how the basis is chosen. The resulting solver has
no additional input and uses the original three output conditions.

## Stable sets for the potential factor

1. [Optimal LP pairs](GeneralDeltaChallenges/FiniteLP.lean) keep their
   own positive scales. [The fractional core](GeneralDeltaIP/StableCore/Results.lean)
   and [its program](GeneralDeltaIP/CoreCode/Results.lean) fix the integral
   coordinates of a stable-set optimum and identify the remaining region.
2. [The gap bound](GeneralDeltaIP/WeightedGap/Results.lean) uses four
   centers on a shortest odd walk, one radius per peeling step and no
   algorithmic randomness. [The walk LP](GeneralDeltaChallenges/WalkLP.lean)
   supplies compatible vertex prices and flow. [Its implementation](GeneralDeltaIP/WalkCode/)
   uses the same generic LP routine as the fractional core.
3. [The list contract](GeneralDeltaChallenges/Shortlist.lean) is the
   interface to the recursion. Each live entry fixes a pattern on
   a region containing an odd walk. The list can be replaced by
   any procedure with the same coverage and empty-case properties.
   [The current construction](GeneralDeltaIP/TrialList/Results.lean)
   uses path subtraction and propagation of a membership bit.
4. [The ordinary solver](GeneralDeltaIP/ValueRec/Results.lean) computes
   the value by induction on the packing bound. [Witness recovery](GeneralDeltaIP/StableRecover/)
   calls the value routine on induced subgraphs. The list also
   covers targets with up to three times the minimum deficit, for
   use in the labelled problem.
5. [Closed flips](GeneralDeltaIP/Flips/Results.lean) use the positive
   transversal theorem from Paper I. [Ordinary candidates and perturbed
   prices](GeneralDeltaIP/Catalogue/Results.lean) cover the optimum in
   each group fiber. [The labelled solver](GeneralDeltaIP/LabelRec/Results.lean)
   recurses only after finding a block with an odd walk.
6. [Signed clauses](GeneralDeltaChallenges/BinaryClauses.lean) reduce
   to one labelled problem. [Complementary vertices](GeneralDeltaIP/ClauseBonus/Results.lean)
   enforce the truth assignment by bonuses. [The decoder](GeneralDeltaIP/ClausePricing/Correct.lean)
   checks completeness even when no assignment has the required sum.
7. [Half-integrality](GeneralDeltaIP/BoxGrid/Results.lean), [retained
   bounds](GeneralDeltaIP/BoxCover/Results.lean) and [rounding](GeneralDeltaIP/BoxRounding/Results.lean)
   work independently of how the signed constraints were obtained.
   [The LP](GeneralDeltaIP/BoxLP/Results.lean) and [enumeration](GeneralDeltaIP/GuessBounds/Results.lean)
   feed the [bounded signed box program](GeneralDeltaIP/BoxBranch/Results.lean).
   Its time bound counts the radius in unary. The group order and
   packing bound are fixed, and every price and right-hand side is binary.
8. [Grounding](GeneralDeltaChallenges/ReadingBuild.lean) gives a finite
   [propagation program](GeneralDeltaIP/ReadingBuildCode/Results.lean).
   [The cap argument](GeneralDeltaIP/ReadingCap/Results.lean) bounds the
   total packing. [The change of variables](GeneralDeltaIP/ReadingPrice/Results.lean)
   preserves the group target and handles inconsistent integral equations.
   The signed matrix on its own is enough to prepare this input.

## Splitting inside the TU case

* [One proper cut](GeneralDeltaIP/CutEquivalence/Results.lean) at every
  sufficiently large content is equivalent to the full conformal
  decomposition. [Reorientation and copies](GeneralDeltaIP/SignedCopies/Results.lean)
  reduce this to a cut on a binary word with the same uniform bound.
* Either [rounding on a word](GeneralDeltaIP/WordSplit/Results.lean) or
  [rounding on bounded unions](GeneralDeltaIP/WordExchange/Results.lean)
  suffices. The second argument [bounds the number of gain types](GeneralDeltaIP/WordExchange/Types.lean)
  using exchanges on two parts of a maximum partition. It then rounds
  corrections supported on at most one part of each type.
* [Local rounding](GeneralDeltaIP/LocalStep/Results.lean) follows from
  lifting at the preceding rank and a rank loss on bounded unions.
  The [rank induction](GeneralDeltaIP/LiftInduction/Results.lean) first
  proves splitting at the new rank and then uses it to obtain lifting
  at that rank. The induction hypothesis allows all positive minor caps.
* [The two inputs to this induction](GeneralDeltaIP/ThinPacking/Assembly.lean)
  are a uniform fractional packing estimate for positive circuits and a
  width estimate for the words of gain zero modulo a fixed integer.
  The [centered packing reduction](GeneralDeltaIP/Centered/Results.lean)
  further reduces the width estimate to a second packing assertion.
  [Ordinary positive packing](GeneralDeltaIP/PortTree/Assembly.lean)
  is proved, giving splitting for two gains and the corresponding guided
  IP algorithm. [Marked packing](GeneralDeltaIP/AllGains/Results.lean)
  supplies the second input, closing the induction at every fixed rank.

```mermaid
flowchart TD
  node["BagDisplays"] --> regions["RegionDisplays"]
  ports["PortConstruction and the three node cases"] --> node
  thin --> two["TwoSplitting"]
  two --> twoip["TwoGainIP"]
  signed["SignedModels and SignedExtension"] --> regions
  regions --> packing["PositivePacking"]
  packing --> thin["ThinSupports"]
  residual["SparseResidual"] --> full["FullWidth"]
  full --> thin
  full --> robust["RobustWidth"]
  marked["CenteredPacking"] --> residue["ResidueWidth"]
  markedwidth["MarkedWidth and TraceCenter"] --> residue
  residue --> robust
  robust --> interior["InteriorRecovery"]
  geometry["Flatness and grid interpolation"] --> interior
  thin --> induction["liftInduction"]
  interior --> induction
  induction --> split["GeneralSplitting"]
  induction --> lift["GeneralLift"]
  split --> withguide["WithGuide"]
```

For the thin-support argument, [packing duality](GeneralDeltaIP/PackingDual/Results.lean)
gives a low-cost fractional cover. [A small-lift obstruction](GeneralDeltaIP/ThinPacking/Obstruction.lean)
then excludes a nonzero lattice point in a sufficiently small dilation.
For the other argument, [a width bound](GeneralDeltaIP/FullWidth/Results.lean)
first concerns all words. The [width transfer](GeneralDeltaChallenges/Residual.lean)
is the step that imposes the congruence. [Interior recovery](GeneralDeltaIP/InteriorHull/Results.lean)
uses grid interpolation and one conformal exchange to obtain the target.

[Marked width](GeneralDeltaIP/MarkedWidth/Results.lean) and
[centering](GeneralDeltaIP/TraceCenter/Results.lean) are unconditional.
[The centered packing assertion](GeneralDeltaChallenges/Coupled.lean)
asks for a TU extension projecting isomorphically onto the kernel and a
uniform bound on the packing of marked circuits whenever the auxiliary
coordinates of a centered interior point stay bounded. The reduction
uses only this property of a signed decomposition.

## Signed potential spaces

The [family definitions](GeneralDeltaChallenges/Potential.lean)
separate the packing bound from the distance to ground.
[`potentialSplitting` and `potentialLift`](GeneralDeltaIP/PotentialPinning/Results.lean)
are unconditional under the stated matrix and family hypotheses.
Both use the same [joint induction](GeneralDeltaIP/PotentialStep/Results.lean).

1. [Signed replication](GeneralDeltaIP/PotentialCopies/Results.lean)
   permits word splitting. [The general transfer](GeneralDeltaIP/PartPinning/Results.lean)
   only needs pinning to a class with small lifts on each bounded union
   of parts. [The unit-word argument](GeneralDeltaIP/UnitRadius/Results.lean)
   bounds the radius and finds a short negative walk whenever one exists.
   [Killing that walk](GeneralDeltaIP/ShortPins/Results.lean) lowers the
   packing bound. The [balanced base case](GeneralDeltaIP/PotentialRegular/Results.lean)
   uses the TU solver.
2. [Lifting on a class](GeneralDeltaIP/ClassStep/Results.lean) takes
   three alternatives on interior supports. Pins can move to a simpler
   family, reduce the gain rank on the collective support, or be
   unnecessary because the residue hull is sufficiently wide.
3. [A sheet model](GeneralDeltaChallenges/SheetModel.lean) supplies
   the two geometric implications. [Support estimates](GeneralDeltaIP/ModelSupport/Results.lean)
   combine regular rounding with [water filling](GeneralDeltaIP/Waterfill/Results.lean).
   [The pinning argument](GeneralDeltaIP/ModelPins/Results.lean) combines
   the [regular cone lemma](GeneralDeltaIP/ConeWidth/Results.lean) with
   the [literal transversal](GeneralDeltaIP/PatchPins/Results.lean).
4. For [grounded potentials](GeneralDeltaChallenges/Wiring.lean) an
   interior support with no short negative walk has a
   [padded cover](GeneralDeltaIP/PaddedCover/Results.lean). The
   [construction](GeneralDeltaIP/WiredSheet/Long.lean) turns it into
   a model. All the [alternatives](GeneralDeltaIP/PotentialStep/Sheets.lean)
   therefore hold for the next packing bound.

## Adding signed flows

The [mixed system](GeneralDeltaChallenges/Mixed.lean) is a direct sum
on disjoint coordinates. Its first block has a private TU matrix and
a signed center. A regular summand fits here with empty center. The
other block gives grounded potential readings. Both blocks can be empty.

1. The [graph question](GeneralDeltaChallenges/SignedPairs.lean)
   asks for bounded physical vertex deletions making a directed lift acyclic.
   [Ordering the remaining states](GeneralDeltaIP/OrderedBalance/Results.lean)
   then bounds the total price of the edges for a choice of vertex signs.
   [The degree estimate](GeneralDeltaIP/PieceBound/Results.lean) allows
   [switching a whole circuit partition](GeneralDeltaIP/SwitchPieces/Results.lean).
2. [One witness](GeneralDeltaIP/WitnessWord/Results.lean) suffices to
   test the prices on every private block of arity at most three.
   [Charging its two parts](GeneralDeltaIP/WingBudget/Results.lean)
   gives a uniform price bound on all private words. The
   [pinning argument](GeneralDeltaIP/ExportPin/Reduction.lean)
   annihilates one functional. [Circuit exports](GeneralDeltaIP/ExportRegular/Results.lean)
   then give regularity of the joint equations. [The implication](GeneralDeltaIP/WingSwitch/Results.lean)
   takes the feedback theorem as a separate input.
3. [Replication and restriction](GeneralDeltaIP/Parallel/Results.lean)
   act separately on each block. For a union of boundedly many parts,
   the [two projections](GeneralDeltaIP/ParallelPacking/Results.lean)
   satisfy the same packing bound. This bounds the grounding radius on
   the potential side and makes the flow side eligible for zero pinning.
   [Rejoining](GeneralDeltaIP/MixedPinning/Rejoin.lean) gives a regular
   kernel plus bounded-radius potentials, where small lifts are available.
   The [splitting reduction](GeneralDeltaIP/MixedPinning/Results.lean)
   accepts any proof of `Flow.WingPin`. [The assembly](GeneralDeltaIP/MixedSplitting/Results.lean)
   uses the feedback theorem below.

## Physical feedback

A site has two states. The reverse of an arc interchanges its endpoints
and flips both signs. Deleting a site removes both states.

1. [Ordinary feedback](GeneralDeltaIP/DirectedFeedback/Results.lean)
   bounds vertex deletions on a single sheet. A
   [live set on a sheet](GeneralDeltaIP/SheetWord/Results.lean)
   supports a nonempty binary circulation. In general the support of a
   live set contains [a negative walk or a circulation](GeneralDeltaIP/CriticalLift/Packing.lean).
2. [Critical regions](GeneralDeltaIP/CriticalStep/Results.lean) and
   [induction on packing](GeneralDeltaIP/Persistent/Results.lean)
   reduce physical feedback to ruling out a cyclic component stable
   under sign reversal that persists through all small deletions.
3. [Building marks](GeneralDeltaIP/RobustMarks/Results.lean) gives an
   arbitrarily long list of marked sites on a physically simple path.
   [The linkage lemma](GeneralDeltaIP/MarkedLinks/Results.lean) allows
   either reading independently at each chosen mark. The
   [reduction](GeneralDeltaIP/MarkedLinks/Reduction.lean) asks for a
   bound on the length of such a list.
4. For one symmetric linkage request, [align the missing positions](GeneralDeltaIP/AlignHoles/Results.lean)
   of the successor map and [pair the available states](GeneralDeltaIP/PortRounding/Results.lean).
   [Tracing](GeneralDeltaIP/TracePairs/Results.lean) gives disjointness
   at physical sites. [The version with unused terminals](GeneralDeltaIP/LooseLinkage/Results.lean)
   also allows more eligible sites than paths.
5. [Integer prices](GeneralDeltaIP/Assignment/Results.lean) fix the
   two times at every state. [Rerouting](GeneralDeltaIP/TimeChoice/Results.lean)
   then gives relative minimality with respect to any smaller set of
   free arcs. [Each strict side](GeneralDeltaIP/TimeSheets/Results.lean)
   lies on a sheet, and [at most one state per path](GeneralDeltaIP/TimeCuts/Results.lean)
   can straddle a fixed time under either half-open convention.
6. [A contact rectangle](GeneralDeltaIP/CommonSide/Results.lean)
   on a sheet gives an [alternating fence](GeneralDeltaIP/FenceBridge/Results.lean).
   [Transfer to the columns](GeneralDeltaIP/TransferCenter/Results.lean)
   controls losses when sites are deleted. Excluding such a fence
   gives a [rerouting with few heavily used references](GeneralDeltaIP/ContactReduction/Results.lean)
   and [one physical representative per request](GeneralDeltaIP/Simultaneous/Results.lean).
7. [Marked segments](GeneralDeltaIP/MarkedSegments/Results.lean) and
   [trimming](GeneralDeltaIP/TrimRequest/Results.lean) put those requests
   in a common exterior digraph. Each return gives a
   [negative walk](GeneralDeltaIP/PlainReturn/Results.lean). Hence a
   sufficiently long marked path [forces a fence](GeneralDeltaIP/ForcedBoard/Results.lean).
   [The next obstruction](GeneralDeltaChallenges/FenceObstruction.lean)
   asks for a contradiction from that fence and the two packing bounds.
8. [Disjoint cells](GeneralDeltaIP/BoardMesh/Results.lean) represent
   each crossing by a physical region with a root. The
   [network assertion](GeneralDeltaChallenges/Network.lean) asks for
   ordered routing inside a protected region, with two large symmetric
   state linkages outside. [Balanced matching](GeneralDeltaIP/BalancePorts/Results.lean)
   and [labelling the exterior paths](GeneralDeltaIP/MatchExterior/Results.lean)
   give enough distinct ports on both sides.
9. [Selecting terminal orders](GeneralDeltaIP/Lanes/Results.lean)
   preserves a fixed partition of the selected ports. A maximum
   argument [closes each group](GeneralDeltaIP/NetworkBound/Closure.lean).
   This [violates the packing bound](GeneralDeltaIP/NetworkBound/Results.lean).
   This [reduces physical feedback](GeneralDeltaIP/NetworkBound/Reduction.lean)
   to finding the network.
10. [Protecting a rectangle](GeneralDeltaIP/PanelInterior/Results.lean)
    keeps only sites on connections between its roots. This still
    accommodates all the interior tracks. [A spare column](GeneralDeltaIP/SpareColumn/Results.lean)
    survives the union of the proposed deletion sets. Two walks in
    the surviving component join its ends in opposite readings.
    [From any clean rectangle](GeneralDeltaIP/MeshArrangement/Turn.lean)
    each reading can return to one of the two starts.
11. A [failed exterior linkage](GeneralDeltaIP/SwitchTest/Results.lean)
    gives a small separator. The states reachable from the remaining
    ports form a sheet. [Clearing this sheet](GeneralDeltaIP/ClearApproach/Results.lean)
    allows a bounded number of further deletions. The [two orders of
    first contact](GeneralDeltaIP/EarlyVisits/Results.lean) then
    [force a rectangle with both linkages](GeneralDeltaIP/OneNetwork/Results.lean).
    [The assembly](GeneralDeltaIP/PhysicalFeedback/Results.lean)
    proves all intermediate obstructions and `Flow.PhysicalFeedback`.

## Positive circuit packing

[The regional argument](GeneralDeltaIP/RegionPacking/Results.lean) assumes
a family of regions with small boundaries and local displays. A greedy
cover selects at most the integral packing bound many regions. At each
one, the [trace estimate](GeneralDeltaIP/TracePacking/Results.lean)
handles supports crossing its boundary. The central supports are covered by
[one of three local estimates](GeneralDeltaIP/DisplayPacking/Results.lean).

* [Directed cycles](GeneralDeltaIP/Heavy/Results.lean) use the
  directed-wall theorem from the earlier library.
* [Ordered potentials](GeneralDeltaIP/TensionPacking/Results.lean) use
  disjoint upper cuts and a bound on the total increase between extrema.
* [Repeated column types](GeneralDeltaIP/RareTypes/Results.lean) use a
  cover by all occurrences of the rare types.

[The signed model](GeneralDeltaIP/SignedModel/Assembly.lean) imports
Paper II's tree and the joint TU projection. Fixing redundant coordinates
at zero gives a faithful extension for the packing argument.
[The transfer interface](GeneralDeltaChallenges/Ports.lean) separates
the restrictions and gluing on incident sides from the local graph and
matrix arguments. [The construction](GeneralDeltaIP/PortTree/Results.lean)
establishes the packing limit with arbitrary reversible corrections.
The [graphic](GeneralDeltaIP/GraphPorts/Results.lean),
[cographic](GeneralDeltaIP/OrderPorts/Results.lean) and
[matrix](GeneralDeltaIP/MatrixPorts/Results.lean) proofs use just that
interface. [The assembly](GeneralDeltaIP/PortTree/Assembly.lean)
closes all the premises of positive packing.

## Marked circuit packing

The following independent components enter the proof of
[`CenteredPacking`](GeneralDeltaChallenges/Coupled.lean).

* [Disjoint active words](GeneralDeltaIP/ActiveLimit/Results.lean)
  give the uniform integral bound used to start the induction.
* [Arm rounding](GeneralDeltaIP/ArmRounding/Results.lean) and
  [reserved labels](GeneralDeltaIP/ReservedLabels/Results.lean)
  give a midpoint construction and a criterion for restoring the missing
  part of the group label.
* [Marked cycles](GeneralDeltaIP/MarkedGraph/Results.lean) can be hit
  with a bounded vertex set under the zero-residue condition on packings.
  [Small supports](GeneralDeltaIP/MarkedTypes/Results.lean) suffice for
  a direct mass bound if short disjoint families satisfy that condition.
  [Separating heights](GeneralDeltaIP/HeightSeparation/Results.lean)
  gives a quantitative choice of weights for the potential case.

[The layout proof](GeneralDeltaIP/LayoutReduction/Assembly.lean)
localizes the mass at a node with quiet incident sides by induction on
the disjoint packing bound. [Devices](GeneralDeltaIP/DeviceReduction/Results.lean)
encode the lifts on these sides. [Table reduction](GeneralDeltaIP/TableReduction/Results.lean)
reserves a bounded set of devices and passes to a group quotient.

The [graphic case](GeneralDeltaIP/GraphicTables/Results.lean) uses a
channel transversal. [The matrix case](GeneralDeltaIP/MatrixTables/Results.lean)
uses atoms on at most six slots. [The cographic case](GeneralDeltaIP/CutPacking/Assembly.lean)
uses a lattice of cuts with local choices. It separates the geometry of
the three-bit readings, the proof of the transversal from each endpoint,
and a uniform estimate on the distance between useful pins in each
height interval. [The assembly](GeneralDeltaIP/TableReduction/Assembly.lean)
returns through the same interfaces to give the packing estimate for
the whole layout.

## The structural direction

* [Duality, cap descent, triangular length and flags](GeneralDeltaChallenges/Structural.lean)
  work on finite label types. The [stability bounds](GeneralDeltaIP/Lipschitz/Basic.lean)
  control both triangular and cross-disjoint lengths under changes of space.
* [Finite replacement](GeneralDeltaChallenges/Replacement.lean) uses
  finite profiles of rational panels and binary comparison data.
  [Minimum obstructions](GeneralDeltaIP/Minimum/Assembly.lean) reduce the
  problem to spaces with one uniform bound on the smaller shore of each
  cut. [Width](GeneralDeltaIP/Width/Family.lean) must diverge if distance does.
* [The clique dichotomy](GeneralDeltaIP/Clique/Assembly.lean) uses that
  controlled family. The [large-clique implication](GeneralDeltaIP/Clique/Case.lean)
  uses the join and cell assertions separately. Extraction of large grids
  from a width bound is [conditional on grid exclusion](GeneralDeltaIP/Grid/Extraction.lean).
* A separate path through [tested minors](GeneralDeltaIP/Cores/Assembly.lean)
  proves the equivalence with a restoration assertion.
  [The three-connected reduction](GeneralDeltaIP/Three/Assembly.lean)
  further restricts restoration. [The uniform bound](GeneralDeltaIP/Comparison/Consequences.lean)
  also gives all three restoration implications directly.

### Excluding a grid

[The reduction to linked sets](GeneralDeltaIP/GridReduction/Results.lean)
applies to arbitrary binary spaces. Grid size here counts unit squares
along one side. [The grid inside the dual](GeneralDeltaIP/GridDual/Results.lean)
uses the unit face boundaries. [Exclusion in both polarities](GeneralDeltaIP/GridOpp/Results.lean)
then follows at the cost of one extra unit.

1. [A large branch-width](GeneralDeltaIP/GridMany/Results.lean) gives a
   fully linked set of any prescribed smaller size at least four.
   [Minimize the number of labels](GeneralDeltaIP/GridFewest/Basic.lean)
   while keeping the exclusion and a fully linked set of this size.
   The minimizer may be a different representation.
2. On a terminal-free shore [split off the common parameters](GeneralDeltaIP/GridSplit/Results.lean).
   The [cut order formula](GeneralDeltaIP/GridOrder/Results.lean) uses
   two trace intersections. The [minor description](GeneralDeltaIP/GridRead/Results.lean)
   uses pins and an injective list of readings.
3. [Two finite tables](GeneralDeltaIP/GridShort/Results.lean) suffice to
   [preserve linkage](GeneralDeltaIP/GridLinks/Results.lean) and
   [preserve exclusion](GeneralDeltaIP/GridLift/Results.lean). Replacing
   that shore by a short representative [bounds its size](GeneralDeltaIP/GridFewest/Results.lean).
   [Removing a few terminals](GeneralDeltaIP/GridBound/Results.lean)
   gives uniform control for all shores.
4. [The linked-set bound](GeneralDeltaIP/GridMain/Results.lean) in
   the controlled class now gives both binary and rational
   grid exclusion. The separate [crossing cuts](GeneralDeltaIP/GridCross/Results.lean)
   and [grid transfer under perturbations](GeneralDeltaIP/GridTransfer/Results.lean)
   support the original reduction via rational spaces.

Inside the linked-set problem, work with [connectivity between two sets](GeneralDeltaChallenges/GridConnect.lean).
[Independent links](GeneralDeltaIP/GridMaximum/Results.lean) attain the
minimum separating order and [common bases](GeneralDeltaIP/GridBase/Results.lean)
handle full linkage. [Tight cuts](GeneralDeltaIP/GridPrefix/Results.lean)
also allow isolated positions left by the minor operations.

For the circuit extraction, [spanning layers](GeneralDeltaChallenges/GridLayers.lean)
of flats have [bounded height](GeneralDeltaIP/GridHeight/Results.lean)
above a fixed rank. [Counting losses](GeneralDeltaChallenges/GridFamilies.lean)
under contractions gives [linear density](GeneralDeltaIP/GridCount/Results.lean).
If a large flat had only high-rank cocircuits, [pruning a hyperplane](GeneralDeltaIP/GridPrune/Results.lean)
would give arbitrarily many spanning layers. This proves the
[small-cocircuit bound](GeneralDeltaIP/GridSmallCo/Results.lean).

The [circuit reduction](GeneralDeltaIP/GridPass/Results.lean) separates
the following steps.

1. In the dual, select a [cocircuit away from one mark](GeneralDeltaIP/GridSelect/Results.lean).
   Find a [large remaining part](GeneralDeltaIP/GridSparse/Results.lean)
   and [compress the marked part](GeneralDeltaIP/GridCompress/Results.lean)
   to carry out [induction](GeneralDeltaIP/GridOrdered/Results.lean).
   [Extract blocks](GeneralDeltaIP/GridExtract/Results.lean) and
   [equalize the rank loss](GeneralDeltaIP/GridLevel/Results.lean)
   to obtain a [bundle](GeneralDeltaIP/GridBundle/Results.lean).
2. For a large fully linked set, [trim short links](GeneralDeltaIP/GridTrim/Results.lean)
   and [take a sample](GeneralDeltaIP/GridSample/Results.lean).
   The [long-circuit lemma](GeneralDeltaIP/GridLong/Results.lean)
   depends on [joining two circuits](GeneralDeltaIP/GridJoin/Results.lean)
   and [contracting a longest circuit](GeneralDeltaIP/GridDrops/Results.lean).
   [Repeated sampling](GeneralDeltaIP/GridReserved/Results.lean)
   and [sealing a shore](GeneralDeltaIP/GridSeal/Results.lean)
   force [long strands](GeneralDeltaIP/GridSeries/Results.lean)
   in one polarity.
3. Choose [common terminals](GeneralDeltaIP/GridBegin/Results.lean).
   The [first pass](GeneralDeltaIP/GridFirstPass/Results.lean)
   orders the selected strands and [contracts a reserve](GeneralDeltaIP/GridDirect/Results.lean).
   The [second pass](GeneralDeltaIP/GridSecondPass/Results.lean)
   runs backwards. This gives precisely the family prohibited by the
   [circuit obstruction](GeneralDeltaIP/GridPorts/Results.lean).

[Whole-strand contraction](GeneralDeltaIP/GridWhole/Results.lean)
uses the following independent results.

1. [Maximize operations preserving the linkage](GeneralDeltaIP/GridPrepare/Results.lean).
   Read a [common basis order](GeneralDeltaIP/GridBasisOrder/Results.lean)
   and the [prefix formula](GeneralDeltaIP/GridRows/Results.lean).
2. [Choose intervals](GeneralDeltaIP/GridWindow/Results.lean) with the
   same set of row types in every gap. Bound the [exceptional strands](GeneralDeltaIP/GridBad/Results.lean),
   [inspect the last strand](GeneralDeltaIP/GridLast/Results.lean) and
   [extract a repeated pattern](GeneralDeltaIP/GridPattern/Results.lean).
3. [Few active types](GeneralDeltaIP/GridFewTypes/Results.lean) guarantee
   enough linkage after contraction. Otherwise [keep one row per type in
   each gap](GeneralDeltaIP/GridLevels/Results.lean). [The degree bound](GeneralDeltaIP/GridDegree/Results.lean)
   forces a [long shortest path](GeneralDeltaIP/GridLongPath/Results.lean),
   which [gives a grid](GeneralDeltaIP/GridPathGrid/Results.lean).

The [obstruction](GeneralDeltaChallenges/GridSelection.lean) uses three steps.

1. [Protect earlier assignments](GeneralDeltaIP/GridAssign/Results.lean)
   while contracting a common set for all ordered pairs of circuits.
2. [Bound the number of cells](GeneralDeltaIP/GridMasks/Results.lean)
   and [pick a rectangle](GeneralDeltaIP/GridPickCells/Results.lean)
   whose columns retain [exactly two components](GeneralDeltaIP/GridCellMinor/Results.lean).
3. [Thin one side](GeneralDeltaIP/GridThinning/Results.lean) to get
   constant or distinct units. [Assign the edges](GeneralDeltaIP/GridPorts/Selection.lean)
   of a complete bipartite graph and [extend local assignments](GeneralDeltaIP/GridPatching/Results.lean).
   [Project the equations](GeneralDeltaIP/GridProjection/Results.lean)
   and apply [density in the appropriate polarity](GeneralDeltaIP/GridCode/Results.lean).

### Binary flags and small cells

1. [Flag laws](GeneralDeltaIP/FlagLaws/Results.lean) detect regularity,
   bound the change under perturbations and handle iterated coordinate
   minors. [Complementing and reversing flags](GeneralDeltaIP/FlagDual/Results.lean)
   preserves the maximum count.
2. [Regular shores](GeneralDeltaIP/FlagTangle/Results.lean) orient the
   cuts of bounded order when all lower-count minors have bounded
   distance and the ambient space is sufficiently far from regular.
3. For order one, [maximize private rank](GeneralDeltaIP/BlockOne/Results.lean)
   and simplify the resulting center. A violating cut would allow a
   [merge](GeneralDeltaIP/BlockMerge/Results.lean) increasing private rank.
   This bounds the center distance using the three-connected minors.
4. [Detach bad blocks](GeneralDeltaIP/BlockDetach/Results.lean) by
   bounding a maximal free subfamily. An [exterior reading](GeneralDeltaIP/BlockTable/Results.lean)
   gives a [staircase](GeneralDeltaIP/BlockStair/Results.lean), and
   [its flag](GeneralDeltaIP/BlockChain/Results.lean) bounds the length.
   [Good blocks](GeneralDeltaIP/BlockGood/Results.lean) reattach using
   the same nested gluing theorem as the rational compression argument.
5. [The order-one step](GeneralDeltaIP/BlockRestoration/Results.lean)
   is proved. [Induction on the count](GeneralDeltaIP/FlagInternal/Results.lean)
   reduces the binary internal test to the order-two step. These are
   binary minors throughout, with no intervening saturation.
6. [The order-two partition](GeneralDeltaIP/WingTwo/Results.lean)
   exposes representatives for all three boundary directions. The
   [exposure argument](GeneralDeltaIP/WingExposure/Results.lean) uses
   binary basis exchanges. A three-label wing may use another block
   as a supplier. [Bad wings](GeneralDeltaIP/WingBoundary/Results.lean)
   always supply all three directions internally.
7. A bound on well-linked bad wings implies order-two restoration.
   [Concentrate](GeneralDeltaIP/WingGroups/Results.lean) the marks and
   [pin a few groups](GeneralDeltaIP/WingPrune/Results.lean) to lower the
   order of all remaining groups. [Restore good wings and then groups](GeneralDeltaIP/WingRebuild/Results.lean)
   with a common regular comparison.
8. To bound the marked family, [transfer the cut test](GeneralDeltaIP/MarkTransfer/Results.lean)
   and [thin the marks](GeneralDeltaIP/MarkThin/Results.lean) after sparse
   repair. The [exterior theorem](GeneralDeltaIP/MarkGraphStep/Results.lean)
   gives independent copies or stars at selected triples.
   [Counting nonregular layers](GeneralDeltaIP/MarkBound/Count.lean)
   after reversing the same operations on both spaces
   [bounds the number of marks](GeneralDeltaIP/MarkBound/Results.lean).
9. To prove the exterior theorem, [minimize the marked minor](GeneralDeltaIP/MarkMinimal/Results.lean).
   [Internal four-connectivity](GeneralDeltaIP/MarkRigid/Results.lean)
   and [regularity](GeneralDeltaIP/MarkClassify/Results.lean) give a graph
   in one of the two polarities. [Sample pieces](GeneralDeltaIP/MarkPool/Results.lean),
   [route their arms](GeneralDeltaIP/MarkFan/Results.lean) to a path and
   [separate groups](GeneralDeltaIP/MarkZones/Results.lean) along it.
   [Connected vertex sets](GeneralDeltaIP/MarkAssemble/Results.lean)
   for distinct groups share at most a single common vertex. [Pinning the
   internal edges](GeneralDeltaIP/MarkSites/Results.lean) produces the
   six-label configurations. [Duality](GeneralDeltaIP/MarkDualPanel/Results.lean)
   handles the cographic case.
10. The [large-clique route](GeneralDeltaIP/CellRoute/Results.lean)
   uses this test in place of the general join bound. Cell models
   [persist in minors](GeneralDeltaIP/CellMinor/Results.lean). In an
   internally four-connected minor, a cell of size at least four
   leaves at most three labels outside. With smaller cells and at least
   six labels, [an incidence representation](GeneralDeltaIP/CellGraph/Results.lean)
   gives regularity. The [large-clique case](GeneralDeltaIP/CliqueRecover/Results.lean)
   and the [excluded-clique case](GeneralDeltaIP/Comparison/Results.lean) are proved.

### Repairing a clique restriction

The following steps prove the repair input of b6a695effce9cf85(1).
The claim used here is [`Clique.Repair`](GeneralDeltaChallenges/CliqueClean.lean).
It restricts the space of joint physical words and vertex potentials.
Its dual must allow mark generation by words of weight at most two
after every choice of physical zero pins.

1. [Lifting a binary minor](GeneralDeltaIP/CliqueLift/Results.lean)
   preserves the cap bound. [Rational charts](GeneralDeltaIP/CliqueChart/Results.lean)
   then give the [two-star bound](GeneralDeltaIP/CliqueLimit/Results.lean).
   A [Fano grade](GeneralDeltaIP/CliqueGrade/Results.lean) consumes one
   unit of the flag bound. This limits the exceptional basis positions.
   [Counting translated points](GeneralDeltaIP/CliqueCount/Results.lean)
   and [passing to affine coordinates](GeneralDeltaIP/CliqueAffine/Results.lean)
   bound the number of [missing vertex indicators](GeneralDeltaIP/CliqueDifference/Results.lean).
   This bounds the active marks of [every clean section](GeneralDeltaIP/CliqueClean/Results.lean).
2. The [binary relation theorem](GeneralDeltaIP/GroupOpen/Enlarge.lean)
   works independently of all cap assumptions. Maximize clean dimension
   s and then active mark count r. [Representative sections](GeneralDeltaIP/GroupReps/Basic.lean)
   and [short lifts](GeneralDeltaIP/GroupShort/Results.lean) let us
   [split off new marks](GeneralDeltaIP/GroupFresh/Detach.lean).
   [Physical copies and inactive marks](GeneralDeltaIP/GroupReduce/Results.lean)
   reduce the argument to a fully active grouped section with an injective
   physical projection.
3. On that section the [physical readings](GeneralDeltaIP/GroupRead/Results.lean)
   are pure or given by a [laminar family](GeneralDeltaIP/GroupNested/Results.lean).
   [Exchange](GeneralDeltaIP/GroupExchange/Update.lean) controls how literal
   readings change and [excludes a simultaneous hit](GeneralDeltaIP/GroupTriple/Results.lean)
   on both complementary types and a type in a different group.
4. [A cut of order at most 2r](GeneralDeltaIP/GroupCut/Results.lean)
   separates the marks from the nonzero pure readings. Away from these
   pure positions, [opening the parities](GeneralDeltaIP/GroupOpen/Results.lean)
   costs at most r − s dimensions. Its [physical tests](GeneralDeltaIP/TestPivot/All.lean)
   use the [obstruction for repeated copies](GeneralDeltaIP/SignalLine/Obstruction.lean).
   [Joining across the cut](GeneralDeltaIP/GroupAttach/Results.lean)
   proves enlargement at cost at most 3r.
5. [Repair](GeneralDeltaIP/CliqueRepair/Full.lean) applies this to the
   dual relation, retains even mark parity and returns to row coordinates.
6. [Completing the pins](GeneralDeltaIP/CliqueLocate/Results.lean)
   makes the clique span. After repair, [each physical position](GeneralDeltaIP/CliqueVertices/Results.lean)
   is a difference of two potentials, possibly zero. This gives a
   [graphic representation](GeneralDeltaIP/CliqueStart/Results.lean)
   with one cell per label. [Releasing a pin](GeneralDeltaIP/CliqueUnpin/Results.lean)
   adds at most one to the distance. [Restoration](GeneralDeltaIP/CliqueUndo/Restore.lean)
   reduces the remaining argument to recovering that unit each time.
7. [Parent recovery](GeneralDeltaIP/CliqueRecover/Assembly.lean)
   gives a coarser partition with the original distance
   bound and enough complementary rank. [The edge bound](GeneralDeltaIP/CliqueEdges/Results.lean)
   and [refinement](GeneralDeltaIP/CliqueParents/Results.lean)
   then suffice to resume restoration.

### Drawing a modular clique

The [route via the terminal clique](GeneralDeltaIP/TerminalResult/Core.lean)
uses a graphic representation that respects prescribed terminals. Here the reading on a relation is the vector of terminal bits.
A simple vector is zero or a pair. The reduction keeps track of which
terminal bit is which, even when two physical labels agree.

1. [Choose an intermediate space](GeneralDeltaIP/TerminalPick/Results.lean)
   of minimum dimension. Use each word on a component as a marker.
   [Boundary rigidity](GeneralDeltaIP/TerminalThin/Results.lean) and
   [the pair condition](GeneralDeltaIP/TerminalPairs/Results.lean)
   transfer to the markers. [Lifting the drawing](GeneralDeltaIP/TerminalCells/Results.lean)
   then gives [triangle cells](GeneralDeltaIP/TerminalDecompose/Results.lean).
2. [Encoding the relations](GeneralDeltaIP/TerminalEncode/Results.lean)
   and [transferring order](GeneralDeltaIP/TerminalOrder/Results.lean)
   reduce the needed [graphic core](GeneralDeltaChallenges/TerminalCore.lean)
   to [a column statement](GeneralDeltaChallenges/TerminalAmbient.lean).
   [Translation back](GeneralDeltaIP/TerminalTranslate/Results.lean)
   recovers the exact relation space and the given terminal readings.
3. [The base case](GeneralDeltaIP/TerminalNear/Results.lean)
   covers all lists of rank at most one more than the public clique.
   [Linking](GeneralDeltaIP/TerminalLink/Results.lean) and
   [projection](GeneralDeltaIP/TerminalProject/Results.lean) identify
   an order-three boundary with a subspace of the terminal readings.
   [A full component](GeneralDeltaIP/TerminalFull/Results.lean)
   gives [simultaneous witnesses](GeneralDeltaIP/TerminalWitness/Results.lean)
   for pairs. The [interface theorem](GeneralDeltaIP/TerminalInterface/Results.lean)
   gives exactly four terminals with every pair realized by an exact
   trace.
4. [Deleting or contracting a directed arc](GeneralDeltaIP/TerminalFuse/Results.lean)
   preserves a strict neighborhood inequality. [Minimal lists](GeneralDeltaIP/TerminalPrune/Results.lean)
   and [assigning parity bits](GeneralDeltaIP/TerminalLeaf/Results.lean)
   give [rooted parity cells](GeneralDeltaIP/TerminalParity/Results.lean).
   [The four-neighbor bound](GeneralDeltaIP/TerminalNeighbors/Results.lean)
   supplies the initial inequality. If an extra column had more than
   two ends, the cells would [expose a forbidden line](GeneralDeltaIP/TerminalBlock/Line.lean).
   Thus we can [restore a deleted column](GeneralDeltaIP/TerminalBlock/Results.lean).
   For a prescribed set of ends, [Hall matching](GeneralDeltaIP/TerminalMatching/Results.lean)
   and [following the matching](GeneralDeltaIP/TerminalFollow/Results.lean)
   give [disjoint connections or a separating set](GeneralDeltaIP/TerminalPaths/Results.lean).
5. [Four spokes](GeneralDeltaIP/TerminalClose/Results.lean) occur outside
   the hyperplane of a rank-four side. [Projecting](GeneralDeltaIP/TerminalLift/Weak.lean)
   along one of them leaves only triple violations. [Triangle replacement](GeneralDeltaIP/TerminalWeak/Results.lean)
   preserves this property, and [undoing the replacements](GeneralDeltaIP/TerminalBranch/Weak.lean)
   only requires the drawing theorem at smaller rank.
6. If two projected spokes are disjoint, [the four ends are blocked](GeneralDeltaIP/TerminalCorner/Blocked.lean).
   [The last spoke](GeneralDeltaIP/TerminalLast/Results.lean) adds at most
   one more shared vertex. [Grouping the spokes](GeneralDeltaIP/TerminalSqueeze/Results.lean)
   singles out a terminal and leads to [a final projection](GeneralDeltaIP/TerminalNewTip/Results.lean).
   This proves [the small-side step](GeneralDeltaIP/TerminalCorner/Results.lean).
7. For [two large sides](GeneralDeltaIP/TerminalLarge/Results.lean),
   [choose a direction](GeneralDeltaIP/TerminalFive/Results.lean) to omit
   from the rank-three boundary. [The five remaining points](GeneralDeltaIP/TerminalFiveTraces/Results.lean)
   can be used as markers. [Maximality](GeneralDeltaIP/TerminalMax/Results.lean)
   allows the two sides to be drawn separately. [Restore the missing pair](GeneralDeltaIP/TerminalRestoreSix/Results.lean)
   and [join the drawings](GeneralDeltaIP/TerminalGlue/Results.lean)
   along the four terminals. This closes [the induction](GeneralDeltaIP/TerminalInduction/Results.lean).
8. [Removing unused vertices](GeneralDeltaIP/TerminalResult/Full.lean)
   gives an isomorphism onto the full even space. [The drawing in relation coordinates](GeneralDeltaIP/TerminalResult/Core.lean)
   proves triangle refinement. For [a pair join](GeneralDeltaIP/PairPresent/Results.lean)
   the shores can serve as the parents. If both shores are large, each
   refined cell has a large complement and bounded cut order. Hence all
   cells have bounded size and [the distance bound follows](GeneralDeltaIP/PairRefine/Results.lean).
9. [The main implication](GeneralDeltaIP/CliqueMain/Results.lean)
   combines parent recovery with the excluded-clique case and pricing.
   [Discharging parent recovery](GeneralDeltaIP/CliqueRecover/Results.lean)
   leaves the latter two hypotheses.

### Recovering a parent partition

Recovery has its own [statement](GeneralDeltaChallenges/CliqueParents.lean).
The following parts of that argument now have proofs.

1. [Record the gain bits and split private components](GeneralDeltaIP/CliqueGains/Results.lean).
   A [rank-three projection](GeneralDeltaIP/CliqueSix/Results.lean)
   and the [local pair bound](GeneralDeltaIP/CliqueContacts/Results.lean)
   give [scalar labels on each star](GeneralDeltaIP/CliqueScalarGraph/Results.lean).
2. [Thin the specified clique](GeneralDeltaIP/CliqueSurvive/Results.lean).
   [Cancel one label in its cell](GeneralDeltaIP/CliqueEdgeWords/Results.lean),
   [identify classes](GeneralDeltaIP/CliquePinClasses/Results.lean)
   and [lift all compatible potentials](GeneralDeltaIP/CliqueRead/Results.lean).
   The resulting [class model](GeneralDeltaIP/CliqueModel/Results.lean)
   remembers the labels of the original clique.
3. For signed networks, [pack odd paths](GeneralDeltaIP/SignedPacking/Results.lean).
   [Clear unused branches](GeneralDeltaIP/SignedClear/Results.lean)
   and [contract them](GeneralDeltaIP/SignedSnap/Results.lean) for a second
   application. This proves a [signed clique alternative](GeneralDeltaIP/SignedAlt/Results.lean).
   [Normalize the branches](GeneralDeltaIP/SignedNormalize/Results.lean)
   and [take a common balanced part](GeneralDeltaIP/SignedShared/Results.lean)
   assuming the extra matching is excluded. [Path closure](GeneralDeltaIP/SignedClosed/Results.lean)
   allows trimming the branches.
4. [Extend a single traversal](GeneralDeltaIP/CliqueSection/Results.lean)
   to an exact private section. [Three sections](GeneralDeltaIP/CliqueWireTriple/Results.lean)
   give the required scalar readings in sum. The [common forest](GeneralDeltaIP/CliqueForest/Results.lean)
   and [doubled matching](GeneralDeltaIP/CliqueTripleMinor/Results.lean)
   yield a [two-star contradiction](GeneralDeltaIP/CliqueCycleStar/Results.lean).
   Hence the [exclusion](GeneralDeltaIP/CliqueExclusion/Results.lean)
   needed in step 3 is unconditional.
5. [Place each pin class](GeneralDeltaIP/CliqueBranches/Results.lean)
   in a branch. [Select intact branches](GeneralDeltaIP/CliqueChooseRegion/Results.lean)
   and [clear their gains](GeneralDeltaIP/CliqueClearRegion/Results.lean).
   The [resulting region](GeneralDeltaIP/CliqueBalanced/Results.lean)
   still has representatives of the specified clique.
6. [Fold the exterior equations](GeneralDeltaIP/CliqueFoldList/Results.lean)
   and [realize a chosen through gain](GeneralDeltaIP/CliqueThroughSlots/Results.lean).
   The [second exclusion](GeneralDeltaIP/CliqueThrough/Results.lean)
   permits another selection. The [final region](GeneralDeltaIP/CliqueCleanRegion/Results.lean)
   has zero gains on through pairs even after folding. See the
   [proof changes](DIFFERENCES.md) for the two selections.

7. [Track the old tags](GeneralDeltaIP/CliqueFoldFocus/Results.lean)
   inside each folded component. A component seeing two ordinary vertices
   has a single old cell carrying its ordinary readings. This gives the
   [folded display](GeneralDeltaIP/CliqueFolded/Results.lean). A [spoke](GeneralDeltaIP/CliqueSpokes/Results.lean)
   reads one ordinary vertex and an additional value called a hub. It can
   be moved to any ordinary vertex its component sees.
8. [Choose the interior](GeneralDeltaIP/RouteReserve/Results.lean)
   so that a representative center for each exterior spoke type can be
   reserved. A [complete model](GeneralDeltaIP/CliqueArrange/Results.lean)
   survives around the ordinary boundary, the selected spokes and an
   additional set of terminals with independent prices.
9. [Release the links and spokes](GeneralDeltaIP/CliqueReleasePoles/Results.lean).
   [Pinning within branches](GeneralDeltaIP/CliquePhysical/Realize.lean)
   makes every terminal difference a physical coordinate. Both directions
   of the projection onto the interior and terminal values are proved.
10. [Repair the terminal relation](GeneralDeltaIP/CliqueTerminalRepair/Results.lean).
    Sampling independent values suffices because each omitted value must
    become a copy of a retained one. [Pasting](GeneralDeltaIP/CliquePaste/Results.lean)
    keeps the repair cost. [Complementary ranks](GeneralDeltaIP/CliqueParentsRank/Results.lean)
    permit refinement back to the required cell bound. This proves
    [recovery, the cover theorem and the distance bound in the presence
    of a large clique](GeneralDeltaIP/CliqueRecover/Results.lean).

## Two compressions and a regular grid restriction

[Wall.crossingRoute](GeneralDeltaIP/WallRoute/Results.lean) leaves two
inputs. One is the existing pricing problem. The other is
[Wall.Crossing](GeneralDeltaChallenges/WallSteps.lean). It concerns
controlled instances with a cap bound, a clique excluded in each polarity
and a regular binary restriction carrying a prescribed grid minor.
It asks for a pair join with two wide projections after two edited
compressions. A compression may be empty. The requested width can vary
with the edit bound.

* [Detection](GeneralDeltaIP/DeviceDetect/Results.lean) recognizes exactly
  the input forms seen by pins. [Listing](GeneralDeltaIP/DeviceInputs/Results.lean)
  recovers the zero-input fiber, and [expansion](GeneralDeltaIP/DeviceExpansion/Results.lean)
  allows arbitrary joint constraints on all inputs.
  [Normalization](GeneralDeltaIP/DeviceFeed/Results.lean) translates
  these relations into the [split form](GeneralDeltaChallenges/DeviceFrame.lean).
  Downstream proofs can take that form directly.
* [Extraction](GeneralDeltaIP/DeviceExtract/Results.lean) realizes the
  marks by a minor followed by disjoint star operations. The number of
  nonregular layers cannot increase. [Restoration](GeneralDeltaIP/DeviceRestore/Results.lean)
  reduces the reverse distance estimate to the compressed distance
  and bounds on individual blocks. [Two applications](GeneralDeltaIP/DeviceSteps/Results.lean)
  and a final pair join then give a bound depending only on the initial
  flag and cut bounds and the edit budget.
* [Retention](GeneralDeltaIP/PruneCorrect/Results.lean) is independent of
  the compression proof. It suffices to have three independent smaller
  copies and to match one word on coordinates still carrying a prescribed
  minor. [Grids and cones](GeneralDeltaIP/PruneGrid/Results.lean) have
  both properties. [Wall.patchBound](GeneralDeltaIP/WallBound/Results.lean)
  handles instances without the required regular restriction.
* To work on the two geometric steps separately, choose an intermediate
  property of a binary space indexed by a size parameter. Prove
  [Start and Finish](GeneralDeltaChallenges/WallSteps.lean) for it.
  [Thresholds](GeneralDeltaIP/WallSequence/Results.lean) permits the
  first proof to use a subsequence. [Combine](GeneralDeltaIP/WallCombine/Results.lean)
  allocates the width and edit bounds. The current proof supplies neither
  geometric construction.

## From a regular restriction to a graph

* [View](GeneralDeltaChallenges/FocusView.lean) records which readings
  of a simplified space can be seen in each block. Its removal criterion
  lets us [compose the order-one and order-two partitions](GeneralDeltaIP/FocusCore/Results.lean).
  The resulting regular center is large and internally four-connected.
  The proof uses [classification](GeneralDeltaIP/MarkClassify/Results.lean)
  from the earlier analysis of marked triangles.
* For a graphic center take the orthogonal space. In the cographic case
  [group the stars](GeneralDeltaIP/FocusRegroup/Results.lean) and check
  the balances on vertices and shared edges. Either case gives
  [a partition into cells](GeneralDeltaIP/FocusCells/Results.lean).
  The [graphic list](GeneralDeltaIP/FocusList/Results.lean) follows at
  any allowed distance from a regular representative.
* The [grid tangle](GeneralDeltaIP/MosaicTangle/Results.lean) uses only
  ordinary grid labels. The [spoke bound](GeneralDeltaIP/MosaicSpokes/Results.lean)
  controls the extra labels of a cone. Both patterns then admit
  [bounded marks per cell](GeneralDeltaIP/MosaicBounded/Results.lean).
* [Tiling](GeneralDeltaIP/MosaicExpand/Results.lean) creates many copies
  of every desired edge. [Thinning](GeneralDeltaIP/MosaicThin/Results.lean)
  to distinct cells and keeping independent pins makes the cell
  projections full. [The incidence proof](GeneralDeltaIP/MosaicIndependent/Results.lean)
  then gives a graphic or cographic projection. A
  [nine-edge obstruction](GeneralDeltaIP/MosaicCone/Results.lean) rules
  out the cographic case for a cone.
* [Plain and Apex](GeneralDeltaChallenges/MosaicProjection.lean) require
  only the original triangular length bound and a large enough minor.
  Their [proofs](GeneralDeltaIP/MosaicProjection/Results.lean) give
  projections that still have the desired minor.

## From a graphic or cographic grid minor to wall potentials

* The [stars of interior grid vertices](GeneralDeltaIP/InteriorStars/Results.lean)
  can be recognized in any graphic representation. In a graphic
  projection [keep one pin basis](GeneralDeltaIP/InteriorLift/Results.lean)
  and select at most three edges per grid vertex. For a unit pin,
  changing the potential on a contracted vertex leaves at most one
  nonzero selected edge. This gives series classes on the selected edges.
* In the [opposite case](GeneralDeltaIP/InteriorOpp/Results.lean) the
  dual graph may have extra chords. [Tiling](GeneralDeltaIP/BoxSelect/Results.lean)
  either finds a large square with only local edges in the interior,
  or forces a clique or a cone minor. A cone gives the graphic case.
  In a local square, select edges of the grid of faces. The omitted
  side at every face makes each [extra reading](GeneralDeltaIP/BoxRead/Results.lean)
  zero or a single marked difference after pinning.
* [Projection to a series extension](GeneralDeltaIP/BoxProjection/Results.lean)
  works for every subcubic edge selection. [Realization](GeneralDeltaIP/PathRealize/Results.lean)
  numbers each series class as a path with its own internal vertices.
  Applying this to the [trimmed wall](GeneralDeltaChallenges/WallGeometry.lean)
  gives [the exact binary wall projection](GeneralDeltaIP/WallGeometry/Results.lean)
  on distinct original labels in one polarity.

## From a binary grid minor to a rational wall

1. [Choose a chart](GeneralDeltaIP/CapPruneVector/Results.lean) on any
   basis with normalized magnitude above one. A row must contain two
   different nonzero absolute values. Pin the other basis positions.
   This isolates a line of cap greater than one.
2. [Take three copies](GeneralDeltaIP/PruneBranches/Results.lean) of
   a smaller pattern in the reduction. Project on the first branch,
   including the common pins. Stop if its cap is one. If the cap has
   decreased, iterate on this branch. If the full cap persists, both
   reduction identities in [the unchanged-cap lemma](GeneralDeltaIP/CapPruneStrict/Results.lean)
   hold. The line in step 1 now gives a binary word which is nonzero
   on the first branch and vanishes on the selected pins.
3. [Match this word](GeneralDeltaIP/PruneThin/Results.lean) on a
   subset of a second branch retaining a large minor, using a word
   vanishing on the first branch. Their difference witnesses
   [strict descent](GeneralDeltaIP/CapPruneProgress/Results.lean)
   on the projection to the pins and that subset. Otherwise the
   complementary pinned space would have cap one but project onto
   the entire line of step 1.
4. [Stability under bounded edits](GeneralDeltaIP/CapPruneStable/Results.lean)
   accounts for both the change of pins and the possible rank loss
   on the new projection. [Iteration](GeneralDeltaIP/CapPruneKeep/Results.lean)
   gives a cap-one rational projection retaining a prescribed grid
   or cone minor in its own saturated reduction.
5. At cap one, [lift the vertex stars](GeneralDeltaIP/SignLiftStars/Results.lean)
   using the TU row signing criterion of Paper II. Rank equality gives
   [a dependence with full support](GeneralDeltaIP/SignLiftSupport/Results.lean).
   Its signs orient the steps of [the rational graph](GeneralDeltaIP/SignLift/Results.lean).
   This argument also works for disconnected graphs and loops.
6. [Separate the two alternatives](GeneralDeltaIP/SignLiftFork/Results.lean)
   before lifting. A wall in the current projection already suffices.
   A cone in its dual gives a cone minor in the reduction of the
   original dual, with a size adjustment. [Apply the cap-one argument
   again](GeneralDeltaIP/SignLiftExtract/Results.lean) in that polarity.
   The cone forces a projection there. This avoids treating the dual
   of a projection as a projection of the dual.
7. [Combine with localization](GeneralDeltaIP/RationalWallStart/Results.lean).
   For either orientation of the entire problem and arbitrary signs
   on its steps, all the original labels are retained. The unlabelled theorem
   now follows from [the two compression arguments and pricing](GeneralDeltaIP/RationalWallRoute/Results.lean).

## From exact wall potentials to local summands

* [WallStart](GeneralDeltaIP/WallStart/Results.lean) absorbs the choice
  of polarity into the first compression. [TableLabels](GeneralDeltaIP/TableLabels/Results.lean)
  identifies all remaining labels with physical columns in a table of
  equations. [Recovery](GeneralDeltaIP/TableRecovery/Results.lean)
  and [the distance identity](GeneralDeltaIP/TableMetric/Results.lean)
  hold for any finite graph. They use componentwise balance.
* [Physical pins](GeneralDeltaIP/TableExpose/Results.lean) expose the
  minimum order between two lists of marks. [Uncrossing](GeneralDeltaIP/TableUncross/Results.lean)
  permits all remaining assignments at once. The [block split](GeneralDeltaIP/TablePool/Results.lean)
  then costs at most twice the order. [Chart normalization](GeneralDeltaIP/TableEdit/Results.lean)
  keeps the original physical pivots.
* [Combining partial edits](GeneralDeltaIP/TableMerge/Results.lean) and
  [grouping marks](GeneralDeltaIP/TableCommon/Results.lean) handle many
  cluster tests simultaneously. [The display theorem](GeneralDeltaIP/TableDisplay/Results.lean)
  uses only the [separated basis test](GeneralDeltaChallenges/TableTest.lean)
  and a coloring with no repeated color in any closed neighborhood.
  It gives nearby even equations split into physical summands. If one
  summand reads a nonexceptional deep site, all its other tested
  nonexceptional readings are near that site.
* [The geometric argument](#localization-on-the-whole-wall) now verifies
  the test on the actual subdivision. The effects of exceptional paths
  and regularity of a square are separate from this conclusion.

## From separated readings to connected partitions

* [Exposing a square witness](GeneralDeltaIP/SwitchExposure/Results.lean)
  gives even readings on the graph as an actual labelled minor.
  The rows are independent on each of two disjoint sets of marks.
* On [movable vertices](GeneralDeltaChallenges/SwitchStar.lean), each
  marked vertex may go either to its assigned branch or to ground with
  no other changes. [Selecting pairs](GeneralDeltaIP/SwitchUnits/Results.lean)
  on both sides gives a rectangle with a separate pair of switches per
  entry. [Thinning the rectangle](GeneralDeltaIP/SwitchThin/Results.lean)
  and [choosing two diagonals](GeneralDeltaIP/SwitchBlock/Results.lean)
  force a clique. This bounds the number of [distinguished rows](GeneralDeltaIP/SwitchInterior/Results.lean)
  and gives a [low-rank correction](GeneralDeltaIP/SwitchSparse/Results.lean)
  to row weight at most one.
* [Boundary partitions](GeneralDeltaChallenges/SwitchBorder.lean) retain
  a mobile interior and release two adjacent vertices per pair of
  exterior strips. [An invertible choice](GeneralDeltaIP/SwitchColumns/Results.lean)
  lets us exchange readings for strip steps. Each pair now reads two
  independent forms and their sum. [Counting these triangles](GeneralDeltaIP/SwitchTransversal/Results.lean)
  gives [the boundary bound](GeneralDeltaIP/SwitchBoundary/Results.lean).
* [Localization](GeneralDeltaIP/SwitchReady/Results.lean) thus follows
  from a purely geometric condition [Ready](GeneralDeltaChallenges/SwitchReady.lean).
  Large separated lists must admit a mobile interior sublist or the
  paired boundary construction. No bound on subdivision lengths enters
  the reduction.

## Interior routing on the subdivided wall

* [Coarsening a rectangular array](GeneralDeltaIP/TrackMesh/Results.lean)
  uses one interval partition per row. Intervals with the same index
  in adjacent rows have to overlap. On the elementary wall
  [bands of width eight](GeneralDeltaIP/TrackWallMesh/Results.lean)
  leave two consecutive columns of overlap, so one vertical link
  survives the parity test.
* [Local offsets](GeneralDeltaIP/TrackTents/Results.lean) put each mark
  at a boundary between consecutive columns. [Independent step choices](GeneralDeltaIP/TrackChoices/Results.lean)
  transfer this operation through arbitrary subdivisions, including a
  switch at an internal vertex. [Separating the heights](GeneralDeltaIP/TrackHeights/Results.lean)
  gives each marked pair of positions a row of its own.
* [Steering](GeneralDeltaIP/TrackSteer/Results.lean) moves an interval
  boundary to a prescribed column at each selected row. Odd columns
  above a common row form the branches. [The routing theorem](GeneralDeltaIP/TrackMobile/Results.lean)
  permits every assignment of deep separated marks to a bounded number
  of branches. It can also keep any prescribed outer margin at ground
  by increasing the required depth and separation.
* [Contracting a grounded region](GeneralDeltaIP/TrackDrop/Results.lean)
  preserves this mobility. A [paired strip partition](GeneralDeltaIP/TrackBorder/Results.lean)
  can therefore be analyzed separately from the routing in the interior.

## Localization on the whole wall

* Select [pairs in order](GeneralDeltaIP/PerimeterOrder/Results.lean)
  along one side. Leave a gap between different pairs. In each pair,
  put the two strips side by side and split each end row once. The
  first vertex on an outer column fixes the [direction of attachment](GeneralDeltaIP/PerimeterAttach/Results.lean)
  when the vertical edges alternate. A marked position can switch
  independently and all [required contacts](GeneralDeltaIP/PerimeterFill/Results.lean)
  persist. [Path cuts](GeneralDeltaIP/TrackLiftPaint/Results.lean) carry
  this partition to actual subdivision vertices.
* The [geometric alternative](GeneralDeltaIP/PerimeterReady/Results.lean)
  now holds on every sufficiently large wall with no assumptions on
  the space of readings. Large separated sets contain many deep marks
  or enough shallow marks on a single side. [Periodic colors](GeneralDeltaIP/PerimeterMetric/Results.lean)
  and a bounded number of [corner exceptions](GeneralDeltaIP/PerimeterCorner/Results.lean)
  suffice.
* The [first localization theorem](GeneralDeltaIP/PerimeterLocal/Results.lean)
  gives the bounded edit, physical summands, bounded exceptional set
  and the diameter test for an exact binary projection. It also applies
  after completing arbitrary wall labels. [The source window](GeneralDeltaChallenges/PerimeterWindow.lean)
  uses the half-integral center without rounding. The larger middle
  in the Lean statement contains that window. The theorem still
  permits arbitrary activity on paths owned by exceptional sites.

## From exceptional paths to a regular square

* [Complete the binary projection](GeneralDeltaIP/RationalWallInput/Results.lean)
  using the cap bound on rank loss. Pack disjoint cliques in one large
  clique to transfer the exclusion through this edit. This proves the
  first locality conclusion when the initial projection is exact over
  the rationals, with the step labels oriented along each path.
* [Test one path](GeneralDeltaChallenges/PortCutWall.lean) against one
  coordinate per site from the middle half of a square. Both ends of
  the path must be outside the full square. The test uses a common
  basis after physical pins. [Unions](GeneralDeltaIP/PortCutUnion/Results.lean)
  add the bounds for the branch vertex and at most two outgoing paths
  per exceptional site. A [single cut](GeneralDeltaIP/PortCutSelect/Results.lean)
  suffices after setting aside a bounded number of sites inside.
* [Clear two rectangles](GeneralDeltaIP/PortCutErase/Results.lean)
  in a physical pivot chart. Record the side as one additional bit of
  the partition. Correct parity at the branch vertex in column two of
  row one. The [diameter bound](GeneralDeltaIP/PortCutLocal/Results.lean)
  now counts all other coordinates, including all internal vertices
  owned by that site.
* Place [a row of smaller squares](GeneralDeltaIP/PatchworkRow/Results.lean).
  [Ground the exterior](GeneralDeltaIP/PatchworkExterior/Results.lean)
  using intact rows and vertical strips of width four. The
  [projection](GeneralDeltaIP/PatchworkProject/Results.lean) and
  [section](GeneralDeltaIP/PatchworkSection/Results.lean) split on the
  union. By [counting flag layers](GeneralDeltaIP/PatchworkFlags/Results.lean),
  one of these squares has both regular minors on the same labels.
* [Uniform assembly](GeneralDeltaIP/RationalWallLocal/Results.lean)
  works for any family of subdivision lengths satisfying the test.
  Counting proves it for each fixed maximum length. The
  [unrestricted theorem](GeneralDeltaIP/RationalWallFull/Results.lean)
  uses the test below. [Reorienting the steps](GeneralDeltaIP/RationalWallOrient/Results.lean)
  preserves the cap and saturated reduction. [Completing the step labels](GeneralDeltaIP/RationalWallLabelled/Results.lean)
  includes every original coordinate exactly once.

## Testing one path of arbitrary length

1. [Thin the list](GeneralDeltaIP/ExchangeTrial/Results.lean) using the
   physical cut theorem. Periodic colors separate the owners. Shorten
   the tested path to a single link. Its interior disappears. All
   selected marks survive and [retain the routing property](GeneralDeltaIP/ExchangePosition/Results.lean).
2. [Apply the transpose of the gradient](GeneralDeltaIP/ExchangeFlux/Results.lean)
   to the pinned dual equations. This records signed vertex charges
   alongside the physical coefficients. [Pin further physical positions](GeneralDeltaIP/ExchangeTransfer/Results.lean)
   to make the internal charges determine the whole image. At most
   `3*b + 4*Nat.log 2 d` tested marks lose their odd witnesses.
3. [Keep independent steps](GeneralDeltaIP/ExchangeRun/Results.lean)
   of the long path. Consecutive coefficients differ by an internal
   charge, so the number of retained steps exceeds the dimension of
   the image by at most one. They become rational readings of the
   surviving potentials in a minor. Away from the two ends these
   readings sum to zero. An odd witness gives an integer combination
   of their values that is an odd integer.
4. [Remove the direct link](GeneralDeltaIP/DetourWall/Results.lean).
   Pinning the surviving monochromatic differences of a connected
   two-color partition leaves [at most two parameters](GeneralDeltaIP/DetourTwo/Results.lean).
   The cap then gives a finite set of possible readings. Changing
   marks monotonically gives [bounded support per row](GeneralDeltaIP/DetourObserve/Results.lean)
   on the selected list.
5. [Reduce each detected column](GeneralDeltaIP/DetourPoint/Results.lean).
   If its gradient vanishes on reduction, its nonzero reading vector
   belongs to a kernel of bounded dimension. Each such vector can
   occur at only boundedly many selected marks. [Extend the other
   columns](GeneralDeltaIP/DetourWeave/Results.lean) to one even system,
   correcting parity at an unselected vertex. This costs at most the
   logarithm of the cap in distance on the surviving coordinates.
6. [Transfer clique exclusion](GeneralDeltaIP/DetourDeletion/Results.lean)
   through the rational minor, the edit and restoration of the missing
   link. The switch results let us [discard boundedly many marks](GeneralDeltaIP/DetourDouble/Results.lean)
   so each row meets at most one remaining mark. Each nonzero even
   column needs at least two rows. Comparing with the upper bound in
   step 3 [bounds the list](GeneralDeltaIP/ExchangeCount/Results.lean),
   independently of the number of internal vertices.

## From small cuts to perimeter readings

The following results treat the algebraic steps of 7a2123a066145e9f
independently of a particular choice of wall or flat subwall.

1. [QuotientDevice](GeneralDeltaIP/QuotientDevice/Results.lean) uses
   two binary inputs on each block of order at most two. They select
   a coset of the supported section inside the projection. The [list
   construction](GeneralDeltaIP/QuotientList/Results.lean) gives the
   physical space back exactly. A [connected refinement](GeneralDeltaIP/QuotientPieces/Results.lean)
   of the partition from the graphic list theorem makes all nonzero
   readings available, in the polarity chosen by that theorem.
2. [Overlap ranks](GeneralDeltaIP/QuotientRank/Results.lean) agree on
   disjoint unions of pieces in both polarities. On any chosen union
   where the physical pieces have size at most `b`, the [width
   theorem](GeneralDeltaIP/BlockWidthRestrict/Results.lean) bounds
   physical width by `b` plus three times the marked width.
3. A projected rectangle is [shielded by a fringe](GeneralDeltaChallenges/PartialDeviceFringe.lean)
   when words zero on that fringe extend by zero to the full space.
   [Cut orders](GeneralDeltaIP/PartialDeviceSize/Results.lean) for
   subsets of the protected labels are then unchanged. The smaller
   shore bound applies to a piece once its complement is large.
   [Partial compression](GeneralDeltaIP/PartialDeviceFringe/Results.lean)
   acts on whole protected blocks in either polarity. It preserves
   the projection and supported section of their mark union.
4. In a [selected region](GeneralDeltaChallenges/CompassRegion.lean)
   every edge incident with the interior must survive. Grounding deleted
   vertices costs at most their number. [Interior potentials](GeneralDeltaIP/CompassVisible/Results.lean)
   then extend by zero on all exterior readings. [Taking a linear
   lift](GeneralDeltaIP/CompassRead/Results.lean) gives the description
   by translation-invariant perimeter and apex readings together with
   an arbitrary private space.
5. [The route through this interface](GeneralDeltaIP/CompassRoute/Results.lean)
   needs a graph selection theorem `Compass.Draw`, a second compression
   for the same geometry, and short-input pricing. The geometry parameter
   records the graph, the apex, the perimeter and the size requirement.
   No flatness or rural division theorem is assumed by the algebraic
   results. [The selection theorem](#the-first-compression)
   now supplies the geometry of a flat compass.

## From a regular rectangle to a graph with protected pieces

[WallRegion.route](GeneralDeltaIP/WallRegionRoute/Results.lean) separates
the geometric choice on a marked graph from the construction
of that graph. It uses 7a2123a066145e9f and the clique exclusion argument
of 0ff30f94239354cf(5).

* [WallRegion.build](GeneralDeltaIP/WallRegionPanel/Results.lean)
  refines the physical equation space into connected factors before
  choosing the rectangle. The [choice of scale](GeneralDeltaIP/WallRegionMode/Results.lean)
  handles both possibilities for activity at the exceptional vertex.
  The translated rectangle keeps every step of every retained link,
  including links with unbounded subdivision lengths.
* [Shared potentials](GeneralDeltaIP/WallRegionShared/Results.lean)
  agree on the fringe whenever its step readings vanish. [Adding at
  most one dimension](GeneralDeltaIP/FringeRim/Results.lean) then
  protects the interior. [Coverage](GeneralDeltaIP/WallRegionCoverage/Results.lean)
  recovers the minor and the labels needed for partial compression.
* [The four colours of bricks](GeneralDeltaIP/BrickPlace/Results.lean)
  give classes of vertex-disjoint hexagons. [Independent tests](GeneralDeltaIP/BrickBound/Results.lean)
  bound the number of mixed bricks in each class by the cut order.
  [The tangle theorem](GeneralDeltaIP/BrickHeight/Results.lean) uses
  height `20*w+2` and at most `96*w^2` wall paths meeting a small
  shore through order `w`. The bound concerns paths, regardless of
  how many steps they contain.
* [Clique transfer](GeneralDeltaIP/DeviceCliqueLimit/Results.lean)
  applies to both polarities. Select a subclique using at most one
  surviving position per star and [lift its pins and positions](GeneralDeltaIP/DeviceCliqueUndo/Results.lean).
  [Brick.produce](GeneralDeltaIP/BrickSupply/Results.lean) puts the
  clique exclusion together with the protected size and width bounds.
* [Search](GeneralDeltaChallenges/WallRegionRoute.lean) asks for a
  region on the marked graph using only pieces disjoint from the
  fringe. Its geometry must also suffice for [the second compression](GeneralDeltaChallenges/WallSteps.lean).
  The proof allows the selection threshold to depend on the activity
  scale and the requested output size. [The selection for a flat
  compass](GeneralDeltaIP/WallGraphFirst/Results.lean) is proved.

## From a small shore to a piece of bounded diameter

[WallRegion.diameter](GeneralDeltaIP/WallRegionDiameter/Results.lean)
uses the following independent interfaces from 7a2123a066145e9f.

1. [The location map](GeneralDeltaIP/WallRegionLocated/Results.lean)
   puts a step at both original endpoints and a physical label at every
   active site of its part except the ground. [The rank estimate](GeneralDeltaIP/WallRegionRank/Results.lean)
   and [the endpoint pins](GeneralDeltaIP/WallRegionRoots/Results.lean)
   give a [uniform site count](GeneralDeltaIP/WallRegionSites/Results.lean).
   This is an alternative proof described in [DIFFERENCES.md](DIFFERENCES.md).
2. [Primal independence](GeneralDeltaIP/WallRegionPrimal/Results.lean)
   uses disjoint sites. [The dual argument](GeneralDeltaIP/WallRegionAnnulus/Core.lean)
   uses a constant potential on a strip. [The ground condition](GeneralDeltaIP/WallRegionAdmissible/Results.lean)
   and [the cut](GeneralDeltaIP/WallRegionSlice/Results.lean) are separate.
3. [One of the rings is empty](GeneralDeltaIP/WallRegionHole/Results.lean).
   A piece with sites on both sides would contradict [the component
   condition](GeneralDeltaIP/WallRegionSplit/Results.lean). Only the
   starting site must have the required margin inside the panel.

## Connectivity through the first compression

The arguments below continue the proof of 7a2123a066145e9f before any
flat wall is chosen.

* [A protected projection](GeneralDeltaIP/WallRegionStable/Results.lean)
  has the same readings after pinning the exterior. This reduces both
  polarities to one connectivity argument on a smaller wall.
* [Wall steps](GeneralDeltaIP/WallRegionMonochrome/Results.lean) stay
  together in any direct split. [Local tests](GeneralDeltaIP/WallRegionOpposite/Results.lean)
  attach the physical positions. A second factor seeing the ground
  supplies the parity condition locally or on the whole rectangle.
* [Disk and panel connectivity](GeneralDeltaIP/WallRegionDisk/Results.lean)
  and [band connectivity](GeneralDeltaIP/WallRegionBand/Results.lean)
  use the same interface. A larger projection containing the disk
  also inherits a lower bound on its branch width. [The clearance
  estimate](GeneralDeltaIP/WallRegionCentral/Results.lean) controls
  which pieces may meet the fringe.
* [Mark cells](GeneralDeltaIP/WallRegionCells/Results.lean) have live
  coordinates. Each triangle stays on one side of a split. The
  [overlap equalities](GeneralDeltaIP/QuotientRank/Results.lean) transfer
  independence, and [refining by splits](GeneralDeltaIP/WallRegionRefocus/Results.lean)
  gives [a connected union of marks](GeneralDeltaIP/WallRegionJoins/Results.lean)
  containing any prescribed inseparable inner pieces. This transfer
  uses only the linear representations.

## Finding a wall and avoiding the fringe

[WallGraph.viaWall](GeneralDeltaIP/WallGraphWall/Results.lean) now
requires two regions in a graph supplied with a wall. Their geometric
property must suffice for the second compression. The algebraic and
graph arguments preceding that choice are separate.

* [The disk and band supports](GeneralDeltaIP/WallRegionBands/Results.lean)
  have an arbitrary target width and an arbitrary finite number of
  surrounding bands. Each band separates the central marks from the
  peripheral ones when its marks are pinned. [Every actual piece](GeneralDeltaIP/WallRegionEvery/Results.lean)
  has a mark for sufficiently large panels.
* [Connectivity after a vertex deletion](GeneralDeltaIP/WallGraphRobust/Results.lean)
  and [the vertex separator](GeneralDeltaIP/WallGraphCrossing/Results.lean)
  use the full gradient representation. Independent supports share at
  most one vertex. Given a deletion budget of `h`, taking `h*h+1`
  bands ensures some band loses at most one vertex. [The surviving
  support](GeneralDeltaIP/WallGraphBypass/Core.lean) misses one of two
  disjoint regions attached to the disk, which [excludes all peripheral
  edges](GeneralDeltaIP/WallGraphAvoid/Results.lean).
* [Extraction](GeneralDeltaIP/WallGraphExtract/Results.lean) uses the
  binary grid theorem and [connected contraction classes](GeneralDeltaIP/WallGraphModel/Results.lean).
  [Three arms](GeneralDeltaIP/WallGraphFork/Results.lean) suffice at
  each branch point of the elementary wall. Both the vertices and the
  edges of the subdivision embed injectively in the given graph.
  The wall with an odd number of rows `s` has height `s-1` in
  e4f09be066b21de7.

## From dividing subwalls to the first compression

[WallGraph.pairRoute](GeneralDeltaIP/WallGraphDivide/Results.lean) separates
three inputs, [two flat dividing subwalls](GeneralDeltaChallenges/WallGraphDivide.lean),
[the second compression](GeneralDeltaChallenges/WallGraphCompass.lean)
and [pricing from a binary distance promise](GeneralDeltaChallenges/Assembly.lean).
[The first input](GeneralDeltaIP/WallGraphPair/Results.lean) is proved
for ordinary graphs independently of the distance estimate and algorithm.

* [Translating a rectangle](GeneralDeltaIP/WallGraphTranslate/Results.lean)
  preserves every selected step, including the subdivisions. An edge
  of the large wall at an interior vertex cannot leave the rectangle.
  [The interior](GeneralDeltaIP/WallGraphCore/Results.lean) stays
  connected when the perimeter is removed.
* [The compass](GeneralDeltaIP/WallGraphGround/Results.lean) consists of
  the perimeter and the surviving component containing the interior.
  [Division](GeneralDeltaIP/WallGraphConfine/Results.lean) keeps every
  other vertex of the original wall out of this component. Thus
  [the two compasses](GeneralDeltaIP/WallGraphSeparate/Results.lean)
  are disjoint even in the presence of edges off the large wall.
* [Adding an apex](GeneralDeltaIP/WallGraphSpokes/Results.lean)
  identifies the deleted ends of incident edges. Away from that
  vertex the induced graph is unchanged. [Relabelling](GeneralDeltaIP/WallGraphCopyCompass/Results.lean)
  preserves the corners, perimeter and absence of a cross.
  [WallGraph.compassRoute](GeneralDeltaIP/WallGraphCompass/Results.lean)
  also accepts the two regions directly.

## A rectangle with only short bridges

[WallGraph.quiet](GeneralDeltaIP/WallGraphQuiet/Results.lean) proves the
locality needed at the start of the tile argument in 41707c2dbea0f68b.
For each excluded clique size the deletion budget and locality radius
are fixed before choosing the size of the rectangle. The result holds
for all sufficiently large supplied walls.

1. [Moving wall marks](GeneralDeltaIP/WallGraphChannel/Results.lean)
   allows prescribed groups of mutually distant deep vertices to be
   connected disjointly. With [one path per ordered pair](GeneralDeltaIP/WallGraphSpans/Results.lean)
   this gives a clique. Hence a [maximal family](GeneralDeltaIP/WallGraphReserve/Results.lean)
   of such paths has bounded size.
2. Choose a [large translated wall](GeneralDeltaIP/WallGraphFrame/Results.lean)
   away from all the path ends. The [exterior](GeneralDeltaIP/WallGraphExterior/Results.lean)
   consists of its surrounding frame and those paths. It has a
   connected support with degree bounded in terms of the excluded
   clique.
3. [Apply Menger](GeneralDeltaIP/WallGraphBlock/Results.lean) from
   separated blocks in the translated wall to that exterior. Disjoint
   arms from all blocks would allow [pairing their exterior ends](GeneralDeltaIP/WallGraphMatch/Results.lean)
   and producing [a second clique model](GeneralDeltaIP/WallGraphEscape/Results.lean).
   Instead a bounded cut protects one entire block.
4. [Any long bridge](GeneralDeltaIP/WallGraphSeal/Results.lean) from
   that block would avoid the exterior and enlarge the maximal
   family. This bounds both coordinates of the other attachment
   relative to the first.

## The first compression

[WallGraph.firstStep](GeneralDeltaIP/WallGraphFirst/Results.lean)
gives the first of the two compressions required by the distance
argument. The proof also provides the [subsequence formulation](GeneralDeltaChallenges/WallSequence.lean).
For a single fixed budget, arbitrarily late trials supply arbitrarily
high uncrossed compasses.

* Inside the protected patch [test two arrays of subwalls](GeneralDeltaIP/WallGraphArrays/Results.lean).
  Short bridges ensure that [different tests cannot attach to the
  same off-wall component](GeneralDeltaIP/WallGraphVents/Results.lean).
* If a bridge escapes the test, either [one row or a pair of columns](GeneralDeltaIP/WallGraphStraight/Results.lean)
  separates the ends, or [a turn at an omitted corner](GeneralDeltaIP/WallGraphTurned/Results.lean)
  does. [Lifting the separation](GeneralDeltaIP/WallGraphCarry/Results.lean)
  gives two disjoint connected sets reaching opposite sides. If a
  dividing test has a cross, [extend it](GeneralDeltaIP/WallGraphCrossed/Results.lean)
  through the four corner sites.
* [Connecting the tiles](GeneralDeltaIP/WallGraphArray/Results.lean)
  from an entire bad array would give [a clique minor](GeneralDeltaIP/WallGraphChain/Results.lean).
  Consequently [a good test in each array](GeneralDeltaIP/WallGraphSelect/Find.lean)
  gives the two disjoint dividing subwalls. This proves
  [the selection theorem](GeneralDeltaIP/WallGraphPair/Results.lean).
* [The resulting display](GeneralDeltaChallenges/WallGraphFirst.lean)
  has free graph potentials and additional readings confined to the
  perimeter and the apex. The proof of `toDistance` reduces the whole
  binary distance estimate to the second compression. The proof of
  `firstRoute` adds [short pricing](GeneralDeltaChallenges/Assembly.lean)
  to recover the stated algorithm.

## Repairing an even relation

This part of the second compression works for any finite binary relation.
A section can set any physical or marked positions to zero. A witness
has three disjoint sets of marks, each of which determines its words.
[Pair generation](GeneralDeltaChallenges/Relations.lean) asks for
generation in weight at most two after every choice of physical pins.

1. [Minimize pins on one side](GeneralDeltaIP/RepairPins/Results.lean).
   A released pin is exceptional if its word cannot be matched by a
   witness word off the three bases. [Repinning on the other side](GeneralDeltaIP/RepairVotes/Results.lean)
   gives two agreeing predictions at each exterior coordinate.
   [Counting readings](GeneralDeltaIP/RepairRank/Results.lean) then
   bounds the rank of the resulting mark image when exterior positions
   determine the full word.
2. A [long elementary word](GeneralDeltaIP/RepairLong/Results.lean)
   gives two thresholds with the same maximum witness rank.
   A [linear lift](GeneralDeltaIP/RepairLift/Results.lean) makes
   every projected elementary word short. [Recombination](GeneralDeltaIP/RepairRecover/Results.lean)
   gives a contradiction if discarding the kernel reduces the witness
   bound by less than its dimension.
3. A [large clean section](GeneralDeltaIP/RepairFind/Results.lean)
   gives disjoint blocks with two marks each. [Two predictions](GeneralDeltaIP/RepairPredict/Results.lean)
   first produce duplicate readings of identity coordinates and then
   control the physical columns. [Opening a block](GeneralDeltaIP/RepairBlocks/Results.lean)
   decreases the witness bound at cost one.
4. [Repeat either reduction](GeneralDeltaIP/RepairFinish/Results.lean).
   Once both stop, the number of active marks on a maximum clean
   section is bounded. The earlier [enlargement theorem](GeneralDeltaIP/GroupOpen/Enlarge.lean)
   and the [even subspace](GeneralDeltaIP/RepairEven/Results.lean)
   complete the repair.

## From tables to a join at the interface

1. [Pin tests and output tables](GeneralDeltaIP/RepairUniform/Results.lean)
   give a witness bound of `3k` if every table of a display can be
   corrected to weight at most two per row at rank cost `k`. Conversely
   the [matrix statement](GeneralDeltaChallenges/RepairMatrix.lean)
   and [proof](GeneralDeltaIP/RepairMatrix/Results.lean) give a correction
   of rank at most `4t` for a witness bound `t`. The correction space
   can depend on the basis.
2. [Clear the vertical subspace](GeneralDeltaIP/RepairVertical/Results.lean)
   to recover a graph. The [display theorem](GeneralDeltaIP/RepairDisplay/Results.lean)
   bounds the distances of the graphs, domains and kernels, as well as
   the rank of the change to the linear map.
3. [Match the two shores](GeneralDeltaIP/RepairJoin/Results.lean) by
   equating their marks. A [common linear map](GeneralDeltaIP/RepairCollapse/Results.lean)
   removes the ambiguity coming from mark vectors at physical zero.
   Thus both readings are functions of the physical words on their
   shores. The two repair costs add.
4. [Duality](GeneralDeltaIP/RepairDual/Results.lean) switches the test
   to the vertex coefficients in the perpendicular space. [Pointwise
   multiplication](GeneralDeltaIP/RepairProduct/Results.lean) characterizes
   pair generation on this side. The [edge calculation](GeneralDeltaIP/RepairEdge/Results.lean)
   works for arbitrary finite graphs. For the primal space use [cyclic
   differences](GeneralDeltaIP/RepairDisk/Results.lean) when the ordered
   contacts have no disjoint connections between alternating pairs.
5. [The route to the main theorem](GeneralDeltaIP/RepairRoute/Results.lean)
   needs [an interface of bounded witness rank](GeneralDeltaChallenges/RepairRoute.lean)
   and short binary pricing. Finding this interface includes the geometric
   part of the second compression and the uniform exterior estimates.
   [The location theorem](GeneralDeltaIP/Comparison/Results.lean) is proved.

## A single choice of boundary for all bases

1. [Sparse editing](GeneralDeltaChallenges/InterpolationLocal.lean)
   asks whether one subspace of rank at most `k` corrects every selected
   row to weight at most two. A [bounded submatrix](GeneralDeltaIP/InterpolationWitness/Results.lean)
   detects failure. The row proof tests a bounded set of initial
   correction tuples and explores a tree of possible changes. On the
   selected rows it suffices to retain a bounded number of columns of
   each type.
2. Fix a starting basis. At a closest failure a single pivot back
   [gives a correction with one extra dimension](GeneralDeltaIP/InterpolationMove/Results.lean).
   If the changed rows have large rank, [choose many rows](GeneralDeltaIP/InterpolationPrepare/Results.lean)
   with disjoint errors away from the forbidden submatrix.
   [Undo one or two pivots](GeneralDeltaIP/InterpolationUndo/Results.lean)
   and [fold coordinates](GeneralDeltaIP/InterpolationSave/Results.lean)
   to transfer a correction back to that submatrix. This contradiction
   [bounds the rank of the difference](GeneralDeltaIP/InterpolationMinimal/Results.lean).
3. A linear map whose kernel has dimension at most one loses at most one
   rank in the difference. [Uniform interpolation](GeneralDeltaIP/InterpolationUniform/Results.lean)
   now gives sparse differences on every basis or laminar rows on every
   basis. The input can choose between them separately at each basis.
4. The [coordinate representation](GeneralDeltaIP/InterpolationCoordinates/Results.lean)
   works for a free, translation invariant boundary system.
   Its [vertex tables](GeneralDeltaIP/InterpolationChart/Results.lean)
   are tested in the equation space. The [gap words](GeneralDeltaIP/InterpolationGap/Results.lean)
   are characterized by parity constraints after each set of pins.
   [Laminar parity constraints](GeneralDeltaIP/InterpolationProduct/Results.lean)
   give a span of pairs.
5. [The repair and join](GeneralDeltaIP/InterpolationCyclic/Results.lean)
   use a bound depending only on the original editing cost. This
   proves the forward rank criterion and the disk implication. The
   criterion alone does not produce the required wide cut or prove
   the basis alternatives for an arbitrary exterior.

## Laminar exclusion and sampling

1. [The obstruction](GeneralDeltaChallenges/LaminarForbidden.lean)
   has two rows and three columns per block. The difference of the
   diagonal and upper blocks consists of all three nonzero columns.
   [Ramsey selection](GeneralDeltaIP/LaminarRamsey/Results.lean)
   finds such a list in a long sequence of incompatible samples.
   The [first refinement](GeneralDeltaIP/LaminarPartition/Results.lean)
   therefore partitions the columns into boundedly many compatible parts.
   Compatibility means that no row pair realizes all four bit pairs.
2. To merge two parts, [sample the active parts](GeneralDeltaIP/LaminarSample/Results.lean)
   when a set of at most four rows admits no compatible complements.
   [Further refinement](GeneralDeltaIP/LaminarRun/Results.lean)
   ends with local compatibility. [Three shared splits](GeneralDeltaIP/LaminarJoint/Results.lean)
   determine relative complements on two linked parts.
   [The incident groups lemma](GeneralDeltaIP/LaminarIncident/Results.lean)
   and [bounded tests](GeneralDeltaIP/LaminarTests/Results.lean) divide
   the columns into regions. Each row [needs just one region](GeneralDeltaIP/LaminarMerge/Results.lean).
3. [A finite induction](GeneralDeltaIP/LaminarCollapse/Basic.lean)
   gives the budget for all merges. [The matrix theorem](GeneralDeltaIP/LaminarCollapse/Results.lean)
   bounds the rank distance to laminarity under exclusion at all edit
   ranks up to that budget.
4. [A triangular system](GeneralDeltaIP/LaminarStair/Results.lean)
   yields three disjoint detecting lists of unbounded rank from long
   obstructions. This gives [the converse estimates](GeneralDeltaIP/LaminarConverse/Results.lean)
   for both boundary repairs on every basis.
5. [Sampling](GeneralDeltaIP/CyclicSample/Results.lean) keeps the endpoints
   witnessing sparse cost together with all positions of the ordered
   triples witnessing laminar cost. The sample size can be any sufficiently
   large integer, and the successful alternative can depend on the sample.

## Transport and traversals

1. [Matching](GeneralDeltaIP/TransportDual/Results.lean) commutes with
   taking annihilators. [Pair generation](GeneralDeltaIP/TransportPairs/Results.lean)
   and parity survive matching and forgetting the common boundary.
   Vertex repairs therefore pass through arbitrary finite graphs,
   and [physical minors](GeneralDeltaIP/TransportMinor/Results.lean)
   preserve both kinds of repair.
2. [The two cap equations](GeneralDeltaIP/TransportCaps/Results.lean)
   account for the independent boundary constants on the dual side.
   [A finite incidence criterion](GeneralDeltaIP/TransportSphere/Results.lean)
   proves graph duality from parity and a count. These data suffice
   for [annular transfer](GeneralDeltaIP/TransportAnnulus/Results.lean).
3. [Two consecutive cuts](GeneralDeltaIP/TraversalCuts/Results.lean)
   admit a common set of exceptional vertices. A component of one
   color must meet every level avoiding the exceptions. Following
   this component through a linear layout proves the
   [width lower bound](GeneralDeltaIP/TraversalWidth/Results.lean)
   for disjoint connected sets traversing disjoint connected levels.

## Bounded exterior experiments

1. [The complementary pins](GeneralDeltaIP/ExteriorObserve/Results.lean)
   recover the table of unit preimages on a basis. Rows can be
   selected or repeated. [Substituting inputs](GeneralDeltaIP/ExteriorVertex/Results.lean)
   adds their coefficients, which preserves vertex repairs.
2. [The cyclic grouping](GeneralDeltaIP/ExteriorGroup/Results.lean)
   identifies vertices separated by omitted gaps. [Integration](GeneralDeltaIP/ExteriorPin/Basic.lean)
   gives exactly the same relation as pinning all omitted gaps.
   [Rank estimates](GeneralDeltaIP/ExteriorCost/Results.lean)
   convert either repair of an observed table to a cost bound.
3. [Sampling at an apex](GeneralDeltaIP/ExteriorApex/Results.lean)
   and [on a disk](GeneralDeltaIP/ExteriorSample/Results.lean) bounds
   the number of inputs and observations needed. Thus
   [level tests](GeneralDeltaIP/ExteriorLevels/Results.lean) force
   a vertex repair, and [disk tests](GeneralDeltaIP/ExteriorDisk/Results.lean)
   force at least one of the two repairs.
4. [The search statement](GeneralDeltaChallenges/ExteriorRoute.lean)
   asks for an error bound depending only on the flag bound.
   For each chosen experiment size and desired width, find a wide
   cut with this bound on the experiments. [The reduction](GeneralDeltaIP/ExteriorRoute/Results.lean)
   selects a sufficient size after fixing the error bound. [The location
   theorem](GeneralDeltaIP/Comparison/Results.lean) supplies the cut.

## Strip clearing and linked separators

1. [Minimize the labels left in the strip](GeneralDeltaIP/StripClear/Basic.lean)
   among all pin sets that preserve the terminal response. The resulting
   projected space has a uniquely realized minor. The width bound for
   such a minor is [proved here](GeneralDeltaIP/UniqueWidth/Results.lean).
2. [The application to observations](GeneralDeltaIP/StripObserve/Results.lean)
   counts the inputs and selected observations as terminals. Given the
   width bound, the new pins keep the observation relation unchanged.
3. [The separator proof](GeneralDeltaIP/LinkageBarrier/Results.lean)
   uses directed Menger from the earlier projects. A tight packing
   [splits into disjoint connections on both sides](GeneralDeltaIP/LinkageHalves/Results.lean).
   This gives a separator of size at most width plus one when enough
   disjoint connected layers separate the endpoints.
4. [The combined step](GeneralDeltaIP/LinkagePrepare/Results.lean)
   applies simultaneously to every graph read on distinct surviving
   labels. Establishing that a suitable graph is visible and linking
   its separator to the test grid are separate geometric steps.

## Bordered charts

1. [Extend the unique pin set](GeneralDeltaIP/BorderFrame/Results.lean)
   to a basis using only terminals. [The chart](GeneralDeltaChallenges/BorderChart.lean)
   has one border for reading terminal coordinates and one for
   coefficients of terminal basis vectors.
2. [A square with zero response](GeneralDeltaIP/BorderEnter/Results.lean)
   would allow a change in the pin set while keeping the labelled
   terminal minor. [Restoring the terminals](GeneralDeltaIP/BorderRestore/Results.lean)
   increases linear width by at most twice the terminal count.
   This [reduces the unique minor theorem](GeneralDeltaIP/BorderPivot/Results.lean)
   to the width bound for normalized charts.
3. [The diagonal estimate](GeneralDeltaIP/BorderDiagonal/Results.lean)
   implies a bound on disjoint diagonal blocks and nested supports
   within each pair of fixed border classes.
4. In a repeated pattern, an alternating directed cycle would
   [yield a permutation](GeneralDeltaIP/BorderFind/Results.lean).
   [Two periods](GeneralDeltaIP/BorderOrbit/Results.lean) force a
   square with zero response. This proves the [acyclicity theorem](GeneralDeltaIP/BorderArcs/Results.lean).

## Comparing two threshold orders

1. [Neighborhood weights](GeneralDeltaIP/PiercingLight/Results.lean)
   and [a rational cover](GeneralDeltaIP/PiercingPrices/Results.lean)
   give [a hitting set](GeneralDeltaIP/PiercingTwo/Results.lean)
   for a family of pairs of intervals on two finite orders.
2. [Ramsey selection](GeneralDeltaIP/TrackRamsey/Results.lean)
   gives repetitions of the same three blocks and borders. Opposite
   switches on two coordinates would yield a [directed square](GeneralDeltaIP/TrackSquare/Results.lean).
3. [The cuts theorem](GeneralDeltaIP/TrackAlign/Results.lean)
   therefore splits any two threshold orders at boundedly many values
   so that strict comparisons agree or reverse within each cell.
   It permits each row to have its own initial bit on each axis.

## Ordering tracks and cutting returns

1. [Align the support counts](GeneralDeltaIP/TrackLists/Results.lean)
   within a row class, then [assign positions](GeneralDeltaIP/TrackPlan/Results.lean)
   so each column has at most one switch on a list. The transposed
   argument gives [compatible contact orders](GeneralDeltaIP/TrackAgreement/Results.lean)
   on a bounded refinement.
2. A [family of returns](GeneralDeltaChallenges/PacketFamily.lean)
   has separated ends and disjoint intermediate spans. We allow a column
   to recur within one return. Different returns use disjoint columns.
3. [Transport the order](GeneralDeltaIP/PacketPosition/Results.lean)
   by discarding two extreme arrivals at each intermediate list.
   [Selecting distinct returns](GeneralDeltaIP/PacketSelect/Results.lean)
   gives a directed cycle if too many packets have separated hulls.
4. [Hit the hulls](GeneralDeltaIP/PacketBarrier/Results.lean) for each
   itinerary. Projecting a new return to the previous stage either
   [shortens it](GeneralDeltaIP/PacketCollapse/Results.lean) or preserves
   the simple itinerary. Thus [successive cuts](GeneralDeltaIP/PacketStages/Results.lean)
   bound all families up to a prescribed length. The number of resulting
   lists can depend on that length and the border bound.

## Extracting repeated jump paths

[Jump.extraction](GeneralDeltaIP/JumpExtraction/Results.lean)
proves the quantitative form of `722de37c2fa318e7`. For any fixed
border size, path length and copy count, linear width above some
threshold gives disjoint copies of the path with common borders
and the same upper, diagonal and lower blocks.

1. [Restrict a shortest path](GeneralDeltaIP/JumpDistance/Shortest.lean)
   in the jump graph of a homogeneous family. A shorter path would
   [restore a forbidden short family](GeneralDeltaIP/JumpShortcut/Results.lean)
   on every third sample. Excluding a given jump path therefore
   bounds disjoint returns for every fixed length.
2. [Remove the track at the ends](GeneralDeltaIP/TrackNetRemove/Results.lean)
   of a collection of disjoint paths. Preserve the two end positions
   in each disjoint region. The interior component provides a
   [simple itinerary](GeneralDeltaIP/TrackNetRoute/Results.lean).
3. [Induct on active tracks](GeneralDeltaIP/TrackNetSubsets/Results.lean).
   Overlapping intermediate spans would give too many connections
   across a smaller track collection. Disjoint spans give parallel returns.
4. [Nested minimum separators](GeneralDeltaIP/TrackNetLadders/Results.lean)
   bound the vertex cover at each cut of a [layout](GeneralDeltaIP/TrackNetOrder/Results.lean).
   [Counting row patterns](GeneralDeltaIP/TrackNetRecord/Results.lean)
   transfers this bound to linear width, completing the contrapositive.

## Timed tables and endpoint routing

[Timed.fromPaths](GeneralDeltaIP/TimedPaths/Results.lean) reduces
the bordered width bound to [Timed.PathBound](GeneralDeltaChallenges/TimedData.lean).
A row occurrence before a column reads the base entry. A later row
reads the base plus the incidence bit.

1. [Separate equal times](GeneralDeltaIP/TimedBand/Basic.lean),
   [pad borders](GeneralDeltaIP/TimedPadding/Results.lean) and pick one
   band with arbitrarily many valid copies.
2. Treat increments and horizontal tests as a [schedule](GeneralDeltaChallenges/SignalSchedule.lean).
   A nonempty uniquely determined schedule with silent output would
   [contradict admissibility](GeneralDeltaIP/SignalForbidden/Results.lean).
3. [Copy across a link](GeneralDeltaIP/SignalCopy/Results.lean) and
   [pack retained labels in order](GeneralDeltaIP/SignalRoute/Results.lean).
   [Add checks on adjacent terminals](GeneralDeltaIP/SignalGuard/Results.lean)
   on both sides. This proves [the routing exclusion](GeneralDeltaIP/SignalRouting/Results.lean)
   used for compressing matched paths.

## Compressing matched paths

[Mates.endpointBound](GeneralDeltaIP/MatesEndpoint/Results.lean)
bounds the length at fixed border types given a matching with bounded
adjacency and discrepancy errors. The [matching statement](GeneralDeltaChallenges/MatesBase.lean)
uses the number of discrepancy vectors.

1. [Split the order at broken adjacencies](GeneralDeltaIP/MatesBlocks/Results.lean).
   [Use Higman's lemma](GeneralDeltaIP/MatesWords/Results.lean) on the
   first label of each pair and [recover the full order](GeneralDeltaIP/MatesExtend/Results.lean).
2. [Encode the terminal values](GeneralDeltaIP/MatesEncode/Results.lean).
   The alphabet includes representatives for possible discrepancy
   and output values. The remaining variables satisfy homogeneous
   equations of [bounded dual dimension](GeneralDeltaIP/MatesDefect/Results.lean).
3. [Select two synchronized paths](GeneralDeltaIP/MatesBookWords/Results.lean).
   A [prefix sum calculation](GeneralDeltaIP/MatesSum/Results.lean)
   cancels the contribution of each omitted run in all the equations.
   This gives [restriction](GeneralDeltaIP/MatesTransport/Results.lean)
   and [extension](GeneralDeltaIP/MatesLiftValues/Results.lean).
4. [Route through the smaller system](GeneralDeltaIP/MatesCompress/Results.lean).
   Both the zero output and uniqueness tests hold, so the target
   cannot be strictly longer.

## From readings to matched paths

[PairDual.matched](GeneralDeltaIP/PairDualUniform/Results.lean)
uses the two readings at each site in the matching outcome of
`49c1bc207c5416ff`. It bounds the number of distinct paired
reading differences instead of their binary rank. Either quantity
is bounded when the other one is.

[Integrate the base rows](GeneralDeltaIP/PairDualOrth/Results.lean)
to obtain a family orthogonal to the terminal values. Matched
differences on that family require only [one more bit](GeneralDeltaIP/PairDualRows/Results.lean)
than the reading differences. [Self-duality of pair equalities](GeneralDeltaIP/PairDualSelf/Results.lean)
and a [dimension count](GeneralDeltaIP/PairDualCount/Results.lean)
bound the image of the discrepancy map on terminal values.
[Padding both borders](GeneralDeltaIP/PairDualPad/Results.lean)
makes the resulting bound uniform in their sizes.

## Sampling the two readings

[Segments.layouts](GeneralDeltaIP/SegmentsLayout/Results.lean)
puts the two readings of every site in a single segment of a track.
The number of tracks depends only on the border dimensions.

1. [Extract a series](GeneralDeltaIP/SampleRealize/Results.lean)
   from arbitrarily long finite lists. Each finite set of its observations
   can still be [realized simultaneously](GeneralDeltaIP/SampleLists/Results.lean).
   A moving position on a path is far from the ends and from the
   positions in other samples.
2. [Record the diagonal and cross readings](GeneralDeltaIP/CrossExtract/Results.lean).
   [Finite lists](GeneralDeltaIP/CrossConsistent/Results.lean)
   give arbitrarily many copies of each finite restriction. Therefore
   [the cross data are admissible](GeneralDeltaIP/CrossPattern/Results.lean)
   and the internal readings obey an order.
3. [Lift a directed walk to timed occurrences](GeneralDeltaIP/CrossReturn/Results.lean).
   A fixed comparison cannot admit a return walk. This makes each
   spatial line [an induced line in the cross data](GeneralDeltaIP/CrossLine/Results.lean).
4. [The local contact tests](#testing-contacts-on-an-induced-line),
   [singleton exclusion](GeneralDeltaIP/AlignmentSingleton/Results.lean)
   and [substitution](GeneralDeltaIP/AlignmentTwins/Basic.lean) give equal
   jump rows for aligned positions, with alignment passing to neighbors.
5. [Collect all moving positions](GeneralDeltaIP/RolesLines/Results.lean).
   Under the same local tests, [consecutive aligned lines](GeneralDeltaIP/RolesSides/Results.lean)
   remain consecutive at the neighboring sites and their facing readings
   have cancelling jumps. The next argument selects these partners
   in each finite path.

## Selecting the finite matching

[Preference.widthRoute](GeneralDeltaIP/PreferenceRoute/Results.lean)
reduces the width theorem for a unique minor to
[the two contact tests](GeneralDeltaChallenges/AlignmentLocal.lean).

1. [Orient the tracks](GeneralDeltaIP/OrientedRun/Results.lean).
   An incidence changes between the two readings of a site. The
   [entry reading](GeneralDeltaIP/OrientedSite/Results.lean) is therefore
   the one facing earlier samples in the chosen direction.
2. [Locate the next segment](GeneralDeltaIP/OrientedGap/Results.lean).
   A [change across the gap](GeneralDeltaIP/OrientedTest/Results.lean)
   occurs at a moving link exactly when its line intervenes and the
   cross jump is present.
3. [Select a finite partner](GeneralDeltaChallenges/PreferenceChoice.lean).
   Include the second endpoint as a candidate. Every other candidate
   must see changes at both incident links. [Compare them](GeneralDeltaIP/PreferenceTurn/Results.lean)
   using the starting value of a switch. A failure of minimality
   would be witnessed on at most three candidates and would
   [persist on the sampled lines](GeneralDeltaIP/PreferenceFirst/Results.lean).
4. [Complete reciprocal choices](GeneralDeltaIP/PartnersRepair/Results.lean)
   to a matching. Many broken adjacencies or many distinct differences
   would give [moving witnesses](GeneralDeltaIP/PartnersMark/Results.lean)
   contradicting the adjacency or cancellation theorems. This gives
   [uniform bounds](GeneralDeltaIP/PartnersBound/Results.lean).

## Testing contacts on an induced line

[The four width and matching conclusions](GeneralDeltaIP/UniqueWidth/Results.lean)
combine the two local tests with the preceding reductions.

1. [Select independent endpoint forms](GeneralDeltaIP/AnchorsBasis/Results.lean).
   Classify them by their values at zero totals. [Sparsify](GeneralDeltaIP/AnchorsSparse/Results.lean)
   while keeping the through tests and the output map unchanged on
   class assignments. [The endpoint equations](GeneralDeltaIP/AnchorsEnd/Results.lean)
   determine the homogeneous totals and provide a response with zero
   output for each external parameter.
2. [Merge neighbors](GeneralDeltaIP/WiringMerge/Results.lean) within
   the large class until only a bounded number of labels remain.
   [Move signals to arbitrary sites](GeneralDeltaIP/WiringPermute/Results.lean)
   given an exchange, then [impose the other equalities](GeneralDeltaIP/WiringSmall/Results.lean).
3. [Implement the wiring](GeneralDeltaIP/ConsoleKit/Results.lean)
   with scheduled increments in both directions. The terminal test
   [forces the extra totals to vanish](GeneralDeltaIP/ConsoleConflict/Results.lean).
   Once there is room for the other signals [an exchange is impossible](GeneralDeltaIP/ConsoleSwap/Results.lean).
4. [Reusing one column](GeneralDeltaIP/ExchangeMoves/Results.lean)
   gives such an exchange for three consecutive contacts or for
   suitably separated contacts. This proves [the contact bound](GeneralDeltaIP/ExchangeFinite/Results.lean).
5. [Use one extra row](GeneralDeltaIP/TransferLine/Results.lean).
   A missing flanking contact permits [a choice of sites](GeneralDeltaIP/TransferOrient/Results.lean)
   on which [the link and singleton readings](GeneralDeltaIP/TransferImplement/Results.lean)
   realize [a common exchange sequence](GeneralDeltaIP/TransferSteps/Results.lean).
   The resulting contradiction proves [the singleton test](GeneralDeltaIP/TransferSwitch/Results.lean).

## Reading the square grid

[The perimeter and spoke statements](GeneralDeltaChallenges/SquareTest.lean)
use the grid with one more vertex per side than unit edges. The two
bounds depend only on flag nonregularity.

1. [Pinning and reading](GeneralDeltaIP/ReadoutMinor/Basic.lean)
   permit repeated labels. [The cycle](GeneralDeltaIP/ReadoutCycle/Results.lean)
   and [the two](GeneralDeltaIP/ReadoutMiddle/Results.lean)
   [ladder orders](GeneralDeltaIP/ReadoutOuter/Results.lean)
   expose the same seven readings as the clique obstruction.
   [Counting the diagonal groups](GeneralDeltaIP/ReadoutMinor/Results.lean)
   bounds how often these tests can occur.
2. [Lift the transposed table](GeneralDeltaIP/SquareTestDual/Results.lean)
   onto [the smaller face grid](GeneralDeltaIP/SquareTestFaces/Results.lean).
   [Rank edits and laminar exclusion](GeneralDeltaIP/SquareTestConflict/Basic.lean)
   reduce the perimeter bound to [one simultaneous configuration test](GeneralDeltaChallenges/SquareTestRank.lean).
3. [Ground the first spoke](GeneralDeltaIP/SquareTestGround/Results.lean).
   All top prefixes occur. [The correction argument](GeneralDeltaIP/PrefixBound/Results.lean)
   gives few changes in the laminar case, which proves
   [the spoke bound given the perimeter alternative](GeneralDeltaIP/SquareTestRoute/Results.lean).

## Excluding simultaneous configurations on the perimeter

1. [Pair minority and majority entries](GeneralDeltaIP/RecordsMajority/Results.lean)
   and [grow a second sample](GeneralDeltaIP/RecordsSample/Results.lean)
   avoiding the first. [Thin both lists](GeneralDeltaIP/RecordsSelect/Results.lean)
   for fixed comparisons and readings. [Order the tracks](GeneralDeltaIP/RailsOrder/Results.lean)
   and [center the two lists](GeneralDeltaIP/RailsCenter/Results.lean).
2. [Local plans](GeneralDeltaChallenges/RailPlan.lean) specify retained
   marks, unused marks, equality constraints and a map parametrizing
   exactly the remaining assignments. For the upper rail there are
   [one](GeneralDeltaIP/RailPlanOne/Results.lean), [two](GeneralDeltaIP/RailPlanTwo/Results.lean)
   or [three](GeneralDeltaIP/RailPlanThree/Results.lean) tracks.
   For the lower rail [one pair repeated twice](GeneralDeltaIP/RailPlanTwice/Results.lean)
   suffices if the lower difference changes. Otherwise [tie consecutive marks](GeneralDeltaIP/RailPlanTies/Results.lean)
   and [use three different gaps](GeneralDeltaIP/RailPlanTarget/Results.lean).
3. [Choose the directions](GeneralDeltaIP/RailOrientSecond/Results.lean)
   and [pair the tracks](GeneralDeltaIP/RailStrandPair/Results.lean).
   [Rungs at different depths](GeneralDeltaIP/RailGridRungs/Results.lean)
   and [disjoint boundary intervals](GeneralDeltaIP/RailGridBoundary/Results.lean)
   give [one set of edge pins](GeneralDeltaIP/RailGridFinish/Results.lean)
   that realizes all the required readings.
4. [Check both directions of the grid transfer](GeneralDeltaIP/RailRead/Results.lean).
   [The centered row sums](GeneralDeltaIP/RailReadWeights/Results.lean)
   agree with the selected local plans, since the unwanted terms in
   each equality cancel. The two encodings give [a full ladder display](GeneralDeltaIP/RailReadFinish/Results.lean).
   With a flag bound k, use k + 7 groups. This contradicts the count
   bound k + 6 after the edits and proves [the perimeter and spoke tests](GeneralDeltaIP/SquareTestFinish/Results.lean).

## Linked graph tests and the original observations

1. [Keep the exterior with the graph](GeneralDeltaIP/LinkedRead/Results.lean)
   when observing a table. For a fan, [pad the contact list and
   restore the apex](GeneralDeltaIP/LinkedPad/Results.lean). The
   [spoke estimate applies on every basis](GeneralDeltaIP/LinkedSpoke/Results.lean).
   For a disk, [trace the oriented boundary](GeneralDeltaIP/LinkedBoundary/Results.lean)
   and [use the cyclic sampling theorem](GeneralDeltaIP/LinkedDisk/Results.lean).
2. [Pass to rooted graph minors](GeneralDeltaIP/CylinderTransfer/Results.lean).
   In a cylinder [group the same intervals on every ring](GeneralDeltaIP/CylinderGrouped/Results.lean)
   and [contract a square with the full prescribed perimeter](GeneralDeltaIP/CylinderFold/Results.lean).
   This gives [both repair estimates](GeneralDeltaIP/CylinderTest/Results.lean)
   with bounds independent of the number of contacts.
3. [Reindex the actual graph labels](GeneralDeltaIP/ReturnTest/Results.lean)
   and [carry a repair to the selected response](GeneralDeltaIP/ReturnCut/Results.lean).
   [Optimize the pins](GeneralDeltaIP/ReturnStrip/Results.lean)
   only on the virtual experiment. The flag bound is used on the
   actual graph, with the original interface free.
4. [The geometric statement](GeneralDeltaChallenges/ReturnPlace.lean)
   asks for a wide cut with a strip where the separator gives an
   appropriate rooted model and transfer data. [Its reduction to
   the main route](GeneralDeltaIP/ReturnPlace/Results.lean) also
   requires short binary pricing.

## From a levels presentation to a pair join

1. [Split the full reading space](GeneralDeltaIP/SceneryStart/Results.lean)
   at the chosen contacts. Each [strip contraction](GeneralDeltaIP/SceneryPin/Results.lean)
   pins the same edges in both the full space and the free exterior.
   [Recover all strict interior gradients](GeneralDeltaIP/SceneryVisible/Results.lean)
   by extending potentials by zero. [Test against the full space](GeneralDeltaIP/SceneryBefore/Results.lean)
   before imposing any identifications of the inputs.
2. [Choose a strip missing the observations](GeneralDeltaIP/TerraceWindow/Results.lean).
   The [intermediate levels stay connected](GeneralDeltaIP/TerraceMove/Results.lean).
   [The grid and its approaches](GeneralDeltaIP/TerraceHigh/Results.lean)
   lie beyond the strip. [Lift the local cut](GeneralDeltaIP/TerraceLift/Results.lean)
   to a separator between level zero and the targets.
3. [Find a level beyond the separator](GeneralDeltaIP/TerraceOff/Results.lean)
   and [truncate the outer side](GeneralDeltaIP/TerraceEarly/Results.lean).
   The disjoint paths still saturate the cut. [Trim their tails](GeneralDeltaIP/TerraceDock/Results.lean)
   to their first grid hits and [extend the top branch sets](GeneralDeltaIP/TerraceLink/Results.lean).
   Together with the apex this gives [the fan test](GeneralDeltaIP/TerraceTraverse/Results.lean).
4. [The levels conclusion](GeneralDeltaIP/TerraceJoins/Results.lean)
   gives uniform vertex repair and a pair join at bounded distance
   from the perpendicular. [The input](GeneralDeltaChallenges/TerraceLayered.lean)
   records the grid by branch sets and the paths by an ordinary
   subgraph with designated top contacts. Constructing that input
   from the wall is a separate step.

## A rooted cylinder in a finite annulus

1. [Close a linkage to a permutation](GeneralDeltaIP/JourneyPermute/Results.lean).
   [Two integer prices](GeneralDeltaIP/JourneyPrices/Results.lean) on
   each vertex give [monotone heights](GeneralDeltaIP/JourneyChoose/Results.lean).
   At most [one ring per path](GeneralDeltaIP/JourneyNest/Results.lean)
   can cross a given height. A return after reaching a deeper ring
   makes [all intervening rings cross that height](GeneralDeltaIP/JourneyReturn/Results.lean).
   [Keep every (d + 2)nd ring](GeneralDeltaIP/JourneyOrder/Results.lean)
   for d paths.
2. The [annulus data](GeneralDeltaChallenges/AngularAtlas.lean) give
   the dual graph and a local condition on the faces incident to
   each vertex. [Open a sector](GeneralDeltaIP/AngularSector/Results.lean)
   along two neighboring paths. [Intersect it with a separating
   face cut](GeneralDeltaIP/AngularCross/Results.lean) to obtain a
   connection in the ring. These [connections are disjoint](GeneralDeltaIP/AngularSeparate/Results.lean).
   [Join them to the path segments](GeneralDeltaIP/JourneyAssemble/Results.lean)
   to get [the rooted cylinder](GeneralDeltaIP/AngularFinish/Results.lean).
3. [Deleting an edge](GeneralDeltaIP/SurfaceDelete/Results.lean)
   contracts its dual. [Independent contractions](GeneralDeltaIP/SurfacePin/Results.lean)
   preserve the local condition when distinct boundary vertices
   remain distinct. [Choose a forest](GeneralDeltaIP/SurfaceForest/Results.lean)
   to deal with redundant pins.
4. [Trim the arms and sort the selected outer contacts](GeneralDeltaIP/SurfaceOrder/Results.lean).
   [Contract each arm](GeneralDeltaIP/SurfacePull/Results.lean) and
   [remove isolated positions](GeneralDeltaIP/SurfaceShrink/Results.lean).
   The [resulting order](GeneralDeltaIP/SurfaceLanding/Results.lean)
   works at every subsequent boundary, both for [the cylinder test
   and for annular transfer](GeneralDeltaIP/SurfaceDisk/Results.lean).

## From nested rings to a pair join

1. The [integer heights](GeneralDeltaChallenges/Rings.lean) need only
   respect the order of the rings. [Choose an unobserved strip](GeneralDeltaIP/RingsStrip/Results.lean)
   before the protected rings. [Their presentations survive](GeneralDeltaIP/RingsStay/Results.lean)
   the strip contractions and deletions. [Extend a separator in
   the strip](GeneralDeltaIP/RingsAcross/Results.lean) to bound the number
   of disjoint paths to every deeper ring.
2. [Find two distant rings with the same number of approaches](GeneralDeltaIP/RingsTwin/Results.lean).
   [Trim the cut at the earlier one](GeneralDeltaIP/RingsApproach/Results.lean)
   and [take the order from the outer cycle](GeneralDeltaIP/RingsDeep/Results.lean).
   [The inward tails](GeneralDeltaIP/RingsTails/Results.lean) and
   [the intervening rings](GeneralDeltaIP/RingsNest/Results.lean)
   give [the rooted cylinder](GeneralDeltaIP/RingsRooted/Results.lean).
3. [Reuse the same order for transfer](GeneralDeltaIP/RingsBarrier/Results.lean).
   The [strip conclusion](GeneralDeltaIP/RingsRinged/Results.lean)
   supplies [uniform disk repair and a pair join](GeneralDeltaIP/RingsJoins/Results.lean).
   The join can be near the given space or its perpendicular.
4. [One of the two configurations](GeneralDeltaChallenges/RingsRoute.lean)
   from an uncrossed wall, with both shore widths large after one
   compression, [suffices for the second compression](GeneralDeltaIP/RingsRoute/Results.lean).
   This is a conditional theorem. The existence of a configuration
   includes the necessary finite incidence data.

## From the wall to the graph on retained vertices

1. [Recover the four corners and the ordinary labels](GeneralDeltaIP/TorsoCompass/Results.lean).
   Among vertex sets containing the prescribed rim, [choose a smallest one](GeneralDeltaIP/TorsoTrim/Results.lean)
   leaving at most three attachments per omitted connected set.
   [Project a connected set](GeneralDeltaIP/Torso/Results.lean) by
   completing the attachment sets to cliques. [Lift disjoint sets](GeneralDeltaIP/TorsoLift/Results.lean)
   by adjoining all omitted components with two attachments in one
   set. [Four neighbors and absence of a cross](GeneralDeltaIP/TorsoCore/Results.lean)
   now hold on this graph, called the torso.
2. [Use one input bit per nonroot node](GeneralDeltaIP/Flaps/Results.lean).
   [Detect every pair](GeneralDeltaIP/FlapsDetect/Results.lean)
   by pins and [exclude any additional forms](GeneralDeltaIP/FlapsOnly/Results.lean).
   [Pad with identity devices](GeneralDeltaIP/FlapsExtend/Results.lean).
   [Align the independent potentials](GeneralDeltaIP/FlapsAlign/Results.lean)
   to prove [simultaneous replacement](GeneralDeltaIP/FlapsScene/Results.lean).
3. [Install the selected components](GeneralDeltaIP/TorsoChosen/Results.lean)
   and [check all adjacencies at unmarked vertices](GeneralDeltaIP/TorsoAgree/Results.lean).
   This gives [the required local replacement](GeneralDeltaIP/TorsoPatch/Results.lean).
   [Grid models on both shores](GeneralDeltaIP/SceneWidth/Results.lean)
   give the two projection width bounds.
4. [The graph problem](GeneralDeltaChallenges/TorsoRoute.lean)
   asks for the levels data or a disk in an unmarked part of the
   torso. [The conditional reduction](GeneralDeltaIP/TorsoRoute/Results.lean)
   reaches the binary distance theorem without assuming pricing.

## Dual faces from an uncrossed rim

1. [Maximize the part reaching the remaining rim](GeneralDeltaIP/RuralReserve/Results.lean).
   A connected set can touch [at most two compulsory vertices](GeneralDeltaIP/RuralTwo/Results.lean)
   of the residual path. [Choose consecutive ends](GeneralDeltaIP/RuralStart/Results.lean)
   and expose a chordless path whose complement reaches the rim.
2. [Shorten a putative crossing](GeneralDeltaIP/RuralShort/Results.lean).
   [Up to two new ends](GeneralDeltaIP/RuralOuter/Results.lean)
   extend directly. [Three or four](GeneralDeltaIP/RuralInner/Results.lean)
   yield two arms and a middle exit. If the other arm can escape
   independently, [the exits themselves give a cross](GeneralDeltaIP/RuralRails/Results.lean).
   Otherwise [find three branches](GeneralDeltaIP/RuralBridge/Results.lean).
3. [Preserve three specified sources](GeneralDeltaIP/RuralExit/Results.lean)
   in a directed linkage. [Exclude a smaller separator](GeneralDeltaIP/RuralNoCut/Results.lean).
   [The four exits and the three branches](GeneralDeltaIP/RuralTheta/Results.lean)
   now give a crossing in the original graph. This proves
   [the induction rule](GeneralDeltaChallenges/RuralInduct.lean) used
   to [remove one exposed path at a time](GeneralDeltaIP/RuralInduct/Results.lean).

4. [Start with an empty disk](GeneralDeltaIP/FacesStart/Results.lean)
   and [put back the exposed path](GeneralDeltaIP/FacesStitch/Results.lean).
   [The resulting face data](GeneralDeltaChallenges/Faces.lean) describe
   both binary duality and all faces at each vertex. This gives
   [a finite witness on the retained graph](GeneralDeltaIP/FacesRetained/Results.lean)
   and on all multigraphs with the same simple adjacencies there.

## Cutting the finite disk along nested cycles

1. [A simple cycle changes the face value](GeneralDeltaIP/CarvePaint/Results.lean)
   exactly on its edges. [Mask a potential to one class](GeneralDeltaIP/CarvePart/Results.lean)
   and [extend the restricted parity data](GeneralDeltaIP/CarveExtend/Results.lean)
   to recover [disk and annulus witnesses](GeneralDeltaIP/CarveFinish/Results.lean).
   [Adding back the cycle](GeneralDeltaIP/CarveRim/Results.lean) gives
   the disk order on either side.
2. [Pass to any multigraph realization](GeneralDeltaIP/CarveRestrict/Results.lean)
   on the interior. [Hiding the exterior](GeneralDeltaIP/CarveHide/Results.lean)
   leaves exactly the old total space.
3. [Assign heights](GeneralDeltaIP/TiersAssign/Results.lean) and
   [certify all prefix annuli](GeneralDeltaIP/TiersCaps/Results.lean)
   with their intermediate separating cycles. [Nested cycles with a grid on
   each side](GeneralDeltaIP/TiersInstall/Results.lean) give the required
   cut in the physical label set.

## Simultaneous grid models in the compass and torso

1. [Pair adjacent wall columns](GeneralDeltaIP/RoomsCells/Results.lean)
   and [assign the subdividing vertices](GeneralDeltaIP/RoomsExpand/Results.lean).
2. [The four quadrants](GeneralDeltaIP/RoomsFour/Results.lean)
   give disjoint exits from each two by two block. Thus
   [each block contains a retained vertex](GeneralDeltaIP/RoomsEntry/Results.lean).
3. [Project each union of neighbors](GeneralDeltaIP/RoomsProject/Results.lean)
   to get [both models on the same indices](GeneralDeltaIP/RoomsPrepare/Results.lean).
   The grid parameter can be any `k` with `2*k+4 ≤ h` for odd wall height `h ≥ 5`.

## The two sides of a rectangle

1. [Trace four connected sectors](GeneralDeltaIP/SectorsDraw/Results.lean)
   in cyclic order. [Trim each sector to a closed side](GeneralDeltaIP/SectorsTrim/Results.lean).
   The disk order then [forces the two connections to opposite sectors
   onto different sides](GeneralDeltaIP/SectorsSplit/Results.lean).
2. [Use the four sides of the grid rectangle](GeneralDeltaIP/RectangleSides/Results.lean)
   as sectors. [The surrounding grid](GeneralDeltaIP/RectangleOutside/Results.lean)
   and [the strict interior](GeneralDeltaIP/RectangleOpposite/Results.lean)
   have the requisite contacts.
3. [Choose a subarray](GeneralDeltaIP/RectangleNarrow/Results.lean)
   with a connection from the original rim avoiding its strict interior.
   This [fixes the inside of every interior rectangle](GeneralDeltaIP/RectangleWindow/Results.lean)
   simultaneously.

## Completing the uniform distance theorem

1. For a clean rectangle [fit nested cycles and two grid models](GeneralDeltaIP/RectangleSupply/Results.lean).
   [The compressed graph](GeneralDeltaIP/RectangleClean/Results.lean)
   can use any labels with the required adjacencies in that interior.
2. Otherwise [every large enough rectangle](GeneralDeltaIP/LiftGridRoute/Basic.lean)
   has a [spoke contact](GeneralDeltaIP/LiftGridMark/Results.lean).
   Each [full rectangular border](GeneralDeltaIP/LiftGridStop/Results.lean)
   separates the center from the perimeter in the original graph.
3. [Group adjacent blocks](GeneralDeltaIP/BlocksTable/Results.lean)
   and [approach the first row along columns](GeneralDeltaIP/BlocksApproaches/Results.lean).
   [Assign levels](GeneralDeltaIP/FencesAssign/Results.lean) and
   [cut at the top level](GeneralDeltaIP/FencesPlace/Basic.lean).
   [The two configurations](GeneralDeltaIP/BlocksSetup/Results.lean)
   now cover every sufficiently large uncrossed wall.
4. [The unconditional comparison](GeneralDeltaIP/Comparison/Results.lean)
   follows through the two compressions, the clique exclusion estimate
   and the large-clique theorem. [Its consequences](GeneralDeltaIP/Comparison/Consequences.lean)
   include the reduction to pricing alone.

## From a nearby binary graph to a signed comparison

[The signed lift](GeneralDeltaIP/ActualLift/Results.lean) takes a multigraph
on the original labels, a rational space of bounded cap whose saturated
reduction is close to its binary tension space, and any set of rational
relations annihilating that space. Each relation must meet boundedly many
vertices through nonloop labels. The constants are independent of the
number of relations. This is the existence part of the lift.

1. [Remove stars with unclean sections](GeneralDeltaIP/StarFilter/Results.lean).
   [Repeat on disjoint sets](GeneralDeltaIP/StarRepeat/Results.lean) and
   [lift the surviving stars](GeneralDeltaIP/StarAtlas/Results.lean).
2. [Root a forest](GeneralDeltaIP/ForestSector/Results.lean) at every
   vertex in the fourth deletion set and [normalize](GeneralDeltaIP/ForestLocal/Basic.lean)
   the other three views on the same edges. [Lift the normalized rows](GeneralDeltaIP/ForestReference/Results.lean)
   to get one common reference.
3. [Classify the differences](GeneralDeltaIP/ForestCodes/Results.lean).
   [One set of terminals](GeneralDeltaIP/ForestScreen/Results.lean)
   blocks all discrepancies. [Trim each path](GeneralDeltaIP/ForestAvoid/Results.lean)
   and [factor the signs](GeneralDeltaIP/ForestVote/Results.lean).
   [The three-view theorem](GeneralDeltaIP/ForestLocal/Results.lean)
   gives one matrix on the original endpoints.
4. [Add the untouched components](GeneralDeltaIP/ForestComplete/Results.lean).
   [Select actual vertices](GeneralDeltaIP/ActualRepair/Results.lean)
   so that every remaining component is grounded and the relations hold
   exactly. [The determinant estimate](GeneralDeltaIP/ActualCap/Results.lean)
   uses the largest loss of rank over all projections.

### Computing the signed lift

1. [Compare pairs of labels](GeneralDeltaIP/StarDualTest/Results.lean)
   on the local section. [Normalize each class at its first label](GeneralDeltaIP/StarAnchor/Results.lean).
   [Test the result](GeneralDeltaIP/StarTrialCode/Results.lean) in the
   projected row space. The [bounded sweep](GeneralDeltaIP/StarSweep/Results.lean)
   gives [the full atlas](GeneralDeltaIP/StarMachine/Results.lean).
2. [Compute the common forest](GeneralDeltaIP/ForestSectorCode/Results.lean)
   by successive expansion. [Trace its paths](GeneralDeltaIP/ForestTraversal/Results.lean)
   and [pick the least common pivot](GeneralDeltaIP/ForestPick/Results.lean)
   at every live vertex. [Multiply the switches](GeneralDeltaIP/ForestSignProduct/Results.lean)
   along each path to obtain [the normalized signs](GeneralDeltaIP/ForestFormCode/Results.lean).
   [Their correctness proof](GeneralDeltaIP/ForestForm/Results.lean)
   applies independently to each local matrix.
3. [Collect the extrema](GeneralDeltaIP/ForestLimits/Results.lean) of the
   discrepancies on the paths. [Add the first stationary root](GeneralDeltaIP/ForestCutCode/Results.lean)
   and [choose representatives](GeneralDeltaIP/ForestRepresentative/Results.lean).
   [Test all four sign pairs](GeneralDeltaIP/ForestRepairCode/Results.lean) in
   a correction space. [Combine the three views](GeneralDeltaIP/ForestCombine/Results.lean)
   and [restore the untouched components](GeneralDeltaIP/ForestStitchCode/Results.lean).
4. [Test every listed rational relation](GeneralDeltaIP/ActualList/Results.lean),
   choose a grounded basis and return its original vertex indices and
   the transposed matrix. [The full program](GeneralDeltaIP/ActualProgram/Results.lean)
   handles the empty presentation separately.

### IP from a graphic comparison

[The conversion](GeneralDeltaIP/GraphToGuide/Results.lean) applies the
lift to the transpose of the inequality matrix with an empty list of
relations. Duality gives the comparison for the slack kernel.
[The solver with graph input](GeneralDeltaIP/GraphWith/Results.lean)
needs only the vertex count and two endpoint lists beyond the IP data.

For [the parity application](GeneralDeltaIP/GraphOddIP/Results.lean),
the program [reduces the coefficients modulo two](GeneralDeltaIP/GraphResidueAct/Results.lean)
and [identifies the exceptional rows](GeneralDeltaIP/GraphOddRows/Results.lean).
The other rows give a graph on the variables and one ground vertex.
A zero row gives a loop, and a singleton joins its variable to ground.
Each exceptional row is replaced by a loop. [The loss under saturation](GeneralDeltaIP/GraphModDistance/Results.lean)
is at most the integer binary logarithm of Δ. [The total distance](GeneralDeltaIP/GraphOddDistance/Results.lean)
adds at most one per exceptional row.

## Recovering an exact graphic presentation

1. [Odd-denominator pivoting](GeneralDeltaIP/OddCompute/Results.lean)
   starts at an arbitrary column basis. The [ratio of normalized minors](GeneralDeltaIP/OddRatio/Results.lean)
   shows that any entry with even denominator gives an exchange that
   [decreases the exponent of two](GeneralDeltaIP/OddDecrease/Results.lean)
   in the normalized pivot minor. At most ⌊log₂ D⌋ exchanges suffice.
   The [final chart](GeneralDeltaIP/OddReduce/Results.lean) represents the
   rational space and its saturated binary reduction on the same basis.
2. [Binary elimination](GeneralDeltaIP/BinaryAlgebra/Results.lean) computes
   independent generators, their identity columns, the rank and the dual.
   [Solving binary equations](GeneralDeltaIP/BinaryAffine/Results.lean)
   also works when the original rows are dependent.
3. The [pair tests](GeneralDeltaIP/SignSuffices/Results.lean) determine
   relative signs for one new row. [The row loop](GeneralDeltaIP/SignLoop/Results.lean)
   preserves extendability. [A final TU test](GeneralDeltaIP/SignFinish/Results.lean)
   decides signability. Applied to the independent generators this
   gives an exact decision and representation for regularity.
4. [Path recognition](GeneralDeltaIP/PathSigning/Results.lean) uses that
   same signing, since reversing edges realizes any row and column
   switches. [Paper II's signed algorithm](GeneralDeltaIP/PathMachine/Results.lean)
   supplies a decision and four endpoint arrays.
   [Identifying the unselected vertices](GeneralDeltaIP/PathIdentify/Results.lean)
   at one root proves that an arbitrary prescribed column basis of a
   graphic space can be used as tree edges.
   [The graphicness test](GeneralDeltaIP/PathGraphic/Results.lean) returns
   the endpoints on the original labels, on one more vertex than the rank.

[The IP reduction](GeneralDeltaIP/GraphRecoverIP/Results.lean) accepts
any graph recovery program with fixed input and output budgets.
The error is the sum of the two codimensions of the intersection,
[computed from three binary ranks](GeneralDeltaIP/GraphErrorCode/Results.lean).
[Zero error](GeneralDeltaIP/GraphExact/Results.lean) gives an
[unconditional solver for graphic reductions](GeneralDeltaIP/GraphExactIP/Results.lean).
For a positive budget, the [recovery contract](GeneralDeltaChallenges/RecoverGraph.lean)
allows failure only outside the promise and requires every returned
graph to meet the output bound.

## Recovering an approximate graphic presentation

[The graph recovery program and the IP corollary](GeneralDeltaIP/GraphDistanceIP/Results.lean)
are proved for every fixed error budget. The algorithm returns a graph
on the original labels within the [explicit output bound](GeneralDeltaChallenges/RecoverGraph.lean)
or certifies that none exists within the input bound. The promise for
the IP corollary concerns the saturated binary column space. In both
cases the input omits the graph.

| Stage | Guarantee |
| --- | --- |
| [Enlarge the input](GeneralDeltaIP/EnvelopeRecovery/Results.lean) | The [list](GeneralDeltaIP/EnvelopeList/Results.lean) contains an extension with a graphic subspace of bounded codimension whenever the input satisfies the promise. |
| [Omit a bounded number of chart rows](GeneralDeltaIP/PathShiftReduce/Results.lean) | The unknown correction for the remaining rows belongs to the span of the omitted rows for some enumerated choice. |
| [Separate the correction classes](GeneralDeltaIP/PathClassPlan/Results.lean) | It suffices to preserve certain columns and prescribed differences within groups of other columns. |
| [Try the placement requests](GeneralDeltaIP/PathClassBatch/Results.lean) | The [marked path solver](GeneralDeltaIP/PathPlacement/Results.lean) supplies the missing realization for the [placement reduction](GeneralDeltaIP/PathClass/Results.lean). |

The [four-edge transversal](GeneralDeltaIP/PathHit/Results.lean) is used
for classes where majority votes may fail. Two directions from a path
with [deepest common ancestor](GeneralDeltaIP/PathDeep/Results.lean)
hit all intersecting paths. Two such choices either finish the cover
or leave a third disjoint path.

[Vertex profiles](GeneralDeltaIP/PathCubeReal/Results.lean) are a second
interface for tree paths. They have one coordinate per edge, the root
profile is zero and every unit vector occurs as a difference.
[Pairwise covers](GeneralDeltaIP/PathCubeCover/Results.lean) and
[assembling marked trees](GeneralDeltaIP/PathMarks/Results.lean) can
therefore be studied independently of how the program finds the
parts and the local marked positions.

## Placing marks on the blocks of a tree

1. [Take connected components](GeneralDeltaIP/PathBlocks/Results.lean)
   of the supports of the prescribed internal paths, keeping isolated
   edges. [Each block lies in one part](GeneralDeltaIP/PathBlocks/Results.lean)
   of any hidden drawing. If an endpoint pair varies there, one of
   [two trials](GeneralDeltaIP/PathOptions/Results.lean) gives all
   prescribed within-group differences on that block. Projection gives
   [compatible positions](GeneralDeltaIP/PathSupply/Results.lean).
2. [The local solver](GeneralDeltaIP/PathSlots/Results.lean) accepts
   any two trials per slot, with a fixed number of groups of marks.
   It chooses one trial in each slot, outputs positions and certifies
   all pairwise covers. [Movement outside a family](GeneralDeltaIP/SlotDirect/Results.lean)
   and [copying at ambiguous splits](GeneralDeltaIP/SlotUniform/Results.lean)
   preserve existence. [The resulting data](GeneralDeltaIP/SlotAdvice/Results.lean)
   can be described by a bounded number of references to slots and marks.
3. [Enumerate the references](GeneralDeltaIP/SlotList/Results.lean).
   For each choice [run both tests](GeneralDeltaIP/SlotOne/Results.lean)
   at every slot using [one common base per linked class](GeneralDeltaIP/PathBundleProgram/Results.lean).
   [Boolean implications](GeneralDeltaIP/TwoChoice/Results.lean)
   select compatible results. [A sufficient set of references](GeneralDeltaIP/SlotAnswer/Results.lean)
   always survives these tests when a realization exists.
4. [Assemble the chart](GeneralDeltaIP/PathPaint/Results.lean).
   The algorithm reads a single block at each coordinate. The proof
   uses [tree assembly](GeneralDeltaIP/PathMarks/Results.lean) to
   certify the existence of a realization of all the returned columns.
   The [last step](GeneralDeltaIP/PathAfterSlots/Results.lean)
   accounts for the dimensions of the call to the local solver.

## Recovering a regular comparison from the cap

[The recovery contract](GeneralDeltaChallenges/RecoverRegular.lean)
uses the sum of the two codimensions during the algorithm. Budget zero
is exact recognition. At a positive budget, [the inductive step](GeneralDeltaIP/RecoverRegular/Results.lean)
uses the following independent components.

1. [Graphic and cographic recovery](GeneralDeltaIP/RegularShortcut/Results.lean)
   handles the two graph cases. [The region search](GeneralDeltaIP/RegularAdvance/Results.lean)
   uses only a smaller-budget program and [a list of low-order cuts](GeneralDeltaIP/RegularCuts/Results.lean).
   Failure certifies a matching side on each relevant cut of any promised
   comparison.
2. [The least cut](GeneralDeltaIP/RegularMin/Results.lean) permits
   [compression](GeneralDeltaIP/RegularTakeCut/Results.lean). The two
   independent obligations are [preservation of a possible witness](GeneralDeltaIP/RegularForward/Results.lean)
   and [validity of expansion](GeneralDeltaIP/RegularExpand/Results.lean).
   A compression decreases the label count and keeps the current budget.
3. [A single repair](GeneralDeltaIP/RegularEnforce/Results.lean) enforces
   all width-three equations. [Pushing one equation](GeneralDeltaIP/RegularPush/Results.lean)
   and [composing relations](GeneralDeltaIP/RegularLifts/Results.lean)
   allow an arbitrary number of earlier compressions to be undone with no
   further increase in the error bound.

[`ridge` and `fromCap`](GeneralDeltaIP/RegularFromCap/Results.lean)
apply this program to the saturated reduction. The former takes a distance
bound as a fixed parameter. The latter gets one from `boundedDistance`.
Their output is a full row rank TU matrix. The statement about its
distance concerns reduction modulo two.

## From regular comparison to clean centers

[The output format](GeneralDeltaChallenges/DisplayProduct.lean) describes a
coordinate product. Each internal node records the cut mask and the two
ordered child encodings. A nonempty leaf records integral row generators,
a TU comparison, the signed tree and a center. At this center every
incident wing has cap one in projection and in section. Both saturated
reductions coincide with the corresponding minors of the binary comparison.

1. [Build the tree](GeneralDeltaIP/DisplayTree/Results.lean) and
   [bound its branch orders](GeneralDeltaIP/DisplayOrder/Results.lean).
2. [Test both sides](GeneralDeltaIP/DisplayReport/Results.lean) of each
   edge and [choose](GeneralDeltaIP/DisplayPivot/Results.lean) a center
   or a split. [The score](GeneralDeltaChallenges/DisplayScore.lean)
   bounds the recursion depth.
3. [Reassemble the two sides](GeneralDeltaIP/DisplayJoin/Results.lean)
   in the original order. The [recursive program](GeneralDeltaIP/DisplayProduct/Results.lean)
   comes with a bound on the rational distance. [The pricing reduction](GeneralDeltaIP/DisplayRoute/Results.lean)
   requires optimizing over the original equations with this product
   as auxiliary data. The product itself need not contain the input space.

## Private row spaces and their interfaces

1. [Chart connectivity](GeneralDeltaIP/PortConnected/Results.lean)
   characterizes indecomposability of the private dependency space.
   [The matching theorem](GeneralDeltaIP/PortMatch/Results.lean)
   gives a common physical signing for the two levels of a TU triangle.
   [The program](GeneralDeltaIP/PortProgram/Results.lean) solves the
   simultaneous chart constraints by binary elimination.
2. [Circuit directions](GeneralDeltaIP/PortAttain/Results.lean) control
   the columns left after eliminating any private basis. For one named
   direction choose a basis attaining it. For two directions, a
   [column exchange](GeneralDeltaIP/PortExchange/Results.lean) suffices.
3. [One substitution](GeneralDeltaIP/PortSubstitute/Results.lean)
   works with arbitrary exterior columns. [Multiple substitutions](GeneralDeltaIP/PortMultiple/Results.lean)
   preserve all nonzero absolute full minors. [Circuit images](GeneralDeltaIP/PortExport/Results.lean)
   retain the identity of the owning block or native label.

4. [Integral coefficient readers](GeneralDeltaIP/PortReader/Results.lean)
   and [extraction](GeneralDeltaIP/PortMap/Results.lean) give exact
   reconstruction, commuting saturated reduction, nonincreasing
   distance and equality of the entire normalized spectrum.
5. [The signed graph lift](GeneralDeltaIP/ThreeRead/Results.lean)
   preserves all additive triples. [Its determinant theorem](GeneralDeltaIP/ThreePowers/Results.lean)
   identifies the exponent of every nonzero square minor of a simple
   signed incidence matrix. [Expansion](GeneralDeltaIP/PortStack/Results.lean)
   takes a panel of integral linear maps and private equations, computes
   the signed matrix, and returns independent public and private rows.
   The nearby graphic space need not be supplied.
6. [Building a block](GeneralDeltaIP/PortChart/Results.lean) uses a
   regular extension on three even markers. Its zero-marker fiber is
   the private space and its physical projection is the total space.
   [The two-row change of markers](GeneralDeltaIP/PortJoin/Results.lean)
   tolerates missing channels and nonunique extensions.

7. [The private-block program](GeneralDeltaIP/PortBlockProgram/Results.lean)
   computes all five arrays from integral generators of the two rational
   spaces. It needs the promise of a marked extension of their saturated
   reductions. It does not need the extension itself. The proof proceeds
   through [a canonical binary table](GeneralDeltaIP/PortTagged/Results.lean),
   [its signing](GeneralDeltaIP/PortSignCode/Results.lean), the common
   reorientation and [solving for both readers](GeneralDeltaIP/PortReaderCode/Results.lean).
   [The numbered matrices](GeneralDeltaIP/PortNumbered/Results.lean)
   implement the two maps for an arbitrary family of such blocks.

## Recovering a signed product

1. [The two binary projections](GeneralDeltaIP/FabricForest/Results.lean)
   use the same ordered tree. The row construction preserves regularity
   while keeping all marker columns. [The marker proof](GeneralDeltaIP/FabricPort/Results.lean)
   recovers the projection and supported section on each wing.
2. [The graph argument](GeneralDeltaIP/FabricCover/Results.lean) represents
   all local functionals that vanish on the private sections by graph
   edges in one orientation. Clearing a central space of rank at most
   five costs at most five dimensions.
3. [The partition program](GeneralDeltaIP/ShoreRefine/Results.lean)
   computes the private components separately in each orientation.
   [A successful search](GeneralDeltaIP/ShoreProgram/Results.lean)
   retains the two integer maps, the signed readings and both parts
   of the physical matrix. The unselected orientation can fail.
4. [The product program](GeneralDeltaIP/ShoreRoute/Results.lean)
   takes the equation matrix, with a promise on its cap and binary
   distance. It needs no comparison witness. [The specification](GeneralDeltaChallenges/ShoreShift.lean)
   separates the rational error bound, the power-of-two minor bound
   and the reduction to pricing with the product in hand. Prices,
   pins and the demand stay on the original equations.

5. [Terminal recovery](GeneralDeltaIP/TerminalProduct/Results.lean)
   supplies the signs and all pairs in each block. Every pair is
   represented by a physical comparison. A negative cycle would
   contradict a consistent signing on its vertex set. The global
   budget counts disjoint sets without such a signing. The program
   shortens arbitrary generators before invoking the bit-time search.

## Pricing via signed factors

1. [Reading a product](GeneralDeltaIP/ReadProducts/Results.lean)
   and [pricing a product](GeneralDeltaIP/PriceProducts/Results.lean)
   use separate inductions. The former reconstructs generators, the
   latter combines optimizers at complementary group targets.
   [The neighborhood theorem](GeneralDeltaIP/Neighborhood/Results.lean)
   reuses the transfer for nearby equations.
2. [The flow factor](GeneralDeltaIP/PassParts/Results.lean) becomes
   regular on a bounded union of words after boundedly many pins.
   [The potential factor](GeneralDeltaIP/HeightDisplay/Results.lean)
   has local tests. Its private circuits compare differences of two
   signed heights with ternary sums of coordinates. [The interval lemma](GeneralDeltaIP/CircuitIntervals/Results.lean)
   proves simultaneous feasibility from separate tests.
   [Signed copies](GeneralDeltaIP/HeightCopies/Results.lean) allow
   any number of copies, including zero.
3. [Rounding heights](GeneralDeltaIP/HeightBound/Results.lean) produces
   disjoint binary layers. Packing bounds the heights throughout the
   symmetric unit box. [Contraction](GeneralDeltaIP/HeightContract/Results.lean)
   identifies the equalities imposed by pins. [Local certificates](GeneralDeltaIP/HeightAnchor/Results.lean)
   force zero on the vertices of a short negative walk, reducing
   the packing bound.
4. In the absence of short obstructions [many cuts](GeneralDeltaIP/MirrorCuts/Results.lean)
   leave balanced graphs. [The modified heights](GeneralDeltaIP/HeightErase/Results.lean)
   give a [local change](GeneralDeltaIP/HeightIndividual/Results.lean)
   for each cut. [Separation in the gain space](GeneralDeltaIP/KeepGain/Results.lean)
   shows that some cut preserves the gains exactly. [Rescaling](GeneralDeltaIP/FlexScheme/Results.lean)
   gives the required positive margins.
5. [Successive modifications](GeneralDeltaIP/FlexCombine/Results.lean)
   preserve the total gain even when the gain rows couple the factors.
   [The splitting theorem](GeneralDeltaIP/HeightScheme/Results.lean)
   therefore applies to the entire signed product.
   [The two remaining inputs](GeneralDeltaChallenges/BaseFactors.lean)
   to [the IP reduction](GeneralDeltaIP/BaseFactors/Results.lean)
   concern a single signed factor in the two orientations.

## Pricing in the potential orientation

[The potential theorem](GeneralDeltaIP/AfterPotential/Results.lean) now
discharges the second input to `fromFactors`. Its proof has three
replaceable parts.

1. [Prepare the sites](GeneralDeltaIP/PanelSites/Results.lean). A bounded
   integral chart and consistently ordered signed paths identify each
   physical block with a private optimization problem depending on three
   heights. [Recovery](GeneralDeltaIP/PotentialReduction/Results.lean)
   rechecks the input equations and reassembles the physical word.
2. [Build a trial list](GeneralDeltaIP/FarmTrials/Results.lean). The local
   [sorted lift](GeneralDeltaIP/SortedLift/Results.lean) and
   [reflected averages](GeneralDeltaIP/SortedAverage/Results.lean) justify
   [the doubled-grid LP](GeneralDeltaIP/FarmLP/Results.lean).
   [Signed motions](GeneralDeltaIP/MotionBox/Results.lean) bound the
   number of one-sided height restrictions needed for coverage.
3. [Optimize a rounding cube](GeneralDeltaIP/FarmRound/Results.lean).
   Each site's chosen label reads at most three Boolean coordinates.
   [Polynomial transversals](GeneralDeltaIP/PolynomialHits/Results.lean)
   give [stable-set pricing](GeneralDeltaIP/PolynomialStable/Results.lean)
   with such tests. [Three-bit prices](GeneralDeltaIP/CubicBonus/Results.lean)
   give nonnegative conjunction rewards with [bounded packing](GeneralDeltaIP/LayerBonus/Results.lean).
   [Exceptional sites](GeneralDeltaIP/FarmExceptions/Results.lean)
   and [the final merge](GeneralDeltaIP/FarmJoin/Results.lean) recover
   the optimum at the required group label.

With these proofs in place, `Terminals.afterPotential` takes only
`FlowPricing` as input. Its first three conclusions give binary pricing,
short-input pricing and the promised solver. The remaining conclusions
give the unlabelled theorem, replayable programs and the fractional extension.

## Pricing in the flow orientation

[The physical reduction](GeneralDeltaIP/FlowTables/Results.lean) needs
one solver for the signed tables in [FlowTables](GeneralDeltaChallenges/FlowTables.lean).
The reduction keeps a witness for each retained key and mark.
[Scalar realization](GeneralDeltaIP/FlowScalar/Results.lean) handles one
menu without the mark constraint. The [binary pricing proof](GeneralDeltaIP/FlowCone/Results.lean)
and the [cut certificates](GeneralDeltaIP/FlowCertificate/Results.lean)
provide the ingredients to [glue](GeneralDeltaIP/FlowGlue/Results.lean)
all the menus. [The initial reduction](GeneralDeltaIP/FlowGap/Results.lean)
isolates the case of strictly positive scaled excess.

The [cut branch](GeneralDeltaIP/FlowPartition/Results.lean) needs only
pricing with a smaller unbalanced packing bound. For the other branch,
[missing-gain confinement](GeneralDeltaChallenges/FlowEquality.lean)
is used by [cheap repair](GeneralDeltaIP/FlowRepair/Results.lean).
The [atlas](GeneralDeltaIP/FlowAtlas/Results.lean) computes short routes
and orders for the quotient. [Cycle accounting](GeneralDeltaIP/FlowSeries/Results.lean)
selects an optimum on which to bound crossings. The
[piece procedure](GeneralDeltaIP/FlowPiece/Results.lean) and the
[restriction program](GeneralDeltaIP/FlowRestrict/Results.lean) turn a
piece into a pricing problem over a smaller group. The generic
[ranked path solver](GeneralDeltaIP/FlowChain/Results.lean) is independent
of the construction of these transitions.

[The ordered search](GeneralDeltaIP/FlowJourney/Results.lean) enumerates
the exceptional entries and combines the [transition generator](GeneralDeltaIP/FlowBoard/Results.lean)
and [reconstruction](GeneralDeltaIP/FlowSearch/Results.lean).
[Soundness](GeneralDeltaIP/FlowSound/Results.lean) shows that each accepted
path gives a feasible assignment at its recorded cost.
[Coverage](GeneralDeltaIP/FlowCover/Results.lean) constructs a path costing
no more than a traced optimum. [Combining both branches](GeneralDeltaIP/FlowLong/Results.lean)
leaves an induction on the sum of the group order and the packing bound.
[Closing this induction](GeneralDeltaIP/FlowComplete/Results.lean)
gives `Flow.tablePricing`. [The final step](GeneralDeltaIP/Solution/Results.lean)
applies `Flow.fromTables` and then `Terminals.afterPotential`.

## Replacing a proof

Keep the statement file independent of the implementation. If the new
mathematics naturally proves a different proposition, introduce a second
statement and prove a bridge to the smallest common interface. Existing
downstream proofs can then stay unchanged. The module imports and direct
logical dependencies are available in the [verification reports](verification/README.md).
