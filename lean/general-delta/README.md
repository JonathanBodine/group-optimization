# General Δ integer programming in Lean

> **Replay in progress.** The paper-matched Lean build, statement comparisons
> and axiom checks passed. The archived reports at this commit still cover
> the [previous version](https://github.com/JonathanBodine/group-optimization/tree/b3bf2c5281747f322e1173fa5a8e8a55df6ce5d1/lean/general-delta).
> Until the reports are updated, check the new index with
> `python3 -B audit.py --require-paper` from `lean/general-delta`.
> `--check-record` will detect the different source hashes.

**Lean proves the general theorem for every fixed positive Δ.**
[The proof](GeneralDeltaIP/Solution/Results.lean#L22) has type
[`GeneralDelta`](GeneralDeltaChallenges/Main.lean). The independent
[challenge](challenge-general-delta.lean) expands the determinant promise,
outcomes and resource bounds. Its equality to the public claim holds by
definition. The proof requires no conjectural inputs.

The [numbered result index](PAPER.md) follows *Strongly Polynomial Integer
Linear Programming with Bounded Subdeterminants* (1 January 2027). Each
entry links the paper statement to its Lean proposition and proof, with
supporting results and scope notes. **Theorem 1.3** is the original
standalone challenge. The proof does not rely on either of the two
disputed inferences in [Theorem 5.8](PAPER.md#the-default-condition-in-theorem-58)
and [Lemma 6.8(3)](PAPER.md#potentials-inside-a-piece-in-lemma-683).
Both have explicit Lean proofs of the qualified claim and counterexamples
to the unrestricted reading.

For each fixed positive integer Δ, one deterministic program must maximize
an integral linear objective on the integral points of `Ax ≤ b`. The integral
matrix has full column rank and every full-column minor has magnitude at most
Δ. The program must return an optimizer, report integer infeasibility, or give
a feasible integer point and a strictly improving integral recession ray.
The number of operations is polynomial in the dimensions, register widths
are polynomial in the input size and no oracle calls are allowed. The program
and degrees may depend on Δ. Empty dimensions are included.

[The rational version](GeneralDeltaIP/Solution/Results.lean#L28)
allows arbitrary rank, a bound on rank-order minors, rational right-hand
sides and a rational minimization objective. [The certificate theorem](GeneralDeltaIP/Solution/Results.lean#L25)
checks a two-bit infeasibility tag by rerunning the solver. The
[proof notes](DIFFERENCES.md) document differences from the research
records and the [verification guide](verification/README.md) explains
the independent replay.

**The structural comparison is proved.** [`boundedDistance`](GeneralDeltaIP/Comparison/Results.lean)
gives a uniform bound at every fixed cap on the distance of the saturated
binary reduction to a regular space on the same labels.
[`fromCap`](GeneralDeltaIP/RegularFromCap/Results.lean) now computes a
totally unimodular matrix whose binary rows give such a comparison, with
a possibly larger bound. It takes the original integral row generators,
including redundant rows. [The decomposition program](GeneralDeltaIP/DisplayProduct/Results.lean)
then finds a nearby rational product in which each nonempty factor
has a center with clean incident wings. This means that on each wing
both projection and section have cap one and the prescribed binary
reductions. [Common signing](GeneralDeltaIP/PortProgram/Results.lean)
and [substitution](GeneralDeltaIP/PortMultiple/Results.lean) are proved
for triangular private blocks. [The block program](GeneralDeltaIP/PortBlockProgram/Results.lean)
constructs a block and both integral readers given its two rational row
spaces and a promise on their binary reductions.
[The lifting program](GeneralDeltaIP/PortStack/Results.lean)
computes a signed approximation from the private matrices and both
integer maps when a nearby binary comparison becomes graphic under
compression. [The product program](GeneralDeltaIP/ShoreRoute/Results.lean)
now performs the entire search from the equation matrix under the
binary distance promise, with an orientation and a signed matrix
at each nonempty leaf. [Its minor bound](GeneralDeltaIP/ShoreSpectrum/Results.lean)
applies to the entire product. [The final comparison](GeneralDeltaIP/TerminalProduct/Results.lean)
also gives all terminal lists and signs. Its running time is strongly
polynomial for a fixed cap, even on redundant input rows.

**Both orientations of signed pricing are proved.**
[Conformal gain splitting](GeneralDeltaIP/HeightScheme/Results.lean)
holds for the whole signed product, including private rows in both
orientations. [Potential pricing](GeneralDeltaIP/AfterPotential/Results.lean)
is proved for the case where differences of feasible points lie in the
row space of the private and public rows. [Flow pricing](GeneralDeltaIP/Solution/Results.lean#L10)
fixes both sets of totals. The [signed table solver](GeneralDeltaIP/FlowComplete/Results.lean)
recurses on the packing bound and group order. The [proof guide](ROUTES.md#pricing-in-the-flow-orientation)
explains how the two branches meet.
[`afterComparison`](GeneralDeltaIP/Comparison/Consequences.lean)
reduces the full algorithm to [short-input pricing for caps at least four](GeneralDeltaChallenges/Assembly.lean)
without a supplied comparison or distance certificate.

## Solvers already proved

* For Δ at most three, [the solver](GeneralDeltaIP/Main.lean) imports
  the trimodular theorem.
* For every fixed Δ and fixed k, [the signed-row solver](GeneralDeltaIP/CoreFind/Results.lean)
  handles the original problem when all but at most k rows have at most
  two nonzero entries, each equal to 1 or −1. The exceptional rows are
  arbitrary subject to the original hypotheses. The program finds them
  itself. It needs no extra input and works without a grounding assumption.
* More generally, [the parity solver](GeneralDeltaIP/GraphOddIP/Results.lean)
  solves instances in which at most k rows have more than two
  odd entries. The even entries can be nonzero, and odd entries can
  have magnitude greater than one. The original rank and minor bounds still apply. This solver
  constructs its own graph. [The solver with a graph input](GeneralDeltaIP/GraphWith/Results.lean)
  also works whenever its binary tensions are within fixed distance
  of the saturated binary column space.
* For every fixed Δ, [the graphic solver](GeneralDeltaIP/GraphExactIP/Results.lean)
  works when the saturated binary reduction of the rational column
  space is graphic. It computes the reduction and finds the graph.
  The input matrix may be dense.
* For every fixed Δ and distance bound, [the nearby-graph solver](GeneralDeltaIP/GraphDistanceIP/Results.lean)
  handles any saturated binary reduction within that bound of the
  tension space of some graph. Only the original IP is supplied.
  The program finds a graph with a possibly larger fixed error bound.
* For every fixed Δ, [a supplied TU comparison](GeneralDeltaIP/AllGains/Results.lean)
  suffices under the [dimension and rational distance promises](GeneralDeltaChallenges/KernelGuide.lean).
  [A supplied grounded signed comparison](GeneralDeltaIP/SignedGuide/Results.lean)
  works with fixed bounds on its own cap and rational distance.
  Both comparisons use the original row labels.

## Ingredients of the general proof

Both [positive packing](GeneralDeltaIP/PortTree/Assembly.lean) and
[marked packing](GeneralDeltaIP/TableReduction/Assembly.lean) are proved,
as are TU splitting and small lifts at every fixed gain rank.
[The signed potential results](GeneralDeltaIP/PotentialPinning/Results.lean)
extend splitting to a regular kernel with grounded signed potentials
of bounded negative packing. The corresponding small-lift result
requires a uniform distance to ground. For systems that also include
signed flows with private TU blocks, [the physical feedback theorem](GeneralDeltaIP/PhysicalFeedback/Results.lean)
now gives [private zero pins and conformal splitting](GeneralDeltaIP/MixedSplitting/Results.lean).
[Pricing near a displayed pair](GeneralDeltaIP/PairPricing/Transfer.lean)
uses the signed flow routine above.
[The potential program](GeneralDeltaIP/ReadingProgram/Results.lean)
takes the grounded signed incidence matrix as its only supplementary
input. It derives the packing bound from the cap and constructs an
integral inverse on the image. [Regular equations together with
signed potentials](GeneralDeltaIP/RegularBase/Results.lean) therefore
give an unconditional pricing algorithm for nearby equations when
that comparison is supplied. The [cap-halving step](GeneralDeltaIP/CutPrice/Results.lean)
solves the case with a specified low-order cut and two nonregular
private sections, given pricing at the smaller cap. [Binary pricing](GeneralDeltaIP/Solution/Results.lean#L12)
works under the distance promise without a supplied comparison.

The [binary internal minor theorem](GeneralDeltaIP/CellRoute/Results.lean)
is proved. Its order-two restoration step uses [independent exteriors](GeneralDeltaIP/MarkGraphStep/Results.lean)
for well-linked triangles on a regular comparison. This also proves the
distance estimate for [small cells](ROUTES.md#binary-flags-and-small-cells).
For the [large-clique argument](ROUTES.md#repairing-a-clique-restriction),
the [enlargement theorem](GeneralDeltaIP/GroupOpen/Enlarge.lean) and
[repair of clique potentials](GeneralDeltaIP/CliqueRepair/Full.lean) are proved.
For a spanning clique, [a cell model](GeneralDeltaIP/CliqueStart/Results.lean)
now follows from repair. [The modular-clique drawing theorem](GeneralDeltaIP/TerminalResult/Full.lean)
and [refinement into triangle cells](GeneralDeltaIP/TerminalResult/Core.lean)
are proved. They give the [distance bound for pair joins](GeneralDeltaIP/PairRefine/Results.lean)
on two sufficiently large shores without auxiliary devices.
[Parent recovery and the large-clique distance theorem](GeneralDeltaIP/CliqueRecover/Results.lean)
are proved. They use [two selections](GeneralDeltaIP/CliqueCleanRegion/Results.lean),
[routing](GeneralDeltaIP/RouteMain/Results.lean) and
[physical realization of the terminal clique](GeneralDeltaIP/CliquePhysical/Results.lean).
The [proof guide](ROUTES.md#recovering-a-parent-partition) follows
the construction from the signed networks to the repaired partition.

The [excluded-clique case](GeneralDeltaIP/Comparison/Results.lean) completes
the distance proof. The following results supply the two compressions
used in this case.

[The two-compression argument](GeneralDeltaIP/DeviceSteps/Results.lean)
and [regular restriction for grids and cones](GeneralDeltaIP/PruneGrid/Results.lean)
are proved. Together they reduce the excluded-clique case to
[producing a wide join from a regular grid restriction](GeneralDeltaChallenges/WallSteps.lean).
The [proof guide](ROUTES.md#two-compressions-and-a-regular-grid-restriction)
separates the two geometric constructions.
[Projections retaining a large grid or cone minor](ROUTES.md#from-a-regular-restriction-to-a-graph)
are now available. The grid case gives a graphic or cographic space.
The cone case forces a graphic space in the original polarity.
[Wall extraction](ROUTES.md#from-a-graphic-or-cographic-grid-minor-to-wall-potentials)
now gives a labelled binary wall by projection alone in one polarity,
with paths of arbitrary positive lengths. The [first localization theorem](ROUTES.md#localization-on-the-whole-wall)
is proved for any exact binary wall projection excluding a fixed clique.
The edit cost, number of exceptions and diameter bound are independent
of all path lengths. The proof uses [binary switches](ROUTES.md#from-separated-readings-to-connected-partitions)
and [routing directly on the subdivision](ROUTES.md#interior-routing-on-the-subdivided-wall).
For an exact rational projection the [first edit](GeneralDeltaIP/RationalWallInput/Results.lean)
also accounts for the possible rank loss on reduction. All three
[localization conclusions](ROUTES.md#from-exceptional-paths-to-a-regular-square)
are proved for arbitrary positive path lengths and orientations,
including simultaneous regularity of the projection and section on
one square. The [labelled version](GeneralDeltaIP/RationalWallLabelled/Results.lean)
retains all coordinates. The [bound on one path](ROUTES.md#testing-one-path-of-arbitrary-length)
uses the number of detected vertices in a rational minor.
[Rational extraction](ROUTES.md#from-a-binary-grid-minor-to-a-rational-wall)
now supplies that projection in one polarity from a sufficiently large
binary grid minor under the cap and dual clique exclusion. With both
clique exclusions, [the combined result](GeneralDeltaIP/RationalWallStart/Results.lean)
gives a localized display on the original labels.
[The first compression](GeneralDeltaIP/WallGraphFirst/Results.lean)
now yields an uncrossed wall with additional readings at its perimeter
and apex. [The second compression](GeneralDeltaIP/Comparison/Results.lean)
turns that display into a wide pair join.

For the first compression, [quotients on small cuts, width transfer,
partial compression and perimeter readings](ROUTES.md#from-small-cuts-to-perimeter-readings)
are proved. [The graph selection interface](GeneralDeltaChallenges/CompassRoute.lean)
separates the choice of region from the algebra used to read its
perimeter and apex. [Construction of the regular rectangle and its
marked graph](ROUTES.md#from-a-regular-rectangle-to-a-graph-with-protected-pieces)
is also proved, including clique exclusion in both polarities.
The [diameter bound](ROUTES.md#from-a-small-shore-to-a-piece-of-bounded-diameter)
and [connectivity through compression](ROUTES.md#connectivity-through-the-first-compression)
cover the local disk and band arguments.
[Wall extraction and separation](ROUTES.md#finding-a-wall-and-avoiding-the-fringe)
are proved for the marked graph. [The reduction from dividing subwalls](ROUTES.md#from-dividing-subwalls-to-the-first-compression)
also handles the perimeters and edges to deleted vertices.
[Locality after bounded deletion](ROUTES.md#a-rectangle-with-only-short-bridges)
is proved by an alternative argument using the earlier Menger theorem.
[The tile argument](ROUTES.md#the-first-compression)
gives two disjoint flat dividing subwalls. The resulting proof of
[`firstStep`](GeneralDeltaIP/WallGraphFirst/Results.lean) has no
remaining hypotheses. [`firstRoute`](GeneralDeltaIP/WallGraphFirst/Results.lean)
reduces the general theorem to [the second compression](GeneralDeltaChallenges/WallGraphCompass.lean)
and [short binary pricing](GeneralDeltaChallenges/Assembly.lean).
The geometric input is now proved.

For the second compression, [uniform repair of even binary relations](ROUTES.md#repairing-an-even-relation)
is proved. A bound on the dimension of sections with three disjoint
mark bases suffices. The [proof notes](DIFFERENCES.md#repairing-even-relations-4d1f0effd577fcb1)
explain the larger constants.
[Table estimates, display repair and the join at a fixed interface](ROUTES.md#from-tables-to-a-join-at-the-interface)
are also proved. [Uniform interpolation and the cyclic boundary tests](ROUTES.md#a-single-choice-of-boundary-for-all-bases)
now let the choice of sparse differences or laminar supports depend on
the basis. A uniform bound on the correction cost suffices for a join
at a disk interface. [Laminar exclusion, the converse bounds and sampling](ROUTES.md#laminar-exclusion-and-sampling)
are proved. Samples of any sufficiently large fixed size suffice to
bound the full table costs. The [interface theorem](GeneralDeltaChallenges/RepairRoute.lean)
gives a wide cut with a bounded witness rank after compression.

[Transport and traversals](ROUTES.md#transport-and-traversals) cover
physical minors, vertex transfer, annular transfer given finite dual
incidence data, and the linear width lower bound for disjoint traversals.

[Bounded exterior experiments](ROUTES.md#bounded-exterior-experiments)
now suffice for the rank bound at a proposed cut.
[The linked tests and the transfer back to the observations](ROUTES.md#linked-graph-tests-and-the-original-observations)
reduce this step to [geometric placement](GeneralDeltaChallenges/ReturnPlace.lean),
proved in [the comparison module](GeneralDeltaIP/Comparison/Results.lean).
[Clearing the strip](GeneralDeltaIP/LinkagePrepare/Results.lean)
now preserves the observations and provides bounded width and linked
separators for visible graphs, with no width hypothesis.

[The levels alternative](ROUTES.md#from-a-levels-presentation-to-a-pair-join)
now gives uniform vertex repair and a bounded-distance pair join
in the perpendicular at the prescribed cut. The [required graph
data](GeneralDeltaChallenges/TerraceLayered.lean) include the inside
spoked grid and disjoint paths to its top vertices.

[The rooted cylinder theorem](ROUTES.md#a-rooted-cylinder-in-a-finite-annulus)
is proved given finite dual incidence data, nested separating rings
and disjoint paths. [The proof notes](DIFFERENCES.md#choosing-and-connecting-paths-in-a-finite-annulus-51e7861ac79337eb)
describe the assignment and binary duality arguments.
[The nested disk case](ROUTES.md#from-nested-rings-to-a-pair-join)
now gives a uniform repair and a bounded-distance pair join at the
specified cut. [Extracting one of the two configurations](GeneralDeltaChallenges/RingsRoute.lean)
from a sufficiently large uncrossed wall follows from [the two
constructions](GeneralDeltaIP/BlocksSetup/Results.lean).
[Reduction to the graph on retained vertices](ROUTES.md#from-the-wall-to-the-graph-on-retained-vertices)
and simultaneous replacement of the selected components are proved.
The [finite dual incidence theorem](ROUTES.md#dual-faces-from-an-uncrossed-rim)
applies to every multigraph on the retained vertices with the same
simple adjacencies.
[Cutting along nested cycles](ROUTES.md#cutting-the-finite-disk-along-nested-cycles)
now supplies the disk test when the cycles and grid models are given.
[The first two grid models](ROUTES.md#simultaneous-grid-models-in-the-compass-and-torso)
are constructed directly from the wall.
[The disk construction](GeneralDeltaIP/RectangleClean/Results.lean)
handles an unmarked rectangle. Otherwise [the marked blocks](GeneralDeltaIP/BlocksSetup/Results.lean)
supply connected levels and disjoint approaches to the spoked grid.
[The proof notes](DIFFERENCES.md#the-level-cut-85d70e677f1bc9ad)
explain the larger set of contacts used at the level cut.

[The linear width theorem for a unique labelled minor](GeneralDeltaIP/UniqueWidth/Results.lean)
is proved. It follows from [bordered charts](ROUTES.md#bordered-charts),
[compatible tracks](ROUTES.md#ordering-tracks-and-cutting-returns)
and [repeated jump paths](ROUTES.md#extracting-repeated-jump-paths).
[Sampling the two readings](ROUTES.md#sampling-the-two-readings)
and [selecting the finite matching](ROUTES.md#selecting-the-finite-matching)
give a uniform bound on matching errors by the
[two local contact tests](ROUTES.md#testing-contacts-on-an-induced-line).
[Matched paths have bounded length](ROUTES.md#compressing-matched-paths).
The [proof notes](DIFFERENCES.md#contact-tests-3f38b8ba287c254a)
explain the alternative endpoint count and the shorter exchange argument.

Both [tests on a square grid](GeneralDeltaIP/SquareTestFinish/Results.lean)
are proved. [The perimeter test](ROUTES.md#excluding-simultaneous-configurations-on-the-perimeter)
uses the flag count on disjoint ladders. The spoke test follows from
the perimeter alternative by [the prefix argument](ROUTES.md#reading-the-square-grid).
The [proof notes](DIFFERENCES.md#selecting-and-centering-the-two-lists-92396f0d593ba6fd)
explain the selection order and the simultaneous rank-three correction.

The [binary grid theorem](GeneralDeltaIP/GridMain/Results.lean) and
its rational specialization are proved. [Finite replacement](GeneralDeltaIP/GridFewest/Results.lean)
bounds the size of a smaller shore in minimum witnesses, reducing
grid exclusion to a bound on fully linked sets in the controlled
binary class excluding a grid and its dual.
For that bound, [independent linking sets](GeneralDeltaIP/GridMaximum/Results.lean)
and [tight orderings](GeneralDeltaIP/GridPrefix/Results.lean) are available.
[Linear density](GeneralDeltaIP/GridCount/Results.lean) and
[small cocircuits](GeneralDeltaIP/GridSmallCo/Results.lean) are proved
for every flat of the binary spaces in this class.
[Ordered circuits](GeneralDeltaIP/GridOrdered/Results.lean) give
[bundles](GeneralDeltaIP/GridBundle/Results.lean). From large linked
sets we obtain [bundles with long strands](GeneralDeltaIP/GridReserved/Results.lean).
[Whole-strand contraction](GeneralDeltaIP/GridWhole/Results.lean) and
[the two selections](GeneralDeltaIP/GridPass/Results.lean) reduce the
linked-set problem to the obstruction by independent circuits.
[Simultaneous column selection](GeneralDeltaIP/GridAssign/Results.lean)
and [cell selection](GeneralDeltaIP/GridCellMinor/Results.lean) force
an arbitrarily large bipartite incidence pattern. [The final density
contradiction](GeneralDeltaIP/GridPorts/Results.lean) rules it out.

## Constructing comparisons

[Odd-denominator pivoting](GeneralDeltaIP/OddCompute/Results.lean) computes
the saturated binary reduction from any full row presentation at fixed cap.
For arbitrary binary presentations, the [regularity test](GeneralDeltaIP/SignFinish/Results.lean)
and [graphicness test](GeneralDeltaIP/PathGraphic/Results.lean) both return
representations on success. [The proof guide](ROUTES.md#recovering-an-exact-graphic-presentation)
explains the common signing algorithm and the path test.
[Approximate graph recovery](GeneralDeltaIP/GraphDistanceIP/Results.lean)
is proved at every fixed error budget. The [construction](ROUTES.md#recovering-an-approximate-graphic-presentation)
uses the [marked path solver](GeneralDeltaIP/PathPlacement/Results.lean)
and the exact graphicness test. [Recovery of a nearby regular space](GeneralDeltaIP/RegularFromCap/Results.lean)
is a separate step.

Given a nearby binary graph, [the actual-vertex lift](GeneralDeltaIP/ActualLift/Results.lean)
gives a grounded signed comparison. The statement preserves all specified
relations that touch boundedly many vertices each. It bounds the rational
distance, cap and negative packing simultaneously. The [proof guide](ROUTES.md#from-a-nearby-binary-graph-to-a-signed-comparison)
shows the intermediate results. The [full program](GeneralDeltaIP/ActualProgram/Results.lean)
constructs the signed matrix and returns its original vertex indices
for a finite list of rational relations. [Its construction](ROUTES.md#computing-the-signed-lift)
includes the local matrices, normalization on the common forest,
joining the signs and the final selection. The lift takes the binary
graph as input so that the caller can prescribe relations on its
vertices. The IP solver above supplies the graph itself.

## Finding a statement or proof

* [Statement index](STATEMENTS.md) links each mathematical claim to its Lean
  definition, exact proof and research record. Proved reductions have a
  separate table. Multiple entries can address the
  same research record.
* [Proof notes](DIFFERENCES.md) describe alternate proofs, scope limits and
  machine conventions. [Source metadata](sources.json) pins the Git commit
  and SHA-256 of every cited research record. Records serve as references.
  A record's acceptance does not introduce an axiom.
* [Final assembly](GeneralDeltaIP/Solution/Results.lean) proves the challenge.
  [The route guide](ROUTES.md) identifies the independent pieces and
  alternative inputs.
* [Verification guide](verification/README.md) explains the replay report,
  dependency graph and compiler signatures. [Reviews](reviews/) cover the
  intended meaning of each named local declaration, including private helpers.
  Proof checking and human-readable scope review answer different questions.

## Lean layout

This Lake project follows [trimodular](../trimodular/README.md) and imports it
as a sibling package. The shared namespace is
`GroupOptimization.GeneralDeltaIP`. Public statements live in
[`GeneralDeltaChallenges`](GeneralDeltaChallenges/). Those files can import
other statements, Mathlib, and data from the earlier projects. The [audit](audit.py) names the permitted earlier modules for wall
and linkage data, TU sums and their tree structure, labelled paths,
and the machine and list interfaces. It rejects imports from the local
proof tree. The standalone challenge has its own exact import check.
Implementations live in
[`GeneralDeltaIP`](GeneralDeltaIP/). Each entry in [results.tsv](results.tsv)
has a single named proposition. Its proof, when present, must have that
proposition as its literal Lean type.

To check the two main versions directly, import the final proof.

```lean
import GeneralDeltaIP.Solution.Results

open GroupOptimization.GeneralDeltaIP

example : GeneralDelta := generalDelta
example (Δ : ℕ) : FractionalAt Δ := fractionalSolvers Δ

#print axioms generalDelta
```

The generated [umbrella](GeneralDeltaIP/All.lean) imports all local modules,
including alternate routes. [challenge-results.lean](challenge-results.lean)
prints the registered propositions, theorem types and axiom dependencies.
The audit compares the compiled proof types against the named propositions.
For the paper mapping, run `python3 -B audit.py --require-paper --check-record`.
An optional `--paper-pdf /path/to/delta-modular-IP.pdf` also checks the
edition, page numbers, headings and PDF destinations with pypdf.

## Building

From the root of a Git clone of this repository, run
[`./verify-general-delta.sh`](../../verify-general-delta.sh) with Python 3.10 or newer
to check the archived evidence and prepare Papers I–III. The public bootstrap
reconstructs the pinned dependencies from this checkout. It needs no access
to the research repository.

To run a fresh kernel replay on Linux with Elan installed, use
`./verify-general-delta.sh --replay`. It creates a separate copy under
`lean/general-delta/.lake/` and uses the same partitioned private proofs
as the archived run.

To build against the original Papers I and II dependency instead, start at
the repository root and use the toolchain selected by [lean-toolchain](lean-toolchain).

```sh
./verify-general-delta.sh
cd lean/general-delta
lake exe cache get
lake build GeneralDeltaIP.All
lake env lean challenge-general-delta.lean
python3 -B audit.py --verify
```

The normal Lake build uses the unmodified earlier release. In the partitioned
copy, the older project's [low-memory script](../trimodular/low_memory.py)
splits several private finite checks in `SeymourDecomp.lean` and changes
compilation settings. The audit checks the Git tree identities of both
trimodular Lean source directories and the Papers I and II release
before and after verification.
See [proof notes](DIFFERENCES.md) for the exact scope of the replay.

## Updating the formalization

The labels in [the index](STATEMENTS.md) refer to the authors' research
records. The original links and `--check-sources` require access to that
repository. The [titles and hashes](sources.json), Lean statements, proofs
and verification data are included here. The steps below describe the
authors' development workflow.

1. Add a statement to the appropriate small challenge module. Keep its
   proof and imports in a separate implementation module.
2. Add a row to [results.tsv](results.tsv) when the result should have an
   independent audit entry. Use `OPEN` for an unproved proposition with
   `-` in the proof column. Use `REDUCTION` for a proved implication whose
   major inputs remain separate. Describe the exact part covered.
3. Run `python3 -B audit.py --development --refresh` to update imports and
   see outstanding checks in `.lake/general-delta-audit/ReviewPending.tsv`.
   To look up a new research label, Git must contain the commit in
   [sources.json](sources.json).
4. Get an independent review of the new or changed statements. Once the
   inventory is complete, run `python3 -B audit.py --refresh --check-sources`
   and `python3 -B audit.py --verify`. Run `--record` on the intended build
   variant for a new complete replay report. The audit never fills a proof
   with an admitted lemma.

The registry and replay checker require the challenge to be either open
or proved with its exact type. A conditional reduction has a separate
entry even when only one hypothesis remains.
