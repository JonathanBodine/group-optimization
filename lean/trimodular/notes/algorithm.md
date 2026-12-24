# Algorithm and reduction audit

## Main statement

Theorem 1.1 is `Trimodular` in
[TrimodularChallenges/Main.lean](../TrimodularChallenges/Main.lean).
[challenge-trimodular.lean](../challenge-trimodular.lean) writes out the
execution and outcome bounds. The equality in that file checks the spelling
of the challenge. The proof in [Main](../TrimodularIP/Main.lean) is
`GroupOptimization.TrimodularIP.trimodular`. During verification the
audit applies it to the expanded proposition without any adapter.

All three outcomes use Paper II's answer encoding. The sign of the objective
in `Instance.Correct` is the maximization sign in the manuscript. A direction
in the unbounded answer has integral coordinates and strictly positive gain.
The only input restriction is `RankMinors I.A 3` from Paper II. In particular,
rank deficiency and zero dimensions are included. The one program and its
two polynomial degrees are chosen before quantifying over instances.

[Main](../TrimodularIP/Main.lean) proves Theorem 1.1 by applying
[SingleCall.composeCramer](../TrimodularIP/SingleCall/Cramer.lean)
to `UnitBox.paddedTests` and `chargedWeight`. Proposition 2.3 supplies
the compressed objective. Theorem 3.6 searches its Cramer interval
without further compression. No algorithm, oracle or uniform weight bound
remains as an external premise.

## Proposition 2.3

The complete, arbitrary-rank [contract](../TrimodularIP/SingleCall/Contract.lean)
is `SingleCall.Timed`. The [proof](../TrimodularIP/SingleCall/Reduction.lean)
provides two fixed programs. The first produces either a skip marker or
one short query, with each dimension bounded by 7mn. The second sees
the original input and a single reply, and it must work for **every**
correct reply to that query. Both stages have time bounds in the original
dimension sum. The decoder's bit budget allows the width of the reply.
[Measured dispatch](../TrimodularIP/SingleCall/Measured.lean) skips
the solver on the empty tag and stores the active reply before decoding.
For a positive-dimensional request [the caller](../TrimodularIP/SingleCall/Allowance.lean)
computes a width allowance from the original dimensions and invokes
the Cramer solver once. It can handle zero columns directly.
[Lineality](../TrimodularIP/SingleCall/Lineality.lean) handles the
arbitrary-rank conversion, [Window](../TrimodularIP/SingleCall/Window.lean)
chooses the active branch and [Active](../TrimodularIP/SingleCall/Active.lean)
constructs its request. See the [timing notes](timing.md) for the
connection with the individual program transformations below.

For an active full-column instance with m rows and d positive columns,
each row of width kᵢ contributes one original constraint and
max(kᵢ − 1, 0) private columns with matching unit rows. A zero-width row
remains a single fixed equality. With r private columns in total the
query has m + r rows and d + r columns. [Slots](../TrimodularIP/Timing/Slots.lean)
enumerates only the occupied slots in an m by 6d grid. Since d ≤ m and
r ≤ 6md, both dimensions are at most 7md. The arbitrary-rank contract
uses the original dimensions for its bound and also bounds the request
width by a polynomial in their sum. In detail, matrix entries have
magnitude at most 3 and offsets at most 6d. For objective coefficients
of magnitude at most 2^e, [packed_width](../TrimodularIP/Timing/Budget.lean)
bounds the encoded box width by e + 6d + 6. The fixed-row mask has one
bit per physical row.

* [Lineality](../TrimodularIP/Reduction/Lineality.lean) proves
  `trimodular_of_fullColumnMin`. This is a program transformation using
  both algorithms of Paper II, Lemma H.1. It is conditional on the algorithm
  for full-column-rank instances. [Program](../TrimodularIP/Program.lean)
  contains local composition helpers. The adapted code is credited in each
  source. The label group is trivial.
* [PrimeBasis](../TrimodularIP/Reduction/PrimeBasis.lean) gives the single
  modular test, normalization, the explicit matrix W, its determinant and
  both lattice inclusions. [SmallMatrix](../TrimodularIP/Reduction/SmallMatrix.lean)
  proves `reduceEntries`. This is the algebraic part of Step 1. Its hypotheses
  bound only maximal minors and it preserves their exact magnitudes.
* [Minors](../TrimodularIP/Structure/Minors.lean) supplies the change-of-basis
  argument for both this reduction and the chart. The assumptions support
  repeated or reoriented rows.
* [Rank](../TrimodularIP/Reduction/Rank.lean) changes between the
  full-column promise and the rank-order promise. In particular a
  repeated column gives a zero determinant. [Preprocess](../TrimodularIP/Reduction/Preprocess.lean)
  reuses Paper II's Lemma 11.2, including its actual `ICode` program and
  both polynomial bounds, on the trivial-group input. [Working](../TrimodularIP/Reduction/Working.lean)
  identifies its working optimum and the bound of 3n.
* [Window](../TrimodularIP/Reduction/Window.lean) uses the rational
  fractions directly. It proves the endpoint bounds, nonempty intervals,
  width bounds and the equivalence between the translated strip and
  simultaneous feasibility and proximity. [Difference](../TrimodularIP/Reduction/Difference.lean)
  uses the square block in `reduceEntriesWithBlock` to give the strict
  cutoff of 12n².
* [Strip](../TrimodularIP/Reduction/Strip.lean) proves the binary
  correspondence and both outcomes for the padded objective.
  [Query](../TrimodularIP/Reduction/Query.lean) bounds the dimensions
  and all coefficients of the one call. [Lift](../TrimodularIP/Reduction/Lift.lean)
  reuses `Certificates.clearVec` and its exact scaling identity.
* [OneCall](../TrimodularIP/Reduction/OneCall.lean) combines these steps.
  Its mathematical decoder always checks for infeasibility before lifting
  a saved improving direction. [Mathematical](../TrimodularIP/Reduction/Mathematical.lean)
  joins this construction with Theorem 3.6 at arbitrary rank. In
  `Short.solve`, the hypotheses are the rank promise and Theorem 1.3,
  and the conclusion supplies both a mathematical trace and a correct
  answer. The trace does not supply a timed program.

### Proof differences

The objective remains in the Paper II fraction format when removing lineality.
Negating just the numerators interchanges maximization and minimization. The
machine proof uses the full-column subroutine directly in dimension zero, where
the two objectives coincide. These choices move the separate objective
compression step later in the program.

For index 2 or 3, the proof leaves the pivot at its original index i. It shows
that the columns of the paper's W generate the normalized kernel, writes
B = WC for an integral C and uses det W = p to deduce that C is unimodular.
This also proves the modular kernel assertion without needing a separate
computation of the rank over the residue field. The argument in `PrimeBasis.agree`
uses the same kernel to prove equality of the normalized rows modulo p.

**Cost compression.** The paper invokes Frank–Tardos for an efficient
procedure. The separate existence proof in [Unweighted](../TrimodularIP/Reduction/Unweighted.lean)
and [Compress](../TrimodularIP/Reduction/Compress.lean) evaluates the
objective on all bounded test vectors and the coordinate vectors.
It uses Paper II's conformal circuit decomposition of this column-space
point, replaces each positive coefficient by one, and reads the singleton
coordinates back. No cancellation is possible, so the new vector preserves
the signs. [Cutoff](../TrimodularIP/Reduction/Cutoff.lean) proves an explicit
polynomial bit bound and order preservation for every allowed pair. The
test matrix can be exponential and is not used as an efficient algorithm.
[Short.rational_witness](../TrimodularIP/Compression/RationalWitness.lean)
extends this argument to rational weights and the exact §2.1 magnitude
estimate for any N ≥ 1. The [timed proofs](compression.md) use the
sign-preserving program from the pinned OpenAI linear programming library
and prove a polynomial bit bound. The general version takes N in binary.
The main proof uses the fixed cutoff 12d² in positive dimension d.

**Splitting.** [Extension](../TrimodularIP/Reduction/Extension.lean) and
[SplitMatrix](../TrimodularIP/Reduction/SplitMatrix.lean) introduce the
private variables one at a time. Expand a nonzero maximal minor along the
new unit row when present and along the private column otherwise. This
orders the paper's Laplace expansions without adding entire blocks of
rows. Conversely, [ExtendBasis](../TrimodularIP/Reduction/ExtendBasis.lean)
appends all private unit rows in column order after the final rows of the
selected blocks. `split_ordered_extension` preserves the signed determinant
even for singular selections, so `split_basis_extension` extends every
original row basis.
[Private](../TrimodularIP/Reduction/Private.lean) chooses the prescribed
number of ones in each block, treating zero width separately through the
fixed row equation.

[Timing.Reduction](../TrimodularIP/Timing/Reduction.lean) also gives a
conditional transformation assuming compression and a unit-box solver.
[UnitReduction](../TrimodularIP/UnitReduction.lean) proves the composition
implication in [ShortUnitReduction](../TrimodularChallenges/Reduction.lean)
for any `UnitBox.BinarySolver`. That interface receives the box and
objective alone. The application in Theorem 1.1 supplies a width allowance
internally to a specialized solver.

## Lemma 3.1

[Margin](../TrimodularIP/Algorithm/Margin.lean) formalizes the finite step
rule, its grid, clipping and decrease estimates. [Projection](../TrimodularIP/Algorithm/Projection.lean)
proves rational feasibility and existence of a rational primal-dual distance
certificate using the imported Fourier–Motzkin results and
`Representatives.finiteLPDuality`. Its identity is tested against every
real projected point. [Separation](../TrimodularIP/SearchCode/Separation.lean)
gives the program for this search on projected LPs under the given
half-margin oracle hypothesis.

[DisplaySeparation](../TrimodularIP/SearchCode/DisplaySeparation.lean)
also proves the result for [explicit fraction arrays](fraction-separation.md).
The source supplies signed numerators and positive denominators for each
augmented LP row. Arbitrary positive-denominator representations of oracle
queries are permitted. Both versions use a uniform `ICode` procedure, even
for zero-dimensional projections. No general theorem about equivalence of
computational models is used.

## Lemma 3.2

[The declaration](../TrimodularChallenges/Chart.lean) quantifies over any
finite row type and any number of columns. It uses a symmetric-segment
definition of vertex, keeps row indices even in the presence of duplicates,
asserts existence of a tight basis and then treats every such basis. The
proof is [coordinatesAtFractionalVertex](../TrimodularIP/Algorithm/Thirds.lean).

| Part | Main proofs |
| --- | --- |
| (a) | `Vertex.basis_exists`, `chart_denominator`, `frame_of_basis`, `Frame.minors` |
| (b) | `chart_congruence`, `Frame.looseTest`, `signed_circuit_row` |
| (c) | `Frame.normalized_row`, `Frame.thirds` |
| (d) | `positionRay_iff`, `decomposePositionReal`, `chartRays` |

### Proof differences

Part (a) uses the prime-index calculation described above. For (d), the
first subtraction in Paper II's conformal decomposition provides a nonzero
summand of elementary support in the cone. Extremality forces this summand
onto the ray. In the opposite direction the elementary support determines a
line. This replaces the perturbation argument in the manuscript. The identity
rows show that the two gcds agree. The integral decomposition uses the same
lifting argument as Section 8.

## Lemma 3.3

[nearbyBitAssignments](../TrimodularIP/BitCode/NearbyContract.lean)
proves [both timed statements](../TrimodularChallenges/Nearby.lean).
For each fixed K ≥ 1, [part (a)](short-query.md) has arithmetic time
polynomial in m + n alone. Register width also depends on input width.
For short box, objective and threshold data it suffices to count the
binary length of the rational query in addition to the dimensions.
[Part (b)](support-code.md) gives one program across all budgets with
time parameter equal to input words plus input width. It computes the
chart and costs from the supplied arrays and returns a row mask.

[Bits](../TrimodularChallenges/Bits.lean) spells out row independence,
nonzero modular dependence, the distance bound and both valid output types.
[BitSearch](../TrimodularIP/Algorithm/BitSearch.lean) proves the correctness of
`enumerateBits` given correct face optimizers. [BoxLP](../TrimodularIP/Algorithm/BoxLP.lean)
and [FaceIntegral](../TrimodularIP/Algorithm/FaceIntegral.lean) supply the
mathematical existence and integrality guarantees.
[Face](../TrimodularIP/SearchCode/Face.lean) implements the threshold-free
LP with the pinned optimizer. [Rows](../TrimodularIP/BitCode/Rows.lean)
gives the binary-time point-or-cut program.

[PositionCost](../TrimodularIP/Algorithm/PositionCost.lean) implements the
mathematical implication in (b) using integral box duality from the proof of
Lemma 2.1. A representative of no larger cost with independent support
gives the row set. [Selected](../TrimodularIP/Algorithm/Selected.lean) accounts
for the sign of an upper-tight row in the dependence on the original matrix.
[SupportCode](../TrimodularIP/SupportCode/Rows.lean) computes the support
by deleting rows while preserving the optimal LP value. Integral box
duality proves the final mask has the required properties.
[Composition](../TrimodularIP/BitCode/Composition.lean) sends the result
directly into the enumeration.

### Proof differences

The implementation of the finite search represents a set of at most K
flips by K optional row indices. It permits repeated indices and padding.
Every required pattern occurs by `trial_hits`, and `trial_count` gives
exactly (m+1)^K indices. Extra trials can only return a checked qualifying
solution. The proof works for a real witness in the mathematical relaxation.

The machine reconstructs a dependence even when the input gives only
the promise that one exists. [Dependence](../TrimodularIP/BitCode/Dependence.lean)
extends the marked rows to a basis with Paper II's greedy routine. The
basis determinant has magnitude p. The prime-index calculation from
Proposition 2.3 shows that each additional coordinate unit lies in the
image lattice. A normalized adjugate row annihilating the lattice modulo
p therefore vanishes there. Scattering the remaining coefficients gives
a nonzero dependence supported on the input rows.
[Guards](../TrimodularIP/BitCode/Guards.lean) checks the fixed coordinates
and divisibility before the LP. [TreeCode](../TrimodularIP/BitCode/TreeCode.lean)
and [Collect](../TrimodularIP/BitCode/Collect.lean) implement the iteration
and output selection at fixed K. The uniform
[batch program](../TrimodularIP/BitCode/Batch.lean) also works with K
supplied in the data. It is charged for the enumeration size and reads
the base-(m+1) digits of each index to construct that trial.
[Digits](../TrimodularIP/BitCode/Digits.lean) proves coverage of the same
patterns. The solver computes its [padding](../TrimodularIP/Adaptive/TokenCode.lean)
internally and updates it when the trial value doubles.

[Reference](../TrimodularIP/BitCode/Reference.lean) also implements the
unaugmented input. It derives the machine units from the nonzero matrix
and computes the prime as the absolute determinant of the marked basis.
The input carries the original objective and threshold, a rational query
point and the row mask. The degree is uniform over the dimensions and
input lengths for each fixed K. This version counts the full binary input.
[Strong](../TrimodularIP/BitCode/Strong.lean) proves the dimension-only
arithmetic bound used in the public statement.

## Lemma 3.4

[Prices](../TrimodularChallenges/Prices.lean) separates the trial T from the
constant R in Theorem 1.3. The three-way postcondition is `InnerAnswer`.
An early return must be an actual qualifying point or a valid cut.
Exhaustion of the loop certifies price infeasibility even for T below R.

* [PackingPrices](../TrimodularIP/Algorithm/PackingPrices.lean) extends a
  charged packing by decomposing the residual slack. It reuses the dual LP
  from Section 9 and proves the coordinate truncation.
* [ChargedLabel](../TrimodularIP/Algorithm/ChargedLabel.lean) checks the two
  nonzero residue classes with no fixed-row restrictions. It extracts a
  charged summand and verifies the half-unit margin.
* [PriceRows](../TrimodularIP/Algorithm/PriceRows.lean) and
  [Probe](../TrimodularIP/Algorithm/Probe.lean) prove that doubling the
  prices in the other case gives a set of rows at distance at most 2340 T,
  using the signed support split proved in Section 4. They supply the
  representative argument by way of Theorem 1.2.
* [Inner](../TrimodularIP/Algorithm/Inner.lean) proves `innerTrial_spec`
  for supplied subroutines and `innerPriceSearch` using their mathematical
  existence. [Display](../TrimodularIP/Algorithm/Display.lean) retains the
  original row names under the finite reindexing needed in Lemma 3.1.

### Proof differences and implementation boundary

The cone packing dual uses a variable for each nonnegative circuit and
assigns zero reward to the uncharged ones. Deleting their coefficients
cannot increase the load. The result of excluding cheap target vectors
is used only via the implication to existence of a qualifying solution.
The mathematical proofs use choice for the LP and TU minima. In
particular [Label](../TrimodularIP/Algorithm/Label.lean) uses finiteness
from the identity rows. The [timed label solver](timing.md) imports
Paper II's proof for the relevant cyclic groups. The timed inner search is
[`timedInnerPriceSearch`](../TrimodularIP/SearchCode/Inner.lean).
For each fixed T its implementation uses an explicit rational display and includes the
cost of producing the returned point, cut or infeasibility answer.

## Lemma 3.5

The endpoint is [thresholdTest](../TrimodularIP/Algorithm/Threshold.lean).
The statement [TrialAnswer](../TrimodularChallenges/Threshold.lean)
quantifies over every candidate uniform weight bound. A negative answer
rules out a solution for any trial value. At or above the uniform bound
a positive answer certifies existence. No monotonicity of positive
answers is required. The [row-count criterion](large-trial.md) also
gives exactness whenever the trial reaches the number of physical rows.
[`paddedTests`](../TrimodularIP/SearchCode/Adaptive.lean) formalizes the
timed procedure with an enumeration quota in the input.
[`uniformTests`](../TrimodularIP/SearchCode/Uniform.lean) takes T as
an index and constructs the quota internally. The program is fixed
before the upper bound on T is chosen. The polynomial degrees may
depend on that bound.

* [Tangent](../TrimodularIP/Algorithm/Tangent.lean) and
  [OptimalPrices](../TrimodularIP/Algorithm/OptimalPrices.lean) derive
  dual prices on the subspace of directions vanishing on fixed rows.
  A short displacement in a feasible tangent direction exists by
  continuity, after which the Section 4 duality result applies.
* [AllTight](../TrimodularIP/Algorithm/AllTight.lean) handles the direct
  label problem. [Odd](../TrimodularIP/Algorithm/Odd.lean) and
  [OddPrices](../TrimodularIP/Algorithm/OddPrices.lean) give the odd-ray
  minimum and the small-gap branch. This uses the fixed bound of 2340
  in the applicable representative search independently of the trial guess.
* [Shift](../TrimodularIP/Algorithm/Shift.lean) and
  [ShiftVertex](../TrimodularIP/Algorithm/ShiftVertex.lean) move to the
  denominator-three vertex. The proof uses the support characterization
  of a circuit. A two-sided feasible displacement must lie along the ray
  line, and a newly tight row forces the displacement to be zero. The
  denominator follows from the chart lemma and a slack of one or two thirds.
* [ThirdEdge](../TrimodularIP/Algorithm/ThirdEdge.lean) also proves adjacency.
  `retained_line` confines directions preserving the common tight bounds
  to the ray line. `third_start` distinguishes the endpoints and
  `third_edge` identifies that face with exactly the segment
  v + t B⁻¹r for 0 ≤ t ≤ 1/3. By `third_landing`, full changes
  −3/2, −1/2, 1/2 and 3/2 on originally loose rows give slacks
  0, 1/3, 2/3 and 1 respectively. [Several rows can reach a bound
  together](../TrimodularIP/Issues/ThirdVertex.lean).
* [Common](../TrimodularIP/Algorithm/Common.lean),
  [Loss](../TrimodularIP/Algorithm/Loss.lean) and
  [LossForm](../TrimodularIP/Algorithm/LossForm.lean) keep the gap-zero
  formula separate. Unchanged rows are identified by equality of the
  original slack values, which also preserves their orientation.
* [OuterProbe](../TrimodularIP/Algorithm/OuterProbe.lean) and
  [OuterSearch](../TrimodularIP/Algorithm/OuterSearch.lean) combine
  the three outcomes of Lemma 3.4 with the distance loop.
  [Recover](../TrimodularIP/Algorithm/Recover.lean) obtains a rational
  point by the signed adjugate of a full row basis.

## Theorem 3.6

The mathematical theorem [optimize](../TrimodularIP/Algorithm/Double.lean) assumes
Theorem 1.3. The use of Theorem 1.2 in Lemma 3.4 is discharged by the
mathematical construction in Section 4. [Runs](../TrimodularIP/Algorithm/Double.lean)
records all failed trials and the final answer, starting at two. Its
definition is independent of the unknown weight bound. It has a unique
length and output given the threshold procedure. For any valid bound
`R ≥ 2`, at most `Nat.clog 2 R` trials are required and every trial
parameter is strictly less than `2 * R`.

* [Objective](../TrimodularIP/Algorithm/Objective.lean) proves the stated
  factorial bound at every feasible real point using Mathlib's determinant
  estimate. [Bisect](../TrimodularIP/Algorithm/Bisect.lean) uses one unit
  of recursion fuel per midpoint and starts with the binary length of
  `2 * B + 1`. The search invariant needs only correctness of no answers.
* [FixRow](../TrimodularIP/Algorithm/FixRow.lean) and
  [FixAll](../TrimodularIP/Algorithm/FixAll.lean) handle complementation
  and fixation, preserving the matrix promise and any solution needed at
  a sufficiently large trial parameter.
* [Trial](../TrimodularIP/Algorithm/Trial.lean) checks the full linear
  system, integrality and qualification in the original box. It separately
  proves unconditional correctness and eventual success.

### Two implementations of the initial interval

* [cramerSolver](../TrimodularIP/RecoveryCode/CramerSolver.lean) is used
  in Theorem 1.1. In positive dimension it computes the [literal factorial
  bound](../TrimodularIP/RecoveryCode/CramerCode.lean) B and starts with
  endpoints −B and B + 1. For a supplied width bound W, the
  [bisection budget](../TrimodularIP/RecoveryCode/CramerWindow.lean)
  n² + (W + 1)n + n + W + 2 suffices. The time parameter is m + n + W.
* [UnitBox.binarySolver](../TrimodularIP/Main.lean) proves the standalone
  [program statement](../TrimodularChallenges/UnitProgram.lean), with time
  parameter m + n plus the actual input width. No width hint is supplied.
  [This construction](../TrimodularIP/RecoveryCode/Decision.lean) compresses
  the objective in basis coordinates and uses the resulting reward and
  offset to compute an interval. It returns an optimum for the original
  objective.

Both solvers handle zero columns directly. In positive dimension the
[common loop](../TrimodularIP/RecoveryCode/Doubling.lean) starts at T = 2
and doubles only on failure. The loop allows m + 1 rounds.
Theorem 1.3 controls the resources used before the state freezes.
[Driver.counted](../TrimodularIP/RecoveryCode/OrderedHistory.lean)
connects the Cramer case to the decision tree in increasing row order.
Each live trial asks one initial question, then on acceptance one per
active bisection and one per still-unfixed row. Frozen steps contribute
zero. These are mathematical threshold questions inside the algorithm.
The external oracle counter remains zero.

[`CramerRequest.solveCounted`](../TrimodularIP/RecoveryCode/CramerSolver.lean)
gives one timed program for the box, original objective and width allowance.
For positive dimension the output agrees with the ordered tree and the
count equals the sum over active trials. For every valid R ≥ 2 this is at
most ⌈log₂ R⌉ · (1 + ⌈log₂(2B + 1)⌉ + m).
[`timedCramer` and `allowance_invariant`](../TrimodularIP/RecoveryCode/CountedCode.lean)
supply the tester and weight theorem and show that for the same driver
and positive-dimensional request, any two sufficient allowances give the
same output and question count. Padded running times may differ.

## Sections 1 and 9

[chargedRayWeight](../TrimodularIP/Introduction/WeightContract.lean)
proves the [original-coordinate statement](../TrimodularChallenges/Weight.lean)
of Theorem 1.3 from the internal theorem `chargedWeight` used by recovery.

[Mass](../TrimodularChallenges/Mass.lean) uses an integral lift of the common
row modulo three. The `PositionRay` predicate in the statements is shown
equivalent to a primitive integral extreme ray by `positionRay_iff`.
[RayBounds](../TrimodularIP/Structure/RayBounds.lean) and
[Packing](../TrimodularIP/Structure/Packing.lean) give the automatic slab
bound for residue two, the loss bound of 2 for this subpacking, the dichotomy
of the other gains and the final passage from charged packings to Theorem 1.3.
The statement `weightOfChargedCircuits_of_packing` requires a uniform packing
bound as a premise. [Structural](../TrimodularIP/Structural.lean) closes
this premise by combining the signed-gain estimates and the reduction to
nonnegative gains. Its `chargedWeight` has no uniform-bound input.
