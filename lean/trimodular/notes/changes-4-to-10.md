# Proof changes and manuscript issues in §§4–10

The numbers below refer to the [trimodular manuscript](../../manuscripts/trimodular-ip/main.tex).
Deferred arguments in [Appendices A–C](../../manuscripts/trimodular-ip/sections/appendix.tex)
appear under the result they prove. The [statement index](../STATEMENTS.md)
links each result to its Lean declarations. The manuscript links refer to
the current text. The clarifications below describe the hypotheses and
arguments used in Lean.

## Corrections and scope

* **§4, numerical inputs and signs.** The binary programs in 4.1 and
  4.7(b) take rational split data and rational prices, cutoff and box,
  respectively. The existence arguments allow real data. In the
  [cycle calculation](../../manuscripts/trimodular-ip/sections/representatives.tex#L446),
  the product of the **edge signs** is −1. An individual column's two
  entries can have product +1. The orientation is specified below.

* **§5, changing the origin.** At [line 520](../../manuscripts/trimodular-ip/sections/sites.tex#L520),
  keep lift existence at each site. Individual lifts, and even their
  number, can change. In [this example](../TrimodularIP/Issues/Chart.lean),
  D = I₃, the rows of F are (−2/3, −1, 0) and (1/3, −1, −1), and
  γ = e₁. The sole site H = x₁ minimizes at μ = (1,1,1)/78 in both
  charts. Its only lift at the origin is e₁. At e₂/3 the lift set
  contains the two distinct directions (1,−2/3,0) and (1,−2/3,1)
  expressed in the old coordinates. [`lift_classes`](../TrimodularIP/Sites/FiberImage.lean)
  shows agreement modulo the kernel of the site rows. Claim 6.D retains
  the stronger agreement of whole cone fibers modulo the shift line.
* **Claim 6.A.** The [first sentence of the proof](../../manuscripts/trimodular-ip/sections/linkage.tex#L189)
  asserts that k = P + H/3 vanishes on the recession cone E. Freeness
  gives k ≥ 0 there. Take D = I₂, F = (1/3, −1), γ = (1, 0) and the
  first coordinate as the only site. Then P = −F is free on E = ℝ₊e₂,
  yet k(e₂) = 1. [`Issues.FreeValue.counterexample` and `not_vanishing`](../TrimodularIP/Issues/FreeValue.lean)
  verify H1, H2 and the failure of vanishing. [`freeValue`](../TrimodularIP/Linkage/Dominant.lean)
  obtains equality and attainment of both optima using nonnegativity.
* **§7, minimizing a universal hit.** The [marked-triple passage](../../manuscripts/trimodular-ip/sections/caps.tex#L37)
  and [Claim 7.B](../../manuscripts/trimodular-ip/sections/caps.tex#L98)
  need constancy only on lifts. For a free row hitting a site universally,
  the [full range](../TrimodularIP/Sites/UnitRange.lean) is {2/3} if
  the row vanishes on E and [2/3, ∞) otherwise. The [example under H1
  and H2](../TrimodularIP/Issues/UnitFiber.lean) augments I₅ by the
  three sites eᵢ + e₄ for i = 1,2,3. The centered row
  (2/3, 2/3, 2/3, 1, 1) hits the whole marked triple. Adding e₅ to
  any lift preserves its site vector and raises the row value by one.
  This example tests the local inference. It makes no claim about the
  contradictory sequence postulated at the start of §7.
* **Claims 7.C and 7.F.** In the [private-leaf definition](../../manuscripts/trimodular-ip/sections/caps.tex#L102),
  choose at most one leaf other than the center for each eligible row.
  Its spoke must miss the other chosen leaves at simultaneous minima.
  In the [five-site example](../TrimodularIP/Issues/PrivateLeaves.lean)
  under H1, H2 and complete linkage, the sole free row universally hits
  every site. Reusing it for three leaves gives absolute reading 2,
  exceeding 3/2. Four leaves give a complete graph. This example lacks
  the required private traces and tests only the local interpretation
  allowing repeated spokes. It gives no divergent global sequence.
* **Theorem 10.1, discarded weight.** The [retained weight](../../manuscripts/trimodular-ip/sections/positive.tex#L32)
  is **at least** N − 2√N. Loss at most two bounds the weight discarded
  at price threshold δ by 2/δ, as proved by [`discard`](../TrimodularIP/Positive/Theorem.lean).
* **Theorem 10.1, localized patches.** The [patch argument](../../manuscripts/trimodular-ip/sections/positive.tex#L76)
  needs a retained site for the nonzero character in (H1). The [price
  lemmas](../TrimodularIP/Positive/LocalPrice.lean) separate the conclusions.
  A total scaled price below one gives exclusion on the support even when
  it has no sites. On such a support the site equation makes every
  coefficient of the restricted character divisible by three. For the
  actual nonempty site sets we obtain the full local hypotheses.
* **Theorem 10.1, pair estimate.** At [line 383](../../manuscripts/trimodular-ip/sections/positive.tex#L383)
  the inference 1 ≤ s(d) comes too early. The displayed numerical bounds
  allow s = 0, a = 3/2 and t = −1, with s = 3t + 2a and t < s/6.
  This tests the arithmetic alone. [`Trial.pair_slope`](../TrimodularIP/Positive/PairSlope.lean)
  first uses s ≤ 3 to obtain a cheap patch. Its hit inequality gives
  t ≥ 0, so the violation forces s > 0 and integrality gives s ≥ 1.
  For a hit set S containing the anchor p, the derivative bound sums
  the readings on S ∖ {p}. The anchor term is already on the left.

## §4 · Congruence representatives

[Proof notes](representatives.md) · [Programs](representative-code.md) · [Independent comparison](../reviews/independent-representatives.md)

* **4.1 and Theorem 1.2.** One signed LP covers zero total price as well.
  The program extracts the split from two multiplier blocks, minimizes
  integral rows on doubled TU columns and allocates three signed copies
  per coordinate. It recognizes trivial components using fundamental
  circuits. The [mathematical construction](../TrimodularIP/Representatives/Representative.lean)
  and [timed program](../TrimodularIP/RepresentativeCode/ProjectedSolve.lean)
  minimize weighted absolute cost over representatives on the retained
  coordinates. The dual maximizes the form over the projected box.
  Extending the representative by zero gives the bound 1170.
* **4.2–4.3.** Subtracting a multiple of an integral representative on
  the hidden lattice gives character descent. Two projections reduce
  coverage from 30 to 24 to 18. Clearing a chosen color before lifting,
  then transferring integers along component paths, proves the unit
  graph and extremal lift properties. Under (C1)–(C2) the
  [indicator criterion](../TrimodularIP/Coloring/Indicator.lean) identifies
  positive internal circuits with p-element subsets of the mask whose
  indicators lie in the kernel. [`timedCircuits`](../TrimodularIP/Coloring/Circuits.lean)
  uses the matrix, mask and p to list each circuit exactly once in a
  table of triples, repeating the last index for a pair. The recoloring
  program can compute component labels directly by projection.
* **4.4, Appendix B.1.** A pair of circuits with minimal support union
  and a double pivot yield four corners. [`oppositeEdgeMinorOfUnit`](../TrimodularIP/Representatives/K4Minor.lean)
  contracts the independent complement within the restriction to give
  opposite edges of K₄, bypassing the general inseparability theorem.
  [`k4Lift`](../TrimodularIP/Representatives/K4Lift.lean) inverts the
  projection linearly. [`squareRestrictionByMinor`](../TrimodularIP/Representatives/K4Complete.lean)
  uses [Heller's rank-three bound](../TrimodularIP/Representatives/Heller.lean)
  to exhaust the six nonzero row types up to sign. Separate checks cover
  [both orientations](../TrimodularIP/Representatives/K4Coordinates.lean).
  [`oppositeSignRatios`](../TrimodularIP/Representatives/K4.lean) instead
  classifies all rows directly from the pivots.
* **4.5, Appendix B.2.** Splitting a neutral projected circuit produces
  the charged obstruction to zero extension. Corner shifts start at an
  arbitrary integral lift. The third-color bound of two and divisibility
  by six force the two final heights to agree.
* **4.6.** Positive generation establishes balance. On a shortest negative
  cycle, [distinct components](../TrimodularIP/Representatives/ApartColumns.lean)
  supply simultaneous inverse columns. Orient column v from row v to
  row v+1 cyclically, with readings aᵥ and bᵥ. The sign is −aᵥbᵥ.
  Thus ∏aᵥ and (−1)^(s−1)∏bᵥ agree, giving
  [absolute determinant two](../TrimodularIP/Representatives/SignedCycle.lean).
  For s = 2 the two parallel edges run in opposite directions around
  the cycle. A finite exclusion count selects four separated blocks,
  then a charged lift changes one block at a time.
  [`Propagation.solve`](../TrimodularIP/RepresentativeCode/PropagationSolve.lean)
  propagates signs in parallel from all roots and chooses the greatest
  reachable root. First arrivals give a [spanning forest](../TrimodularIP/RepresentativeCode/PropagationTree.lean).
  [Half-row rounding](../TrimodularIP/Representatives/BalancedSigns.lean)
  and the [projector solver](../TrimodularIP/RepresentativeCode/Signs.lean)
  are alternatives for existence and computation respectively.
* **4.7.** The existence proof tracks the span of corrected cheap
  circuits. The program fixes a computable initial coloring, records
  witnesses by lifts and uses a box optimizer and decompositions of
  x ± z to certify the estimate or find a violation. Each actual switch
  increases rank. The returned path starts at that same coloring.

## §5 · Sites and projection

[Site proofs and global comparison](sites.md) · [Independent comparison of §§5–7](../reviews/independent-linkage.md)

* **5.1–5.3.** An explicit integral support chart handles inactive rows
  and a trivial restricted character. Duality and orthogonal rounding
  produce integral nonnegative coefficients. A used position missing a
  height-one ray would allow subtraction of three times that position,
  contradicting minimality. For global comparison the [new sites](../TrimodularIP/Sites/PhysicalSites.lean)
  give signed physical rows that are independent over the reals and
  dependent mod 3. [The modular dependence estimate](../TrimodularIP/Sites/ModularBound.lean)
  bounds the initial count. Separating at most 4ᵐ slack tuples at m
  new sites gives an alternative. Sections 6–7 supply the global bound.
* **5.4, Appendix A.3.** Minimum degree and three colors force a triangle.
  A linear identity transfers vanishing from pair vectors to triple
  vectors, contradicting parity.
* **5.5–5.6.** Selection first restricts to positive zero circuits and
  rounds two thirds of the marks by domination. The thin estimate
  90(30M + 1)³/min(η,1) is proved in the original coordinates.
* **Physical coordinates.** The [dual lattice](../TrimodularIP/Sites/DualLattice.lean)
  is generated by the position slopes together with any loose slope.
  The position slopes have index three. A loose slope lies outside their
  span over the integers, so primality gives generation. Consequently any
  nonintegral feasible physical point has a strictly interior reading.
* **5.7, 5.A and 5.10.** Primitive cancellations on signed slack rows
  describe projection. A bordered minor bounds coefficients. Twice a
  lift and its negative give the congruences. The upper centered row
  corresponds to the lower signed copy of F. The small-fiber identity
  uses a zero-fiber vector and one convex-hull point per site.
* **5.8–5.9 and 5.B–5.C.** A direction of height exactly one suffices
  to test a failed extension. Minimality forces the omitted coefficient
  to be −1. Selection works on any chosen subset of leaves. The six-hit
  cover follows by decomposing an integral tight-slack representation
  on the unrestricted half-site tangent cone. The weight estimate
  applies to the actual positive set without a maximality assumption.

## §6 · Linkage

[Local arguments](linkage.md) · [Ray extension](prism.md) · [Exposed edges](turn.md) · [Finite obstruction](obstruction.md)

* **Joint columns.** For [any finite selection](../../manuscripts/trimodular-ip/sections/linkage.tex#L30)
  under H1 with no multisite ray supported on the selected sites,
  [`Selected.incidentFamily`](../TrimodularIP/Linkage/IncidentFamily.lean)
  gives a vertex for a generic cost and joint columns for all selected
  lifts. One primitive incident direction or two spanning a two-face
  may be included. [`Selected.incidentFaces`](../TrimodularIP/Linkage/IncidentFamilyFace.lean)
  starts from extreme rays and faces of the tangent cone. Distinct rays
  give exclusive active positions. [`Joint.inverse` and `Joint.minor`](../TrimodularIP/Linkage/Joint.lean)
  give the common inverse basis and the determinant bounds.
* **6.1–6.2, Appendix C.1.** Finite perturbation supplies genericity.
  Dual support reduction on the deletion cone and exclusive pivot rows
  turn the bordered expressions into normalized column readings. For
  6.2 the output is a marked triple inside the multisite footprint.
* **6.3.** Pivot columns detect a competing minimizing lift or a
  violation of the centered bound. [The general extension proof](../TrimodularIP/Linkage/RayExtension.lean)
  starts from an extreme point or a segment face. Active rows expose
  the original face, boundedness gives strict recession cost and
  avoidance passes through the Minkowski sum by linearity.
* **6.A–6.B.** With the correction above, an independent dual support
  gives the two possible site coefficients. Successive contractions
  preserve the required hits, marks and footprint exclusions without
  requiring H2 in each new chart. Real decompositions suffice for the
  five-site and four-site price comparisons.
* **6.4, 6.C and 6.5.** An infimum of successful perturbation parameters
  and integrality turn strict descent into a unit gap.
  [`orderedPath`](../TrimodularIP/Linkage/ComparisonCone.lean) joins two
  generic costs by two segments preserving the original strict comparisons.
  Selections are constant between ties. All changing lifts take the
  [same oriented unit step](../TrimodularIP/Linkage/TieCrossing.lean).
  If the synchronized reading changed, every lift would gain the same
  position, which is forbidden. [`Synchronized.constantByPath`](../TrimodularIP/Linkage/SyncPath.lean)
  proves constancy this way. [Successive position refinements](../TrimodularIP/Linkage/Lex.lean)
  give an alternative.
* **6.6, Appendix C.2.** Descent at one lift gives descent at the
  sum. The [extreme direction](../TrimodularIP/Linkage/Find.lean)
  is selected on the sum fiber. A 4/3 minor rules out an increase of
  the other hitting summand. Minimizing a second cost on a minimizing
  face alone leaves full-fiber optimality to prove. [`Jump.block`](../TrimodularIP/Linkage/Block.lean)
  starts with one shared hit of Ψ decreasing on a bounded edge.
  Refinement forces another summand to increase. The 4/3 minor excludes
  that summand from both masks, so each lift has two hits and attains
  the full unit minimum of one. The edge preserves Ψ and changes just
  one mask, contradicting 6.4. Projection and adjustment to the first
  binding position construct the neighboring direction.
* **6.7 and 6.9.** Contracted pivots are augmented by the contracted
  ray for the minor test. [`EdgeTurn`](../TrimodularIP/Linkage/EdgeTurn.lean)
  derives the active-row description from exposure, including on a
  minimizing face. An added penalty on positions unused by lifts makes
  the simultaneous objective nonnegative on recession directions.
* **6.D and 6.8, Appendix C.3.** Chart changes preserve positive-budget
  coefficients and hits in both directions. Transferring the lower
  bound three on the triple fiber rules out a marked ray of value at
  most two. An incident direction proves extremality of the shifted lift.
* **6.10–6.12.** Individual slack occurrences and residual costs travel
  separately between vertices. Above weight two the cover bound is
  ⌈thinBound(702, 1/4)⌉. A midpoint and an inward TU chart handle the
  all-marked case of the finite obstruction. Finite Ramsey bounds and
  bounded-degree selection give a uniform threshold for complete linkage.

## §7 · Caps

[Cap proofs and assembly](caps.md)

* **7.A–7.C.** Applying the six-hit cover at one cap site bounds cap
  size. [`threeHalf`](../TrimodularIP/Caps/Bound.lean) rules out a first
  blocking row before the projected half-step by lifting a projected
  vertex to the half-grid. This gives the four-site exclusion. Exposure
  in the annihilator of a tied edge permits a prescribed lift. Removing
  the edge component by a pivot recovers the two-column minor test.
  The spoke determinant is first proved for joint lifts and then
  applied to selections with no marked triple.
* **7.D–7.E, Appendices C.4–C.5.** Exact pair traces and absence of
  isolates in the large case give the graph alternatives. In triple
  removal [`tracePath`](../TrimodularIP/Caps/TracePath.lean) uses the §6
  path for the zero objective. A moving lift loses a position, so equal
  steps and disjoint supports allow at most one change at a tie.
  [`PrivateAt.retained`](../TrimodularIP/Caps/Persist.lean) preserves
  the private traces and common hits, restoring disjointness before the
  next crossing. Only the multiplier on the changing support
  needs to be one. A translated feasible unit point witnesses a missed
  hit. [`Removed.distinct`](../TrimodularIP/Caps/Remove.lean) certifies
  that the new vertex differs from the original one.
* **7.F, 7.2 and 7.G.** Private leaves already form a cap before the
  shifts. The overlap bound permits repeated rows. A smallest cover
  gives private pairs by merging rows whenever the required pair is
  absent. Two disjoint such pairs contradict the full star conclusion.
* **7.H and 7.1.** [`heavyOptimalIntegral`](../TrimodularIP/Caps/Heavy.lean)
  uses the integral corner and counts summands with multiplicity. Four
  use the extra site and at most three use the marked triple.
  Generic score refinement survives zero-position restrictions.
  Counting triples with slack corrections for multiplicities zero and
  three gives W ≤ 7/2 for a maximum ordinary cap of size at least five.
  Recursion on the number of marked triples gives a uniform threshold
  and then the sequence conclusion.

## §8 · Rounding and batching

[Rounding proofs](rounding.md) · [Independent comparison](../reviews/independent-representatives.md)

* **8.1–8.3.** The [lattice basis](../TrimodularIP/Rounding/ThirdLattice.lean)
  clears the common thirds. It has determinant three for a nonzero
  character, and the identity suffices for a trivial one. The alternate
  Cramer proof clears thirds directly. The real packing estimate allows
  a signed represented form and zero upper bound. Deletion uses the
  [signed transposed system](../TrimodularIP/Rounding/SignedMultipliers.lean)
  and an optimal vertex. Rounding within its floor/ceiling box and using
  extremality proves integrality.
* **8.4–8.6, Appendix A.4.** [Simultaneous minimization](../TrimodularIP/Rounding/MinimizePrices.lean)
  of the multipliers and a perturbation give the [zero-price face](../TrimodularIP/Rounding/MultiplierFace.lean).
  Repeated marks retain separate multipliers. An alternative uses successive
  price decreases on marks of cheap circuits.
  For 8.5 [the projection proof](../TrimodularIP/Rounding/ByProjection.lean)
  descends H = s − 2Xᵢ as a TU coordinate off the zero face. The triangle
  uses three sites with unit lifts. For each pair, TU rounding and a
  [tight ternary dual row](../TrimodularIP/Rounding/PairMinDual.lean)
  bound the center minimum by one. A removable center pair rules out
  one. [Primitive pair circuits](../TrimodularIP/Rounding/PrimitivePair.lean)
  preserve the site readings. Splitting their sum into integral halves
  forces every leaf pair, contradicting 5.4. Alternatives use a
  [conformal primal step](../TrimodularIP/Rounding/PairMinimum.lean)
  for the minimum or a [direct four-mark split](../TrimodularIP/Rounding/FourMarks.lean)
  for the whole argument. Neighborhood coloring pads excluded positions
  with zeros.
* **8.7–8.8.** The [average-degree split](../TrimodularIP/Rounding/ByDegree.lean)
  uses Mathlib's Turán bound and the [locally bipartite case of Alon's
  estimate](../TrimodularIP/Rounding/Alon.lean), proved by counting
  extensions on a low-degree induced subgraph. The independence bound
  has factor 1/16. A direct count gives an alternative proof. Separate
  indices for repetitions give the selected list bound with factor 1/48.
* **8.9.** The [iteration](../TrimodularIP/Rounding/Capped.lean) caps
  the list at a power-of-two target. A [counted partition](../TrimodularIP/Rounding/LogBatchStep.lean)
  and a [reserve account](../TrimodularIP/Rounding/ReserveLedger.lean)
  track the rounded batches and discarded entries. The proof tracks
  ε times list weight minus loss and gives explicit logarithmic error
  bounds with constants 216 and 648. The [final inequality](../TrimodularIP/Rounding/HeightForm.lean)
  uses the actual height q₀ in both terms. A second iteration permits
  slight excess weight and uses a fixed error threshold.

## §9 · Negative gains and reduction

[Negative gains](negative.md) · [Independent comparison of §§9–10](../reviews/independent-gains.md)

* **9.1.** Integral box duality proves the required deletion directly.
  Removing entries charged by the negative part of the minimizing row
  leaves even height across the surviving support. Retaining at least
  2/5 of the selection gives the multiset extraction constant 1/120.
* **9.2, Step 1.** The induction groups charged circuits by either live count
  and one of three colors. A color deficit gives six classes without
  fixing the gain.
* **9.2, Step 2.** [`auxiliary_optima`](../TrimodularIP/Negative/ChargedOptimum.lean)
  gives equal primal and dual values, a signed split and price 30 on
  every circuit with positive packing weight. [Finite LP duality](../TrimodularIP/Negative/RepresentativeLaw.lean)
  gives a distribution on sign-compatible integral representatives.
  [`RepresentativeLaw.decomposition`](../TrimodularIP/Negative/RepresentativeLawVertex.lean)
  recovers the recession term and the coordinatewise expectation identity
  in the [manuscript](../../manuscripts/trimodular-ip/sections/negative.tex#L247).
  [`RepresentativeLaw.half`](../TrimodularIP/Negative/Averaging.lean)
  applies Markov's inequality to select one vertex retaining at least
  half the mass M at absolute price at most 60. The smaller count is
  then at most 30, so Step 1 gives M ≤ 2C₃₀. The [cover proof](../TrimodularIP/Negative/Cover.lean)
  uses `split_weight_by_law` and Proposition 4.1 to obtain cost at most
  1170M ≤ 2340C₃₀. The alternative `split_weight` in the same file
  minimizes absolute cost directly at the charged displacement.

## §10 · Positive gains

[Positive gains and local geometry](positive.md) · [Numerical checks](../reviews/independent-gains.md)

* **10.1.** [`positiveGainBound`](../TrimodularIP/Structural.lean) uses
  [`Positive.by_sampling`](../TrimodularIP/Positive/SamplingBound.lean)
  for Theorems 1.3 and 1.1. Independent draws use the site weights.
  Including collisions, pair and triple failure probabilities are at
  most (1+a)/W and (3+a+b)/W for exceptional mass bounds a,b and
  positive retained mass W. [A finite union bound](../TrimodularIP/Positive/OrderedSample.lean)
  gives N distinct sites with every ordered triple good when
  W > N³(3+a+b). Here N is the sample size, chosen to be the obstruction
  bound in 6.11 plus three.
  [Doubled readings](../TrimodularIP/Positive/Midpoint.lean) let all
  cheapest corners and listed units fit on [one patch](../TrimodularIP/Positive/TripleConflict.lean).
  [RetainedMass](../TrimodularIP/Positive/RetainedMass.lean) also proves
  the probability limits at the shrinking cutoff. Original weight M
  gives retained weight at least M − 2√M at δ = 1/√M. [Greedy finite selection](positive.md#alternative-finite-selection)
  is an alternative proof.
* **10.2.** Inward tight readings keep inactive rows as zeros. A weighted
  deletion estimate on this image space yields divergence even with
  varying dimensions. The [specialization](../../manuscripts/trimodular-ip/sections/positive.tex#L104)
  inherits integrality of t − s on the tight lattice. Without it,
  [t = s/2](../TrimodularIP/Issues/TangentIntegrality.lean) satisfies
  the premise with ε = 1/2 and C = 0, but enforcing t ≥ s loses all
  leaf weight. This tests only the weakened specialization. The sampling
  applications establish integrality.
* **10.3.** Leaf sum minus gain handles either anchor count.
  [`Certificate.classify`](../TrimodularIP/Positive/Classification.lean)
  evaluates the tight slack identity at the origin in thirds. The three
  units come from one upper position, one upper and one lower loose bound, or
  three loose lower bounds with multiplicities. The dominating form
  (a position, difference or triple sum) is nonnegative on the
  zero-height cone. The argument needs no sign on each summand.
  [All three cases](../TrimodularIP/Positive/ClassifiedRays.lean)
  exclude height two. A height-three ray forces the triple case.
  [`SiteFacts.group`](../TrimodularIP/Positive/Group.lean) keeps the
  full list in the absence of height-three rays, in particular for a
  single remaining site. A height-three witness ensures there are
  partners before invoking the six-hit cover in the pair-certificate
  case. [Direct triple domination](../TrimodularIP/Positive/Triple.lean)
  is an alternative in the presence of a height-three ray. Multiset
  extraction with constant 1/1728 yields a uniform real bound.
