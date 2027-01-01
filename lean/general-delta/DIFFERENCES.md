# Scope and proof variations

The [result index](PAPER.md) follows the revised 507-page manuscript in
reading order. Each row gives the exact Lean proposition checked against
its proof. The coverage column describes its hypotheses, encodings and
any strengthening. The links on the status column lead to independent
reviews of the statement. This note collects the main differences in
proof strategy and dependency order.

## Main results and their dependencies

* **[Theorem 1.1](PAPER.md#result-1.1)** uses the [labelled box solver](GeneralDeltaIP/AstraMain/Theorem.lean)
  already proved in this library. The proof applies Paper II, Lemma H.1,
  to the negated rational objective to handle improving kernel directions.
  It clears the reduced cost after this step. The pivot argument includes
  the empty pivot. The challenge covers arbitrary rank and a prescribed
  group label.
* **[Theorems 1.2 and C](PAPER.md#result-C)** share that box solver.
  The proof of 1.2 converts either form of input to the solver's format.
  The proof of C specializes the solver to the supplied basis of the
  subspace. The bound on its maximal-minor ratio already suffices.
  The manuscript uses C to prove 1.2. In Lean the underlying solver has
  an independent proof, so this reversal creates no circular dependency.
* **[Theorem 1.3](PAPER.md#result-1.3)** uses a table of incidence slots
  determined by the tree and the assignment of coordinates to leaves.
  For finite endpoints the [counter test](GeneralDeltaIP/AstraTree/Counter.lean)
  computes the width. With infinite endpoints the input provides the
  circuit bound. The [scheduler](GeneralDeltaIP/AstraTree/Progress.lean)
  chooses a ready join with the fewest input rows in total. A root that
  minimizes the budget witnesses progress in the proof. The algorithm
  needs neither a root nor a budget estimate and avoids doubling.
  The infeasibility guarantee includes inverted intervals. In the
  unbounded case the solver can optimize the original objective in the
  clipped box before returning a feasible point and the saved direction.
* **[Corollary 1.4](PAPER.md#result-1.4)** uses a box optimum as the
  center for clipping. The solver shortens the objective and constructs
  the slice transcripts with the original labels. It enumerates a
  containing range of readings and [computes the radix](GeneralDeltaIP/AstraBoxes/Radix.lean)
  as two plus the sum of the clipped widths. The bound on calls is for
  the pricing search on each slice.
* **[Theorems A and B](PAPER.md#result-A)** use the existing distance
  and regular recovery results. The binary program for B follows each
  coordinate from the root and recomputes its minor from the original
  matrices. Each edge column has a singleton TU block from the start.
  The star packing estimate uses the fixed parameter six. For bounded
  maximal-minor ratio, input shortening precedes this program.

## Structural arguments

* **[Section 2](PAPER.md#section-2)** obtains the two small bases in
  Lemma 2.4 by shortening flags. In Lemma 2.7 the program enumerates
  bounded lists of coordinate additions and minimizes triangular pivots,
  using finite-group shortening from Paper II for completeness.
  Lemma 2.9 applies the verified LP routine to a basis presentation.
* **[Sections 5–7](PAPER.md#section-5)** use finite uniform bounds in
  several sequence arguments. In Theorem 5.6 the kernel evaluates all
  3,432 minors by sparse Laplace expansion. The proof of 7.12 extends
  the binary argument to arbitrary finite fields using projective
  counts, weighted circuits and normalized paths. In 7.15 a large dual
  clique yields a cone over a grid directly.
* **[Sections 8–9](PAPER.md#section-8)** give both structural results
  and the timed searches of Theorems 8.9 and 8.10. The latter use the
  multigraph word-RAM programs of [Graph Minors XIII](vendor/README.md#graph-minors-xiii).
  The data retain subdivisions, loops and parallel edges. The
  [Jordan–Schönflies library](vendor/README.md#jordanschönflies-in-lean)
  supplies the plane theorem used in 8.11. The argument moves the pole
  by inversion and uses local connectedness at the rim. In 8.12 the
  proof joins two rectangular parametrizations along common sides.
  In 9.8 the finite incidence equations and cuts are derived from
  the drawing.
* **[Appendix D](PAPER.md#appendix-d)** uses explicit finite grids in
  D.9 and all equalities within a connected block in D.36. The uniform
  finite-path bound in D.38 depends on the border bound alone. It rules
  out an induced two-way infinite path by restriction to finite segments.
  The proof of D.41 therefore only needs to classify the empty family.
  [Claim D.40](PAPER.md#result-D.40) has a separate proof using a finite
  window around the interval.
* **[Sections 10–11](PAPER.md#section-10)** use rank and circuit tests.
  In 10.8 and E.C the argument separates the circuit pieces, then
  applies the two-shore rigidity result to each level set of a rational
  diagonal. The signing in E.B follows binary elimination with padding.
  In 11.1 the proof uses a common circuit for two functionals and extends
  the functional. In 11.3 the program takes a greedy basis, prioritizing
  private rows, before applying the existing block replacement.
* **[Section 12](PAPER.md#section-12)** draws on the table results of
  Paper II. For 12.4, two active coordinates encode a native variable as
  `(x, −x, 0)`. The proof clears the rational charges and restricts
  each sublist to one table at a time to prove its cost bound. For
  12.5 the algorithm uses mixed-difference prices. G.8 shows that they
  differ from the horizontal prices by a potential vanishing at the slots.

## Optimization and pricing

* **[Section 13](PAPER.md#section-13)** uses a lifted LP and
  multiplicative weights in the strongly polynomial program for 13.9.
  The separate proof of [M.5](PAPER.md#result-M.5) checks the round
  count and the settled-set Dijkstra traces. M.3 uses a single perturbed
  ternary LP. M.4 counts distinct sums of comparator changes. K.7
  derives the stronger impossibility of the specified fence by
  extracting disjoint negative returns.
* **[Sections 14–15](PAPER.md#section-14)** use the transversal and
  augmentation filtration results of Paper I. In 15.1 a rational
  Farkas alternative preserves the required comparisons of real rewards.
  The proof of 15.A uses the sparse certificate program. In 15.3 the
  first program constructs the list independently of the label data.
  A second program reads flattened function tables and the group data.
* **[15.4](PAPER.md#result-15.4) and [16.1](PAPER.md#result-16.1)** use
  component blocks with optional bounds on signed readings. The program
  [computes a redundant coordinate bound](GeneralDeltaIP/AstraPotentials/LimitCode.lean)
  from the input values. If a coordinate exceeded it, a
  [gap between absolute values](GeneralDeltaIP/AstraPotentials/Gap.lean)
  would allow an unbounded motion preserving feasibility. Lean checks
  that inserting the bounds preserves both the signed graph and all
  feasible points. Two-sided readings are lower endpoints and lengths.
  The table solver
  stores the terminals as `(−y₃, −y₁, −y₂)` and maximizes negated cost.
  The proof derives intermediate feasibility from the trace box and
  the inequalities on four finite values.
* **[16.2](PAPER.md#result-16.2)** handles rational exchange charges
  without requiring their denominators as input. Fixed-depth elimination
  gives a computable common scale from the size and order bounds.
  Clipping and compression then reduce the problem to the binary routine.
* **[Section 17](PAPER.md#section-17)** proves the three properties in
  17.10 and the higher-rank splitting conclusion using earlier lift and
  splitting results. An integral grid and the combinatorial
  Nullstellensatz give the width bounds without the margin condition.
  The proof of 17.11 expresses divergence by uniform thresholds.
* **[Theorem 17.3](PAPER.md#result-17.3)** uses induction on the sum
  of the group order and the number of attainable labels. The
  [cographic argument](GeneralDeltaIP/AstraPacking/CornerEstimate.lean)
  orders the membership patterns of the packed cuts by inclusion.
  This represents each terminal and private majority bit in one
  finite poset. A [sweep of separated strips](GeneralDeltaIP/AstraPacking/Sweep.lean)
  gives a uniform bound in place of the subsequence argument. The
  [prime case](GeneralDeltaIP/AstraPacking/Prime.lean) follows from
  the bound on words.
* **[Section 18](PAPER.md#section-18)** removes dependent rows in 18.1
  and recovers the component decomposition from the space in 18.2.
  The proof of 18.A uses signed copies and the earlier rounding result.
  The programs for 18.5 and 18.6 use fixed-depth Fourier–Motzkin
  elimination in the restricted LPs. They track the calls, including
  arbitrary choices among tied maximizers, as well as work between calls.

## Research records

The following notes refer to the accepted research records that preceded
the manuscript. Their metadata is pinned in [sources.json](sources.json).
The starting point was the [fixed-bound result](https://github.com/JonathanBodine/strongly-polynomial-lp/blob/314fc39a32930481696a0e547513b9f4892b1053/facts/a590f58fcafc01a3.md).
Use [PAPER.md](PAPER.md) for the corresponding manuscript numbers.

## Input, output and computation

* **Unlabelled special case.** [GeneralDelta](GeneralDeltaChallenges/Main.lean)
  is the integral maximization, full-column-rank version. The quantified
  tuple of row indices need not be injective. A repeated row contributes
  zero. An empty selection at rank zero has determinant one. The
  [rational equivalence](GeneralDeltaIP/Rational/Basic.lean) separately uses
  the trimodular rank-order convention, arbitrary rank and rational costs.
* **Uniformity.** [The unlabelled contract](GeneralDeltaChallenges/Main.lean)
  uses Paper II's deterministic, literal-free integer machine. The operation
  bound has base `m+n+2` and the bit bound also includes the encoded input
  width. Fixed constants can be absorbed in the degrees. The program and
  both degrees precede the dimensions. No effective dependence on Δ is claimed.
* **Infeasibility.** The answer asserts nonexistence of an integer feasible
  point. The [certificate equivalence](GeneralDeltaIP/Routes.lean#L16)
  verifies the two-bit infeasibility tag by running the same deterministic
  program again on the input. All four tags are considered. This convention
  differs from sending a transcript of the binary decisions or a derivation
  verifiable without running the solver. A theorem requiring such a transcript
  would need a further statement and proof.
* **Rational data.** The [extension](GeneralDeltaChallenges/Fractional.lean)
  handles rational bounds and costs by integral bounds, lineality removal
  and objective conversion. It also handles rank deficiency. Its conclusion
  is a bound on the arithmetic machine. No separate simulation on a bit
  Turing machine is proved.

## Reduction to pricing

* **8eb034986983d9e2.** The [lattice theorem](GeneralDeltaChallenges/Lattice.lean)
  retains the exact gcd and the corresponding normalized cap. The
  [implemented route](GeneralDeltaIP/Encoding/Short.lean) selects an actual
  row pivot and works with its determinant. The resulting congruence can
  be larger than the gcd quotient but has order at most Δ. The code uses
  Paper II's proximity theorem on the original rows, a closed window of
  radius `nΔ` and coefficient compression after replication. Zero objective
  is used for feasibility when the LP has an improving ray. The closure of
  the window and the minimum of one copy per label retain fixed coordinates.
* **9e0a563e0a7abc2f.** Pricing is stated for integral costs with unit
  denominators and finite tabulated labels in Paper II's equation format.
  Prices are minimized, with negation for the maximization problem. The
  binary-time bound uses dimension plus the encoded input width.
  [Normalization](GeneralDeltaIP/Normal/Basic.lean) clears a chart by the
  factorial of the cap. [The three versions](GeneralDeltaChallenges/Narrow.lean)
  are proved equivalent. These equivalences supply no solver for the
  unrestricted caps by themselves.
* **72704d8a4393e060.** A Bézout identity witnesses the primitive gain
  direction. [Halving](GeneralDeltaIP/Halving/Results.lean) uses the same
  blocking constants, including the factorials. For the geometric step
  [the proof](GeneralDeltaIP/SiteConvexity/) applies Carathéodory to
  site-price pairs, keeping both means exact and up to `r+2` sites.
  It maximizes the defect over feasible representations and breaks ties
  by squared weight norm. The source uses an affinely independent simplex
  of sites and squared site norm. The modulus stays `4(r+1)K K! d! a!`.
* **4970cce357ec2835(2).** The [intersection proof](GeneralDeltaIP/Intersection/)
  extends bases by splitting the saturated inclusion. The shared-minor
  estimate uses Schur complements and an absolute Laplace bound. This
  establishes the stated binomial coefficient without formalizing the
  general signed shuffle identity.
* **f3643ab20b20508c.** The [threshold variant](GeneralDeltaIP/Threshold/)
  eliminates the intercept and uses rational Farkas for each prescribed
  lower bound. [Bisection](GeneralDeltaIP/ValueSearch/) replaces direct
  maximization over a boxed dual. A repeated gain cannot create another
  violated cut. At most `(2NM+1)^r+1` iterations suffice per threshold,
  each using at most one restricted feasibility test and one factor price.
  [The full fiber procedure](GeneralDeltaChallenges/FiberPricing.lean)
  counts these rounds and records the thresholds and pin extensions.
  It assumes valid oracle functions and conformal splitting.
  [The restricted LP program](GeneralDeltaChallenges/PriceLP.lean) takes
  a seeded input with an index one and a rational one. A caller must supply
  these values, including on empty lists. In the [compiled procedure](GeneralDeltaIP/FiberCode/Results.lean)
  the request supplies both units. The restricted LP uses the index
  bound `2NM` on entry width. Each loop carries only the stored binary
  words or its final answer. The time bound includes the input width.
  [Objective compression](GeneralDeltaIP/FiberCost/Results.lean) allows
  arbitrary integral prices without computing their bit length in the loop.
  The reduction assumes a uniform solver for the relaxed equations. The
  [cap-one factor](GeneralDeltaIP/RegularPricing/Results.lean) builds the
  residue table and uses the equation program from Paper II. The number
  of gains and the modulus have fixed bounds. Their actual values, the
  label table, costs, targets and pins can vary between calls.
* **Comparison branches of f3643ab20b20508c.** The [program](GeneralDeltaIP/Supplied/)
  currently handles an independent TU comparison. It chooses a greedy
  pivot for the joint row space, scales the chart by the factorial of
  its cap bound and extends the comparison greedily from these rows.
  [Branch reading](GeneralDeltaIP/PanelRead/) uses integer division and
  clips gain targets to the binary range. These operations are exact on
  any branch containing a feasible word. For the other branches,
  [checking the original equations](GeneralDeltaIP/BranchCode/Validate.lean)
  before taking the best offer replaces a preliminary consistency test.
  Uniformity over different matrix sizes follows by contradiction. If
  each program and degree pair failed somewhere, a family of one failure
  for each triple would contradict the uniform family construction.
* **Guided variant of 9e0a563e0a7abc2f.** [The comparison](GeneralDeltaChallenges/KernelGuide.lean)
  is a full-row-rank TU matrix supplied on the original row labels.
  Its distance to the left kernel is measured over the rationals.
  The number of additional independent rows needed to reach their sum
  from the comparison has a separate bound. [The one-gain solver](GeneralDeltaIP/GuideProgram/Results.lean)
  uses a direct splitting proof. [The two-gain solver](GeneralDeltaIP/PortTree/Assembly.lean)
  uses only ordinary positive packing. [Arbitrary fixed gain bounds](GeneralDeltaIP/AllGains/Results.lean)
  use both ordinary and marked packing. The comparison promise is stronger
  than bounded binary distance.
  The conditional route via a guide finder makes no assertion about
  the existence of such guides at all caps.
* **0fb6a692a7955117 and 96c0c5cbac3e169e.** [The word statements](GeneralDeltaChallenges/WordSplit.lean)
  use the stacked minor condition and include ranks zero, one and two.
  The small-lift implication uses no deletions and only word supports.
  In the [bounded-union argument](GeneralDeltaChallenges/WordParts.lean)
  all parts are nonempty kernel words. Maximality is by number of parts.
  The exchange keeps this number by ensuring both updated gains are
  nonzero. The final count approximation needs a fraction strictly
  between zero and one. Only constant fractions and signs on each
  participating part are used. Producing the local rounding constants
  remains separate from the combinatorial argument.
* **b2d788c4b9fb8b26.** For a [single gain over TU equations](GeneralDeltaIP/SingleGain/Results.lean)
  a direct argument gives the enlarged maximal-minor bound as the splitting
  constant. A determinant expansion bounds the gain on primitive circuits.
  While the remaining gain exceeds this bound, remove one conformal
  circuit of positive gain, reversing the initial sign when needed.
  Take the entire remainder as the last piece. This avoids the general
  union-rounding argument. The [resulting solver](GeneralDeltaIP/RegularPricing/Single.lean)
  assumes an independent additional row with bounded entries, a bounded
  group and a target within the binary range. It uses no splitting witness.
  [General splitting](GeneralDeltaIP/AllGains/Results.lean) covers
  signed integral vectors in the TU kernel with a separate bound for
  each gain rank ceiling and positive stacked minor cap.

* **f3643ab20b20508c.** [Transfer](GeneralDeltaIP/DisplayTransfer/)
  takes any independent integral comparison matrix and auxiliary
  display. A bounded chart of the comparison controls branching, and a
  chart of the sum controls gains. A saturated basis is used only to
  prove [the minor and lattice bounds](GeneralDeltaIP/ScaledRows/).
  This avoids computing Hermite normal form. [Block pricing](GeneralDeltaIP/PairPricing/)
  uses two matrices with zero columns on the other side. It sets the
  off-block bits to zero, tries all complementary group targets and
  rejects candidates failing the original equations. This permits
  division with remainder in the pivot calculation even on empty
  fibers. [The mixed reduction](GeneralDeltaIP/PairPricing/Transfer.lean)
  assumes both factor algorithms and a total packing bound for each
  family. Conversion of the research displays and recovery of the
  comparison are separate problems.

## Stable-set pricing for signed potentials

* **bf92cd7b04c79e24.** The graph interface allows loops and stores
  inactive vertices. [Odd closed walks](GeneralDeltaChallenges/OddWalks.lean)
  certify the packing directly. [The radius argument](GeneralDeltaIP/MarkCount/)
  scales lengths to integers and uses one common radius for all centers.
  With shortest odd length `g`, the radii are `(g+t+1/2)/4` for
  `0 ≤ t < g`. Each interval count includes zero-length edges.
  A [finite average](GeneralDeltaIP/CheapBias/Average.lean) replaces
  the random choice. The iteration guards negative neighbors so that
  charges on the original edges remain valid throughout the proof.
  This gives the same [factor of sixteen](GeneralDeltaIP/WeightedGap/Results.lean).
* **bf92cd7b04c79e24 and 9407e3302e9db7fb.** The [stable-set LP](GeneralDeltaChallenges/StableLP.lean)
  includes explicit box bounds. Inactive vertices have upper bound zero.
  This handles isolated vertices and signed profits in the same program.
  Both edge orientations may carry mass. The [persistency statement](GeneralDeltaChallenges/StableCore.lean)
  fixes the ones and zeros of any optimal primal solution with compatible
  edge prices. The fractional core is saturated, and the extension and
  upper bound apply to all independent sets involved.
* **589fbe2d56f05a48.** The [numbered LP program](GeneralDeltaIP/FiniteLP/Results.lean)
  specializes Paper II's algorithm to a fixed matrix bit bound and the
  feasible bounded case. It clears the two solution denominators separately.
  Existence of certificates on arbitrary finite types uses reindexing.
* **Alternate proof of the branching guarantee.** The [walk LP](GeneralDeltaChallenges/WalkLP.lean)
  uses two parity states per vertex and a potential for each root.
  The dual routes integral flow after scaling. [A counting identity](GeneralDeltaIP/WalkLoss/Count.lean)
  makes twice the missed traffic equal to the scaled deficit.
  [Pruning](GeneralDeltaIP/ReachCode/) tests each arc for deletion
  and [subtraction](GeneralDeltaIP/PeelFlow/) removes a path at its
  bottleneck or finishes the current commodity. The proof needs at
  most one iteration per ordered state pair per root.
  This dispenses with a layered network, extraction of simple cycles
  and the reduction to at most one column per vertex in a sparse LP
  solution. The stronger sparsity conclusion for a supplied packing
  is outside this argument.
* **Pattern recovery.** [Reachability of bit states](GeneralDeltaIP/WalkPattern/)
  propagates the initial bit with the missed arcs marked. The same
  projected vertex can occur more than once. Every exact guess
  recovers the target's intersection with the touched vertices.
  Other guesses need only pass the independent-set test before
  recursion. [The list](GeneralDeltaChallenges/Shortlist.lean) uses
  the threshold `48r` to support later labelled recursion. Ordinary
  pricing alone would need only `16r`. When it has no live entry, the optimum on
  the core is exactly half its total weight.
* **Time bound.** The [ordinary optimizer](GeneralDeltaIP/ValueRec/Results.lean)
  uses polynomial time in the encoded binary input size for each fixed
  packing bound. The proof includes the cost of exact arithmetic and
  register storage. This is the interface needed inside the promised
  binary pricing problem. The stronger standalone graph algorithm
  with an operation bound independent of weight widths is outside
  this interface.
* **9407e3302e9db7fb.** [The labelled solver](GeneralDeltaIP/LabelRec/Results.lean)
  has the same binary time convention. It keeps one best ordinary
  representative for each feasible pattern on the guessed small set
  of vertices. All prices supported there change the profit of two
  sets with the same pattern by the same amount. Hence the representatives
  suffice to bound the profit of every independent set.
  [One LP](GeneralDeltaChallenges/Bid.lean) per guess of the two
  membership patterns replaces price-polytope vertex enumeration.
  It maximizes a linear expression in the price changes minus three
  times an upper bound on adjusted profit. The omitted terms are
  constant for that guess. Clearing denominators preserves the strict
  gap. In the zero-packing case a live branch would exhibit an odd
  walk, so direct candidates suffice without a separate TU algorithm.
* **e9417f2e9f05bbc7, binary reduction.** [The graph](GeneralDeltaChallenges/BinaryClauses.lean)
  includes one complementary copy per variable and possible second
  literal. Copies unused by a prohibition are leaves. Unary restrictions
  go into an availability mask. A bonus is attached to every
  original-complement link, including those at the leaves. The packing
  [proof by coloring](GeneralDeltaIP/ClausePacking/Results.lean) projects
  each odd obstruction to an unbalanced set of variables.
* **e9417f2e9f05bbc7, relaxation.** [A residual direction](GeneralDeltaIP/BoxGrid/Direction.lean)
  is zero at integers and halves, positive below the halfway mark of
  each unit interval and negative above it. Negation reverses this
  direction and integer translation preserves it. Thus both signs
  preserve all tight rows. Optimality and the separating price force
  the direction to vanish. This proves half-integrality of the
  optimizer directly, bypassing vertex decomposition.
* **e9417f2e9f05bbc7, domain.** [The bounded optimizer](GeneralDeltaChallenges/BoxPricing.lean)
  takes integral unary and signed pair bounds on one set of variables.
  Both the radius in unary and the global packing promise are explicit.
  A bound of twice the radius on a pair is redundant, so the array
  can store a missing inequality with that bound. [The LP](GeneralDeltaIP/BoxLP/Model.lean)
  uses repeated coordinates to store doubled unary inequalities.
  An empty branch can supply an arbitrary rounding center. [The
  resulting clauses](GeneralDeltaChallenges/BoxRounding.lean) still
  enforce every original inequality.
* **e9417f2e9f05bbc7 and f3643ab20b20508c, incidence input.**
  [The implementation](GeneralDeltaChallenges/ReadingProgram.lean)
  takes an independent integer equation matrix and right hand side,
  plus the transpose `A` of a grounded signed incidence matrix.
  The equation space is the kernel of the incidence matrix. Grounding
  means that every nonempty set of unresolved vertices has a reading
  with exactly one unresolved vertex. [Propagation](GeneralDeltaIP/ReadingPropagation/)
  computes `R A = I` with entries of absolute value at most one in at
  most one round per vertex. The rows of `I − A R` span the equation
  space. Computing the target of this projection gives a candidate
  offset `z`. For any binary solution `y`, we have `y = z + A x` with
  `x = R y`. Hence the number of readings suffices as the radius.
  [The reduction](GeneralDeltaIP/ReadingDecode/) includes the label
  and objective offsets. This is the capped input needed for the
  pricing theorem. The more general standalone problem with arbitrary
  rational translates, separate packing promises and no cap is outside
  this implementation.
* **f3643ab20b20508c, total packing.** Instead of expanding determinants
  along forests, [the detection argument](GeneralDeltaChallenges/Detection.lean)
  uses rank loss modulo two. Each of `p` disjoint unbalanced sets supplies
  an anchor forced to zero by vanishing internal readings. Assigning an
  arbitrary integer constant to each set yields even internal readings.
  The inverse evaluates all anchor values on integral readings, so the
  projection onto the internal coordinates has rank loss at least `p`.
  [Cap descent](GeneralDeltaIP/ReadingCap/Results.lean) gives `2^p ≤ D`.
  This is a single bound across all components.

## Cuts and signed comparison algorithms

* **b60f01630049dae8, Case 1.** [The cut program](GeneralDeltaIP/CutPrice/)
  keeps pinned coordinates and starts with a supplied mask. It makes
  the two projected equation spaces independent. Their direct sum
  contains the original space at distance equal to the cut order and
  has cap equal to the product of the two projected caps. The construction
  enumerates values on complementary rows using the existing panel
  program, replacing explicit enumeration of the affine slice of partial
  sums. There are no extra gain rows. Each group split gives two calls
  with the original group and at most half the original cap. The binary
  distance bound for each call grows by at most the integer logarithm of
  the current cap. [The induction interface](GeneralDeltaChallenges/CapRecursion.lean)
  does not assert an algorithm to find a cut or handle every sink node.
* **b60f01630049dae8, additional signed comparison variant.**
  The source uses positive replication for a binary distance promise.
  For a supplied signed comparison, we need an explicit signed
  representation after replication. [Subdivision](GeneralDeltaIP/PathSpace/Results.lean)
  gives each fiber the order of its new labels. Each internal vertex
  forces equality of two consecutive copies in the kernel. Summing
  along a path recovers the original reading. The same argument
  [modulo two](GeneralDeltaIP/PathGround/Results.lean) shows that the
  new signed matrix remains grounded.
* **Additional special case of the main IP claim.** When all but at most
  k rows are signed, the
  [automatic comparison](GeneralDeltaChallenges/SignedCore.lean)
  replaces exceptional rows by zeros and orients the other rows to
  choose independent columns. This orientation is TU and agrees with
  the signed matrix modulo two. The chosen signed columns are grounded.
  A full minor bounds the binary rank loss by the integer logarithm
  of Δ. Clearing k rows costs at most k in rank and k in rational
  distance. Thus the comparison is within `⌊log₂ Δ⌋ + 2k`.
  Its cap is at most Δ. To prove this, [the factorization](GeneralDeltaIP/SignedFactor/Results.lean)
  takes coordinatewise numerators in rational kernel vectors with
  specified nonpivot coordinates. This preserves signed homogeneous
  equalities and fixes zero and one. [Extending the pivot](GeneralDeltaIP/ExtendRows/Results.lean)
  shows its determinant divides a nonzero full minor of the input.
  [The solver](GeneralDeltaIP/CoreFind/Results.lean) applies to ungrounded
  signed rows and arbitrary integral exceptional rows with the original
  rank and determinant promises. This variant is local to this project.

## Splitting, lifting and width

* **96c0c5cbac3e169e and 0fb6a692a7955117.** The
  [lifting argument](GeneralDeltaIP/LiftInduction/Results.lean) assumes
  a TU equation matrix and an absolute bound on the full minors of the
  stack. It does not give the general ambient-space version of the
  small-lift result. After loss of rank we use a scaled presentation of
  the retained row space and allow the cap to grow to `d (d!)^a` for
  rank at most `a`. A supported integral preimage and a larger initial
  modulus preserve divisibility. [At full gain rank](GeneralDeltaIP/FullRestriction/Results.lean)
  there is no increase in the cap and the gains stay unchanged.
  [The scalar base case](GeneralDeltaIP/FirstLift/Results.lean) optimizes
  on a doubled TU box and advances by bounded increments.
* **0fb6a692a7955117, geometry.** A [slicing proof](GeneralDeltaIP/Flatness/Results.lean)
  gives the lattice point needed in a wide finite hull. This is weaker
  than the proportional box assertion in the record. For
  [interior recovery](GeneralDeltaIP/InteriorHull/Comparison.lean), take
  the maximum and minimum of an arbitrary linear form on the hull of
  the zero-residue gains. Perturb the given interior point by a small
  multiple of the difference of the two corresponding words, then
  optimize on the TU face. In a contraction toward the maximum, find
  a grid point congruent to this optimum modulo `2Q+1`. Interpolation
  supplies a word there. Advancing `Q` steps toward the optimum preserves
  residue zero. Comparing with the maximum and applying separation puts
  the original gain in the hull. This replaces repeated contractions.
* **0fb6a692a7955117 and 673fe9935ac51d77, thin unions.** Instead of
  averaging independent-support preimages, [dualize the packing bound](GeneralDeltaIP/PackingDual/Results.lean)
  and choose one [preimage of no greater cover cost](GeneralDeltaIP/ThinPacking/Obstruction.lean).
  Its nonzero coordinates have magnitude at least `1/d!`.
  A nonzero integral gain from a sufficiently small nonnegative lift
  would give a positive word of cover cost less than one. Flatness with
  a prescribed nonzero residue supplies such a gain if the width is large.
  [Positive packing](GeneralDeltaIP/PortTree/Assembly.lean) supplies the bound.
* **6817c13bc70d56ad.** The same cost argument applies to
  [marked circuits](GeneralDeltaIP/MarkedWidth/Small.lean). Flatness on a
  translated dilation hits a coordinate vector modulo the prime. Choose a
  coordinate on which the marking direction does not vanish. Multiplication
  by `d!` preserves the nonzero pairing. This argument needs no interior
  point or proportional box.
* **ca1729fc9f7fa12c and 7ad1f34543c455c8.** The [width transfer](GeneralDeltaIP/Centered/Transfer.lean)
  uses finite thresholds. The [centering proof](GeneralDeltaIP/TraceCenter/Results.lean)
  works in any TU extension whose real kernel projects bijectively onto
  the given kernel. The pinned signed tree gives one such extension.
  The [centered packing input](GeneralDeltaChallenges/Coupled.lean)
  combines existence of a suitable extension and the packing conclusion
  for a reorientation. It only needs labels modulo a common integer, a
  half-box margin, and a larger prime. The generic projection property
  alone is not claimed to imply the packing bound.

## Signed potential lifting and splitting

* **c37a88316448e158.** The [signed potential theorems](GeneralDeltaChallenges/Potential.lean)
  cover a regular kernel and any number of grounded potential components.
  Their packing parameter is the total across components. The mixed
  assertion with additional signed **flow** kernels requires its own
  pinning input. [The frame](GeneralDeltaChallenges/Frame.lean)
  uses two absolute minor bounds and row independence. It works even
  when the top rows form a proper sublattice.
* **Signs and distance.** An edge from a literal of height `-σ xᵢ`
  to one of height `τ xⱼ` reads `σ xᵢ + τ xⱼ`. Each reversed edge
  between the opposite literals has the same reading. Fixed literals
  have height zero. Edges between opposite literals permit double
  unaries. Our radius includes the final unary edge, so the source's
  distance `A` gives radius `A+1`. [Packing](GeneralDeltaChallenges/Mirror.lean)
  counts disjoint reversal-stable sets, each containing a walk from a
  nonfixed literal to its reverse. This is the negative closed-walk
  formulation. No conversion from an external graph library is assumed.
* **Zero pins.** [Quotient classes](GeneralDeltaIP/WireQuotient/Results.lean)
  meeting their reverse become fixed literals. Distinct such classes can
  remain distinct. Nonfixed fibers are connected, so their disjoint
  preimages retain the negative walks. [Integral compression](GeneralDeltaIP/SharpCompression/Results.lean)
  extends a saturated basis for the equations to one for the joint space.
  Its integral recovery matrix sends divisible compressed gains to
  divisible original gains. [Division](GeneralDeltaIP/PinLift/Divide.lean)
  first reserves a factorial to obtain compressed integer targets.
* **Filling the grid.** [The support argument](GeneralDeltaIP/ScaledFace/Results.lean)
  replaces the common denominator for all shares and the repeated
  contractions of a rectangular grid. Water filling is real-valued.
  For each objective a single [superlevel set](GeneralDeltaIP/LayerCake/Results.lean)
  suffices on the best sheet. The regular block contributes one more
  unit to the uniform support factor. Perturbing in the difference of
  two extremal word lifts leaves half the lower margin. Flatness,
  interpolation and one exchange then recover the contracted interior
  target. A multiple of this factor is chosen before the interior
  rescaling. This proves the lifting conclusion without asserting a
  bounded-denominator decomposition of every lift.
* **Bounded unions.** The [height bound](GeneralDeltaIP/UnitHeight/Results.lean)
  and [positive terminals](GeneralDeltaIP/UnitPeaks/Results.lean) use the
  integral all-ones argument of b2d788c4b9fb8b26. We bound distances
  directly in the literal graph by growing the set of reachable centers.
  The [cover](GeneralDeltaIP/PaddedCover/Results.lean) uses at most
  `2+14q` sheets. These constants serve existence proofs only.

## Signed flows and mixed systems

* **66a15daa2253afa3.** [The feedback statement](GeneralDeltaChallenges/SignedPairs.lean)
  uses a topological order on the two states per vertex after deleting the
  two states of each exceptional site. Packing counts disjoint bad sets
  closed under reversal, as in the potential argument. An edge index
  distinguishes parallel occurrences. The [proof](GeneralDeltaIP/PhysicalFeedback/Results.lean)
  is assembled from the graph arguments below.
* **df2bc06d374d7e93.** [Private displays](GeneralDeltaChallenges/Wings.lean)
  specify independence by closure of the private kernel under restriction
  to each owner's coordinates. A native column is a singleton block with
  no private equations. The links need only contain the pair exports
  that actually occur, with the required polarity. The implementation
  of part (b) starts after restricting to a word of bounded packing.
  [Merging pieces at one site](GeneralDeltaIP/PieceBound/) gives a degree
  bound of 6c in place of 4c. [Ordered switching](GeneralDeltaIP/OrderedBalance/)
  bounds twice the number of unsatisfied edges by the boundary imbalance
  plus four times the degree bound times the deletion count. This does
  not give the sharper numerical estimate of part (a).
  [The witness argument](GeneralDeltaIP/WingSwitch/Count.lean)
  switches the pieces of a word and its complement together. It charges
  each nontrivial block to the packing bound or to one of three prices.
  We pin a single global signed row sum by integral duality and use
  [fundamental circuits](GeneralDeltaIP/ExportRegular/) for the final
  regularity test. The graph bound is supplied by `Flow.physicalFeedback`.
* **b2d788c4b9fb8b26.** The [direct sum](GeneralDeltaChallenges/Parallel.lean)
  is expressed by a real kernel closed under projection and the two
  rational equation spaces on complementary coordinates. This avoids
  choosing a particular order of the blocks. The splitting reduction
  permits unsaturated equations with the stated raw minor bounds.
  Bounded packing descends separately to both projections, so no
  reassignment of maximum parts is needed. Translation from particular
  input formats to these presentations and their algorithmic recovery
  are separate tasks.

## Graph arguments for physical feedback

* **6b164578f2fd5c33 and 66a15daa2253afa3.** We use the earlier
  bramble theorem directly to obtain [ordinary vertex feedback](GeneralDeltaIP/DirectedFeedback/)
  instead of reducing to an arc deletion bound. A nonempty set with
  successors inside it witnesses a cycle. The [critical-region proof](GeneralDeltaIP/CriticalStep/)
  uses physical supports of these sets and works inside every induced
  region. On a single sheet, a successor permutation on a minimal live
  set gives one binary word, including for indexed parallel edges.
* **f21fd8bb0e0ca481.** Every member of the cluster used here is already
  strongly connected and stable under sign reversal. Inside one member,
  [a first conflict](GeneralDeltaIP/NegativeTrail/) gives a physically
  simple segment whose sites contain a negative walk. Removing all
  members it touches lowers the remaining packing budget by one.
  This gives the high-transversal path without a restart argument or
  pairwise intersection hypothesis. [Pairs of intervals](GeneralDeltaIP/MarkIntervals/)
  then give marks. The linkage step reuses the earlier set form of
  Menger's theorem.
* **a7f0adabc2672f75, rounding.** [A partial successor bijection](GeneralDeltaIP/LooseCover/)
  replaces the fractional optimization. When the unused terminals
  differ on the two sides, [peel a vertex lacking a predecessor](GeneralDeltaIP/AlignHoles/)
  and move its hole to its successor. At most twice the requested
  order of terminals is retained. Starting with the resulting
  permutation, [separate the odd remnants](GeneralDeltaIP/OddRemnants/)
  and match all but one state in each. The remnants project to disjoint
  supports of negative walks. This proves the same lower bound for
  physically disjoint paths. It treats one request at a time.
* **a7f0adabc2672f75, dense contacts.** Maximize the sum of integer
  row and column prices subject to the edge inequalities. A deficient
  set for Hall's condition on tight edges would allow an improvement
  by one unit on each deficient row, offset by the neighboring columns.
  [Symmetrizing prices](GeneralDeltaIP/Assignment/) gives integer
  times for doubled costs. This avoids averaging flows and proving
  fractional optimality. The [earlier relative minimality proof](GeneralDeltaIP/TimeChoice/Replace.lean)
  is used inside the union of the chosen primary linkage and the
  secondary reference graph. Every step in a replacement is free or
  was already used, so [the same prices work](GeneralDeltaIP/TimeChoice/).
  The positive and negative restrictions preserve relative minimality
  by [splicing paths](GeneralDeltaIP/ClipMinimal/).
* **a7f0adabc2672f75, constants and anchors.** The reference threshold
  for [dense contacts](GeneralDeltaIP/ContactReduction/) is fixed.
  The number of exceptions can depend arbitrarily on the requested
  order. For a linkage of order m between n and 2n, discard at most
  3m references for jumps or zero contacts. There are at most
  2^m possible contact sets on each side. This gives larger bounds
  than the probabilistic estimates. We reuse the earlier
  [selection and port access proofs](GeneralDeltaIP/FenceBridge/)
  with the square fence theorem of d9a0267ba8897517.
  [Robustness](GeneralDeltaChallenges/TrackContacts.lean) counts
  paths outside the center after a deletion, omitting the explicit
  head and tail paths of the source. The fence loses at most 78
  columns per deleted site while the center exists.
* **a7f0adabc2672f75, first and second rounds.** All departures use
  the original reading on their own segment. The
  [common exterior graph](GeneralDeltaChallenges/Segments.lean)
  forbids arrivals at a forward state and departures at a reversed
  state of any selected segment. [Each return](GeneralDeltaIP/PlainReturn/)
  therefore closes to a negative walk using the undirected lift
  of its home segment. The paired supports are physically disjoint.
  This eliminates the protected middle blocks, positive cycles and
  second round. The [forced fence](GeneralDeltaIP/ForcedBoard/Results.lean)
  uses only the negative packing bound at this step.
* **66a15daa2253afa3, exterior matching.** We use states at physical
  sites for the two port classes. [Expose a new hole](GeneralDeltaIP/PairExchange/)
  by exchanging alternate pairs, then [interpolate](GeneralDeltaIP/BalancePorts/)
  between two matchings. Up to twice the negative packing bound in
  defects can come from the two original matchings. This avoids
  generic skew ranks, Pfaffians and incidence subdivisions.
* **66a15daa2253afa3, closing the network.** The
  [ordered tracks](GeneralDeltaIP/OrderedTracks/) adapt the earlier
  fence proof's left and right shifts. [Eight positions per group](GeneralDeltaIP/Lanes/Basic.lean)
  allow one labelling invariant under a consecutive swap, reversal
  and half-swap. A topological numbering [cannot increase around each group](GeneralDeltaIP/NetworkBound/Closure.lean).
  This gives disjoint cyclic sets and uses the sum of the two packing
  bounds. We do not need to exhibit the orbit of each binary word.
* **f6f423bc860a5432, network existence.** The [protected rectangles](GeneralDeltaChallenges/ReturnPanel.lean)
  retain only the top roots in their first row. Thus the reversed
  outgoing trips may use the rest of the same cells. For a failed
  linkage, the [states reachable after separation](GeneralDeltaIP/ClearApproach/)
  form a sheet. We can use ordinary directed feedback there.
  [Choose a column](GeneralDeltaIP/SpareColumn/) avoiding all these
  deletions at once, and take two walks in the surviving component
  between opposite readings of its ends. It suffices to use the
  [first visits](GeneralDeltaIP/EarlyVisits/) to the rectangles.
  Either walk can return to a start through an earlier clean strip
  or along the spare column itself. This contradicts acyclicity on
  a reachable sheet. No bound on the number of repeated visits and
  no auxiliary gains are required.

## Positive circuit packing

* **dbd288d9da11b0cd and 673fe9935ac51d77.** The directed packing
  argument uses `GroupOptimization.Elementary.unrooted` from the earlier
  release. It only needs the existence of a tower height. It does not
  assert the numerical height in the newer research record. A nonempty
  finite set with an internal successor at each vertex stands for a
  cycle, possibly together with extra vertices. [Shrinking](GeneralDeltaIP/LiveCore/Results.lean)
  yields a strong set. Instead of summing over all surviving strong
  components, [separate one component from the rest](GeneralDeltaIP/Heavy/Hitting.lean)
  and apply the induction bound twice.
* **673fe9935ac51d77, local estimates.** [For columns of boundedly many types](GeneralDeltaIP/RareTypes/Results.lean)
  every admissible support uses a type with at most `k` available copies.
  Otherwise we could simultaneously choose `k+1` disjoint replacements.
  For potentials the [bound on total increase](GeneralDeltaIP/OrderPacking/Results.lean)
  sums over comparable pairs of extrema. Unordered pairs need no charge.
  A single equivalence class is allowed. For the trace estimate,
  [round once on the whole coupled system](GeneralDeltaIP/TracePacking/Bound.lean)
  after filtering by the sign at a single coordinate. This replaces
  separate lifts on the two sides. [A greedy selection](GeneralDeltaIP/RegionCover/Results.lean)
  of smallest occupied regions replaces the transversal proof for subtrees.
* **6727bf99e42a6194 and 3a9b6f92d000eea0.** [The signed tree](GeneralDeltaIP/SignedModel/Results.lean)
  uses Paper II, Theorem 5.1. It has rank-at-most-five matrix displays,
  allowing `3^5` oriented column types from independent rows. This avoids
  needing the sharper count from a parallel extension of R10.
  [The joint system](GeneralDeltaIP/JointSystem/Results.lean) uses
  Paper II, Lemma 5.3. To handle nonunique trace lifts, choose a largest
  set of auxiliary positions that can be zeroed while preserving every
  projection. Any remaining ambiguity would allow one more such position.
  [The resulting extension](GeneralDeltaIP/SignedModel/Pin.lean) retains
  exact readings over the integers and the reals with the added pins.
  These arguments do not assert the full proper-interface properties or
  the algorithms of the newer records.

* **673fe9935ac51d77, pinned sides.** A side can transmit a nonzero
  signal without using an original coordinate. The [transfer condition](GeneralDeltaChallenges/Ports.lean)
  permits reversible corrections to the total trace. On a side without a
  private positive word, reversibility forces every positive realization
  to use zero original coordinates. The [unit bound](GeneralDeltaIP/PortTree/Small.lean)
  uses Paper II's conformal extraction and the determining entry of a
  ternary trace. [Projection](GeneralDeltaIP/PortTree/Project.lean)
  then uses faithfulness of the pinned *whole* tree. The order proof uses
  comparison in every admissible potential to define its preorder.
  The matrix argument uses a row basis and the graphic argument allows
  signed transfers at a shared position.
* **7ad1f34543c455c8, partial results.** Positive and negative values
  separately have distinct nonzero prefix labels in a disjoint family.
  This gives a bound strictly below twice the group order. The same
  argument improves the bound for [small low supports](GeneralDeltaIP/MarkedTypes/Results.lean).
  [Marked cycles](GeneralDeltaIP/MarkedGraph/Results.lean) use the exact
  subgroup conclusion of Paper II, Theorem 1.3, avoiding repeated switching
  on strong components. The [height proof](GeneralDeltaIP/HeightSeparation/Step.lean)
  makes progressively smaller perturbations in place of choosing weights
  from a finite grid.

## Marked packing variants for 7ad1f34543c455c8

* **Localization.** [Conformal decomposition](GeneralDeltaIP/Atoms/Results.lean)
  is on the full lift. An atom is ternary with no proper nonzero kernel
  restriction. A zero boundary trace lets the two private restrictions
  split. The [induction](GeneralDeltaIP/Localization/Results.lean)
  counts active words with disjoint original coordinates. It adds at
  most three positions to a boundary at each descent. The common
  interior point is retained throughout. [Products of packings](GeneralDeltaIP/ProductPacking/Results.lean)
  give an explicit alternative between two bounds with factor four.
* **Arm models.** Each side retains the global equation matrix and
  controls only its own binary coordinates and pins. [Gluing](GeneralDeltaIP/DeviceReduction/)
  uses the signed joint equations. A singleton uses a three-column
  device. [Reserving indices](GeneralDeltaIP/Reserve/Results.lean)
  needs at most `g * 2^g` indices for a group of order `g`.
  [Transfer tables](GeneralDeltaIP/TableReduction/Entry.lean)
  record finite sets of tags. Finiteness follows because two lifts
  agreeing on all binary coordinates and their trace differ by a
  private motion of value zero. Resolving the high directions into
  one or two root directions gives a linear price on their subgroup.
* **Graphic case.** A [balanced matching](GeneralDeltaIP/BalancedMatchings/Results.lean)
  can use a position once as a source and once as a target. At each
  slot the low positions share one lane. If the deletion bound is `k`,
  all high transfers can use a common surviving number out of `k+1`
  copies. [Realization](GeneralDeltaIP/LaneRealization/Results.lean)
  uses a budget of `3*(k+1)`. This handles cancellation within a lane
  explicitly.
* **Matrix case.** The imported tree gives rank at most five with
  short slots. [The proof](GeneralDeltaIP/MatrixTables/Results.lean)
  selects an atom with at most six slots. This uses the rank guarantee
  in place of the source's argument by ten column classes up to sign.
  The class count alone would not give the rank bound.
* **Cographic case.** [Selecting a threshold](GeneralDeltaIP/CornerReduction/Results.lean)
  with nonzero total value avoids proving that the original projection
  already is a cut. [The local menus](GeneralDeltaIP/CutReduction/)
  separate singleton linear prices from the residual choices on the
  low corners. The earlier [local transversal](GeneralDeltaIP/LocalTransversal/Results.lean)
  is used from both ends of a lattice interval. A critical implication
  class is one whose switch changes whether a nonzero value can be
  attained. This is narrower than changes in either signed maximum.
  [Clipping](GeneralDeltaIP/CriticalSpacing/) preserves a nonzero
  difference of two witnesses by making identical choices away from
  the changed class.
* **Finite bounds.** [Critical representatives](GeneralDeltaIP/CriticalCover/Results.lean)
  control all critical pairs up to a uniform additive error. Place two
  [safe thresholds](GeneralDeltaIP/SafeThresholds/Results.lean) around
  each representative and keep every endpoint, even for overlapping
  windows. Each [gap](GeneralDeltaIP/ShortGaps/Diameter.lean) containing
  a critical vertex lies inside a bounded window. Summing over pairs
  of useful pins gives the mass bound. This avoids passage to
  subsequences and merging clusters.

## Structural arguments

* **031b97f566ba64f9 and e001c5d5dcba9a11.** The binary reduction uses all
  integral points. Raw reductions of arbitrary integral displays are kept
  separate. The [cut estimate](GeneralDeltaChallenges/Structural.lean)
  includes divisibility by the full power of two from projected rank loss.
  Corresponding-minor statements keep track of changes from fresh saturation.
* **d5d55a08595b44fd and 2adcffdd0703a29d.** The project specializes to
  characteristic two. The triangular argument uses lattice indices and
  adapted bases. The [stability proof](GeneralDeltaIP/Lipschitz/) adds one
  generator at a time and uses duality for the reverse inclusion.
  [The regularity test](GeneralDeltaIP/Triangular/) uses the earlier TU
  criterion. The proofs here do not cover every prime, all the additional
  characterizations in the records, or an algorithm to minimize list length.
* **c388fcad589b5103 and 3c3fa9d82f1120de.** Gluing uses TU signs and the
  earlier parity results. The [nested repair](GeneralDeltaChallenges/Restore.lean)
  applies the distance factor once to the specified binary constructions.
  The [order-one compression](GeneralDeltaChallenges/One.lean) gives a
  rational minor unconditionally under its TU shore hypotheses. For order
  two the [exposure statement](GeneralDeltaChallenges/Exposure.lean)
  requires an actual chart, TU augmentation and exact binary readings.
  [The energy estimate](GeneralDeltaChallenges/Energy.lean) assumes the
  signed determinant bound. The construction producing it is separate.
* **8714688ae8ac4533.** The component argument charges nonregular parts
  against the cross-disjoint length by induction on a remainder. The
  [restoration reductions](GeneralDeltaIP/Three/Assembly.lean) prove
  equivalences. The [uniform comparison](GeneralDeltaIP/Comparison/Consequences.lean)
  gives each restoration conclusion directly, ignoring the extra minor hypothesis.
* **c9bda9ed600fb6d0.** Finite replacement keeps sets of residual
  column sets after eliminating the private rows by
  [Schur complements](GeneralDeltaIP/Schur/). This replaces the signed
  Laplace data of the source. The [profile](GeneralDeltaChallenges/Profile.lean)
  also records the comparison information needed for the minimum sum of
  the two codimensions. The resulting family has uniformly bounded smaller
  shores at each cut order. The existence of a nearby regular space and
  a polynomial-time procedure to find one are distinct goals.
* **Widths, grids and cliques.** The rooted layouts allow empty leaves and
  count cut order without an extra one. Grid size counts unit squares,
  giving one more vertex along each side. [The lower bounds](GeneralDeltaIP/Grid/Bounds.lean)
  count mixed lines using partial gradients. [Grid exclusion](GeneralDeltaIP/GridMain/Results.lean)
  and the [excluded-clique estimate](GeneralDeltaIP/Comparison/Results.lean) are proved.
  A [cell model](GeneralDeltaChallenges/Clique.lean) needs only the marks
  and comparison used by the argument. The project uses the no-device
  special case of the join bound and just the distance assertion for
  excluded cliques. The extra partition and recovery conclusions of the
  research records have separate content.
* **bb3d02e0cd8b4bb3 and 1c29a409301fa7a7.** The
  [orientation](GeneralDeltaIP/FlagTangle/Results.lean) uses inclusive
  order L and the sharper two-cut threshold from the second record.
  A previous bound A is only needed for lower-count minors of the given
  space. The two connectivity steps are separate implications.
* **0cd950cacba72db5.** The [order-one partition](GeneralDeltaIP/BlockOne/)
  uses fibers of a map on the label set, permitting empty fibers.
  [Clearing](GeneralDeltaIP/BlockClear/Results.lean) retains zero slots.
  A [simplified center](GeneralDeltaIP/BlockSimplify/Results.lean) drops
  them and repeated labels and gives a genuine minor up to a bijection.
  The three-label case uses the elementary rank and corank bound of one.
* **797f88af868d169d.** The [staircase](GeneralDeltaIP/BlockStair/)
  keeps a final exterior label as a reference. Adjoin one row that is
  one on the surviving exterior and zero elsewhere. Pin the reference
  in [every layer](GeneralDeltaIP/BlockChain/Levels.lean). This subtracts
  its entry from every chosen exterior reading, so the diagonal entries
  are one and the entries from later rows vanish. This removes the
  thinning to a common retained bit. The two spaces are nested and
  the sum of codimensions is at most one. Thus a free family has size
  at most 2^(f + 1). [Selecting the sides](GeneralDeltaIP/BlockSelect/)
  uses supermodularity of section ranks for the dual inequality.
  [Replacement](GeneralDeltaIP/BlockReplace/) compares both spaces
  through a common larger space.
* **98c6ed174daf279d.** The [order-one bound](GeneralDeltaIP/BlockRestoration/)
  is 2 · 2^(f + 1) + 4δ(C). It uses the previously proved
  [nested expansion](GeneralDeltaIP/Restore/Basic.lean) for the good
  blocks.
* **0cd950cacba72db5.** For the [order-two partition](GeneralDeltaIP/WingTwo/)
  we prove exposure without first maximizing the number of live labels.
  Under uniform failure of exposure, [basis exchanges](GeneralDeltaIP/WingPath/)
  separate the two classes of readings, and [three-connectivity](GeneralDeltaIP/WingSingleton/)
  makes each a singleton. [Creating a new live label](GeneralDeltaIP/WingLive/)
  then contradicts the singleton bound in the new chart. The proof tracks
  the actual supplier for each triple when replacing a union of blocks.
* **98c6ed174daf279d.** The [order-two step](GeneralDeltaIP/WingRebuild/)
  starts from the three-connected partition produced here. To choose
  groups to pin, [maximize their number](GeneralDeltaIP/WingPin/)
  subject to a bound by the dimension of the span intersection.
  Submodularity then gives the marginal rank inequalities for the
  remaining groups. This avoids choosing a basis for the intersection. The inclusive order
  budget is 10(2n + 2)², where n is the first forbidden linked size.
  [Marker copies](GeneralDeltaIP/WingRetain/) can use suppliers in the
  deleted region because they are read before the projection. The
  [two expansion stages](GeneralDeltaIP/WingRegroup/) share one cost.
  The [linked-block bound](GeneralDeltaIP/CellRoute/Results.lean)
  discharges the hypothesis of this reduction.
* **f3ce14c3d5be2631.** The local statement specializes to the partition
  used in order-two restoration. The cut test transfers first to the
  full center and then to its pruned projection. [Thinning](GeneralDeltaIP/MarkThin/)
  accumulates one violating shore at a time. A [free star](GeneralDeltaIP/MarkStar/)
  is converted to a triangle by gluing the dual to the binary space of
  a tetrahedron and taking the dual again. This replaces the signed
  determinant argument. [Reassembly](GeneralDeltaIP/MarkLayout/) is
  a common linear preimage followed by intersection, so its distance
  bound also holds for degenerate panels. The [exterior proof](GeneralDeltaIP/MarkGraphStep/Results.lean)
  combines the regular specialization of part 2 of 97f21b1fef5f38c4 and
  30cf0068c35c12f5. The argument does not use part 1 of 97f21b1fef5f38c4.
* **97f21b1fef5f38c4.** The marked space is already regular. The proof
  works with this space unchanged, so the permitted cost of twelve is
  unused. [Partial contraction](GeneralDeltaIP/MarkLink/) uses submodularity
  on overlapping covers. [Order on the other shore](GeneralDeltaIP/MarkOrder/Results.lean)
  follows by comparing rank losses. We establish simplicity first and
  [round the marks](GeneralDeltaIP/MarkExact/) while preserving both ranks.
  For eleven or more labels, the earlier Lean decomposition and the
  exceptional-piece theorems [give a graph](GeneralDeltaIP/MarkClassify/).
  In the cographic case, [the two sides of the cut](GeneralDeltaIP/MarkBond/)
  have internal edge sets of order at most two. At least one side has
  four internal edges, forcing the other to be empty. Simplicity then
  identifies the center of the star.
* **30cf0068c35c12f5.** We keep the original graphic triangles throughout.
  [Hall's theorem](GeneralDeltaIP/MarkAnchor/) supplies distinct corners
  witnessing their votes. For stars we use the actual centers. We
  [maximize the base](GeneralDeltaIP/MarkPool/) under a combined bound
  on the vote count and the boundary slack. The separator proof uses
  [one extra terminal](GeneralDeltaIP/MarkArms/) for the common hub.
  A [strict majority](GeneralDeltaIP/MarkLarge/) of surviving witnesses
  suffices for the earlier bramble path lemma. This avoids tracking an
  explicit bound on the number missed by the large component.
  The earlier [comparison lemma](GeneralDeltaIP/MarkOrder/Select.lean)
  gives homogeneous triples of positions. [All three path patterns](GeneralDeltaIP/MarkTrack/)
  use groups of three marks, even when fewer suffice. We directly pin
  edges within connected sets. Independent vertex potentials extend
  after each group's values are shifted to vanish at the common hub.
  [Dualizing the panel](GeneralDeltaIP/MarkDualPanel/) exchanges deletion
  and contraction without changing any retained labels.
* **30519e9b18a02b97.** The [small-cell proof](GeneralDeltaIP/CellBound/)
  works in the kernel polarity and starts from the cells provided by
  the clique model. To prove minor closure it eliminates the public
  pairs contributed by discarded labels. For cells of size at most
  three and at least six total labels, connectivity leaves private
  codimension at most one per cell. A [single private bit](GeneralDeltaIP/CellLocal/)
  then suffices. The remaining small ground sets use the rank bound.
  This avoids the more general graphic realization and the conversion
  of an arbitrary pair join into a cell model.
* **327c5c229e4aa599 and e627cf083bef6f0d.** To lift a projection
  without rank loss, complete its binary rank with private coordinates
  and pin them. Duality handles the other operation. The two-star
  interface asks for a long column equal to the sum of the leaves
  with either central bit. Additional basis coordinates can first be
  pinned. The [border determinant](GeneralDeltaIP/CliqueDet/Results.lean)
  follows by elimination and a Schur complement. In the finite palette
  argument the difference between a determinant and a fixed multiple
  of the preceding determinant recovers a nonzero geometric factor.
  Consecutive determinant pairs therefore determine their indices.
  This replaces the limiting argument. The seven-column obstruction
  adapts the earlier private Fano argument in `Matroid/R10R12.lean`.
  The proof uses the coarser flag bound 2D − 2. Points involved in
  affine dependencies are represented by missing singleton indicators.
* **a33276ecb9e4e47d and a012521217e24e94.** The [fresh region](GeneralDeltaIP/PairDetach/Results.lean)
  is split off at once. Induction on unions of intersecting elementary
  supports replaces a path through individual components. The
  classification of physical readings is used only after all marks
  are active. A residual is evaluated on a lift and vanishes on the
  grouped section, so no quotient type for exterior words is necessary.
* **cf55cfa26d6f5871.** For [exposure](GeneralDeltaIP/GroupExposure/Results.lean)
  we maximize the pins preserving the order guaranteed by the linking
  theorem. If a nonzero word survives all pins and vanishes on the pure
  positions, physical injectivity supplies one more pin. Submodularity
  shows it preserves the order. This avoids quotienting by a common
  kernel. Minimization can keep the group index type and the code fixed
  since exchange preserves both.
* **0292463b7de45845.** We delete a single minimal unpaired reading.
  All pairs on that subset remain available, which lets us restore its
  zero parity by pinning the subset and adding back pairs. For repeated
  copies, [dropping one copy](GeneralDeltaIP/SignalSplit/Results.lean)
  produces a witness disagreeing only there. Summing the witnesses
  for a repeated type gives an odd parity contradiction after inactive
  types are excluded. This bypasses the choice of independent differences
  in the source. The opening keeps the original labels. Its rank bound
  applies to every projection disjoint from the nonzero pure positions.
* **84e101c8f6f31453.** [Enlargement](GeneralDeltaIP/GroupOpen/Enlarge.lean)
  is stated using pair generation, equivalent to the elementary-word
  bound by [the pair criterion](GeneralDeltaIP/PairGeneration/Results.lean).
  The application to clique potentials intersects the enlarged dual with
  the even part to retain the constant potential. The public repair
  theorem gives bounded codimension in joint row coordinates. It does
  not itself construct cells through a sequence of contractions.
* **b6a695effce9cf85.** We keep every original label when restoring
  contractions. A pinned position has zero value on the comparison
  space, so it can keep its cell when released. The comparison space
  then costs at most one more dimension. For a cell after refinement
  we use the coarser bound 2^(b+2) on the number of specified edges,
  counting distinct binary functionals. This replaces the binomial
  bound in the source. Only a bound depending on b is needed.
* **81e2086f36aea9e3.** We [minimize the dimension](GeneralDeltaIP/TerminalPick/Results.lean)
  of the intermediate space directly. Each component supplies all of
  its words as markers, including zero and repeated readings. If a
  nonspanning cut had order at most two we could group the lost pieces
  within their parents and decrease dimension. This replaces the
  iteration of aggregate lists. [Simultaneous readings](GeneralDeltaIP/CliqueTogether/Results.lean)
  follow by appending a reading as one bit and using detachment.
  [The refinement](GeneralDeltaIP/TerminalDecompose/Results.lean)
  retains the prescribed terminals before forgetting their names.
* **109c321523cfdbd6(1).** [The column model](GeneralDeltaChallenges/TerminalAmbient.lean)
  holds the designated clique on the public side of each cut and
  treats repeated physical columns as one point for the drawing.
  A drawing only asks for injectivity on the span and correct values
  at the specified terminals and columns. It permits unused extra
  vertices. [Linking](GeneralDeltaIP/TerminalLink/Step.lean)
  uses submodularity and deletion or contraction in place of the
  exchange-path proof. Keeping the original rank target makes the
  final contraction span modulo the public subspace. The argument
  [at one extra rank](GeneralDeltaIP/TerminalNear/Results.lean) works
  for any number of terminals at least four. For a rank-three
  interface the proof uses component witnesses in place of normalized
  basis paths. A zero reading can use the empty list. The two
  prescribed nonzero endpoint bits force a genuine nonzero line
  for every pair of distinct terminals.
* **109c321523cfdbd6(1), graph tools.** The [matching proof](GeneralDeltaIP/TerminalMatching/Results.lean)
  uses Mathlib's finite Hall theorem on closed neighborhoods with the
  starts removed from the possible targets. Following the assignment
  gives disjoint connected fibers for all starts or a deficient set.
  This replaces the flow construction for the path counts used here.
  The [parity argument](GeneralDeltaIP/TerminalParity/Results.lean)
  works with directed choices, allowing one direction to be removed
  while keeping the other. We keep the original vertex type during
  contraction and use the sum of the two bits at the surviving vertex.
  A degree count and leaf induction replace an explicit rooted forest.
  With three marks we use the bound of three odd roots immediately.
  Even parity gives four, but three already contradicts pair generation.
* **109c321523cfdbd6(1), triple reduction and small sides.** We
  [add the entire triangle plane](GeneralDeltaChallenges/TerminalTriple.lean),
  including zero. Column sets merge any duplicates. We prove the
  invariant after one replacement by restoring the triple to a side
  that spans the plane, which avoids a history of changed labels.
  [The projection](GeneralDeltaIP/TerminalPivot/Basic.lean)
  is an endomorphism on the old ambient type. Its kernel on the
  relevant span is the chosen line. [The final terminal projection](GeneralDeltaIP/TerminalTip/Results.lean)
  changes the public subspace, so it has its own preservation theorem.
  The [small-side result](GeneralDeltaIP/TerminalCorner/Results.lean)
  is an induction step requiring the drawing assertion through
  strictly smaller rank.
* **109c321523cfdbd6(1), large sides.** We [restore the sixth boundary point](GeneralDeltaIP/TerminalRestoreSix/Results.lean)
  by a direct parity argument. If the missing pair is drawn as four
  bits, the four edges from the two translated pairs span the boundary
  and all five drawn edges lie on the same four vertices. This lets us
  apply the parity obstruction without another disjoint-path argument.
  [Removing unused vertices](GeneralDeltaIP/TerminalResult/Full.lean)
  strengthens the intermediate drawing to the full even space of the
  surviving vertices. The result here concerns the designated clique.
* **0ff30f94239354cf(3).** For the case without compression devices we
  [use triangle refinement directly](GeneralDeltaIP/PairRefine/Results.lean).
  Each cell stays on one shore, so its complement contains the entire
  opposite shore. The cut has order at most two in the comparison and
  at most 2 + 2b in the original space. This gives the cell size bound
  and avoids constructing a separate intermediate graph.
* **5e987f30909656d4 and 8fd48266f2277305.** The later terminal
  argument says that only the grid exclusion and the two cut inequalities
  are used. We [reduce directly to that stronger bound](GeneralDeltaIP/GridReduction/Results.lean).
  This input ranges over binary spaces, with no auxiliary spectrum,
  rational representation or flag test. We minimize label count over
  the entire class omitting the specified minor. Both the linked
  terminals and the ambient space may change. The new proof uses a
  [finite replacement](GeneralDeltaIP/GridFewest/Results.lean) on a
  terminal-free shore. One table encodes possible pin and projection
  results on subsets of the forbidden labels together with the common
  trace. Another records the two supported traces and a private cut
  order, only up to the boundary dimension. For larger private orders
  assigning the whole original shore to one side already costs no more.
  This replaces the simultaneous-minor argument of 32dd20ceb45082ab
  for this application. It supplies no prescribed minor on the surviving
  labels. The separate [crossing lemma](GeneralDeltaIP/GridCross/Results.lean)
  works over any field. The [grid packing](GeneralDeltaIP/GridPack/Results.lean)
  places the copies diagonally, still with disjoint vertex sets.
* **41378dd7fd127cf7 and 8fd48266f2277305.** We work over the binary
  field and give lower bounds on all separating cuts. The
  [link proof](GeneralDeltaIP/GridMaximum/Results.lean) uses the
  project's binary linkage result and minimizes pins. Contraction leaves
  zero positions and [deletion](GeneralDeltaChallenges/GridPadded.lean)
  leaves free coordinates. [Grid exclusion](GeneralDeltaIP/GridLoop/Results.lean)
  survives because every edge is live on both the grid and its dual.
* **483e4386b756a451.** The [binary density result](GeneralDeltaIP/GridCount/Results.lean)
  counts the points of the closure, even when the input set omits some
  of those directions. We [realize the grid directly](GeneralDeltaIP/GridBasis/Results.lean)
  on independent labels with all pair sums, using a threshold of
  (n + 1)². A rank r flat has at most 2ʳ binary coordinate forms.
  For the [half-size estimate](GeneralDeltaIP/GridCo/Results.lean),
  let x realize the lightest cocircuit and y a cocircuit on its complement.
  On one label per point, the supports of y and x + y together count
  the first cocircuit once and the second twice. This replaces the
  rank-two quotient argument and is specific to characteristic two.
* **483e4386b756a451, ordered circuits.** The
  [pigeonhole argument](GeneralDeltaIP/GridSparse/Results.lean) reserves
  an extra group for loops and asks for one more member. This gives the
  next nullity threshold on the surviving set alone. If the rank loss
  is zero, [the new mark](GeneralDeltaIP/GridCompress/Results.lean)
  may be a loop. We use a longer list so that the spacing and the
  number of blocks can be the same. In the [binary extraction](GeneralDeltaChallenges/GridBundle.lean)
  every pair of strands is a dependency and all dependencies on the
  union are unions of whole strands. These conditions give exactly
  the alternatives needed here. Sums of pairs generate every even
  union, and one odd union would then generate all unions.
* **8fd48266f2277305, long series classes.** The
  [joining argument](GeneralDeltaIP/GridJoin/Results.lean)
  retains the entire minimal link when combining two circuits.
  We prove the [balanced sample consequence](GeneralDeltaIP/GridLong/Results.lean)
  of the circumference bound directly, following a minimal order-zero
  shore carrying most terminals. The proof does not construct a
  decomposition for all lists of bounded circumference.
  [Trimming](GeneralDeltaIP/GridTrim/Results.lean) uses the joint rank
  of the long classes in a restricted dual. Including the zero class
  changes no ranks. A [sample](GeneralDeltaIP/GridSample/Results.lean)
  needs just one link per balanced bipartition, since all tested
  terminal subsets can be chosen after specifying that partition.
  After every step we bound the order of each
  [reserved circuit](GeneralDeltaIP/GridReserved/Results.lean)
  using the difference of two consecutive reserved unions.
  The [selection proof](GeneralDeltaIP/GridPass/Results.lean)
  uses two inductions to choose sufficient starting sizes.
* **c920ce9db5a07a20.** In the
  [maximal preparation](GeneralDeltaIP/GridPrepare/Results.lean),
  both deleted and contracted labels end as coloops. The ordinal
  positions of these extra labels have no effect on the cut order.
  [Row types](GeneralDeltaIP/GridRows/Results.lean) use unit words for
  the first basis evaluated on the other terminal set. This gives the
  same equality test as applying an invertible basis change to the rows.
  [Induction on the permitted row types](GeneralDeltaIP/GridPalette/Results.lean)
  replaces the use of Ramsey's theorem. Either all large enough blocks
  exhibit every type, or a long block omits a type and induction applies.
  We bound the number of [exceptional strands](GeneralDeltaIP/GridBad/Results.lean)
  by 2^(t + 2^t) instead of t, recording responses at the first terminal
  and for every possible preceding row type. The bound still depends
  only on t. For the [degree estimate](GeneralDeltaIP/GridDegree/Cover.lean)
  we use a minimum cover of the neighborhood at each vertex separately.
  Each selected edge then has a private neighbor. This avoids first
  minimizing a connected spanning hypergraph.
* **9746649fd6528328.** We process
  [ordered pairs](GeneralDeltaIP/GridAssign/Results.lean), retaining
  previously assigned columns throughout and asking later links to
  avoid them. The larger starting threshold depends only on the
  requested sizes. [Shrinking to independent terminals](GeneralDeltaIP/GridTestShrink/Results.lean)
  costs at most two units of linkage. The [selection count](GeneralDeltaIP/GridAvoidChoice/Results.lean)
  bounds tuples with a repeated entry or a forbidden extension.
  We use [at most 2^a invisible columns](GeneralDeltaIP/GridInvisible/Results.lean)
  at an endpoint with a cells by counting masks directly. This replaces
  the sharper dimension estimate of a and only changes the list sizes.
  In the [final density argument](GeneralDeltaIP/GridCode/Results.lean)
  we use the complete bipartite graph on two sets of k vertices in
  place of the clique. The edge set has k² elements and the vertex
  stars have rank at most 2k, so k = 2a + 1 suffices. The
  [local equations](GeneralDeltaChallenges/GridPorts.lean) include
  an extension condition to ensure that no further relations appear.
* **f01cac4fe85d985a, traces and pin classes.** To show that at most
  one nonzero image can be missing in rank three, [project along
  the difference](GeneralDeltaIP/CliqueSix/Results.lean) of any two
  prospective missing images. Their common image is nonzero. The
  rank-two result gives an elementary witness, which has to lift to
  one of the two. This avoids growing a connected section one row at
  a time. [Survival](GeneralDeltaIP/CliqueSurvive/Results.lean) uses
  a basis of the vertex potentials, including the constant direction.
  [Distinct edge cells](GeneralDeltaIP/CliqueRainbow/Results.lean)
  follow by avoiding forbidden extensions of tuples. The
  [public pin space](GeneralDeltaIP/CliqueRead/Results.lean) is handled
  by duality, including lifting every compatible potential.
* **f044918d380a58a8.** The [path packing proof](GeneralDeltaIP/SignedPacking/Results.lean)
  covers the signed case used here, with arbitrary terminal count and
  packing target. It uses [Mathlib's Tutte theorem](GeneralDeltaIP/MatchBarrier/Results.lean)
  with extra universal vertices and the existing two-sheet
  [matching traces](GeneralDeltaIP/TracePairs/Results.lean). In the
  obstruction case one exposed state from each odd part may remain.
  An avoiding path would have to visit some physical site twice.
  The general finite abelian group assertion is outside this result.
* **3d87cf9a3bc5b710 and 54258164fb81a981.** We use the
  [signed matching alternative](GeneralDeltaIP/SignedAlt/Results.lean)
  needed before extracting the column obstruction. Pairing two
  branches provides a prescribed root with two ways out. When the
  paths have a small hitting set, [adjoining ears](GeneralDeltaIP/SignedBalanced/Results.lean)
  gives a balanced set closed under simple paths between its vertices.
  We do not assert a maximal block, a majority of the model edges or
  a clique with every group label. [The second packing](GeneralDeltaIP/SignedSnap/Results.lean)
  takes place after contracting the unused branches. Its paths keep
  both terminal values fixed during switching, including on paths with
  additional terminals in their interiors.
* **f01cac4fe85d985a, common block.** A
  [monochromatic rectangle](GeneralDeltaIP/SignedNormalize/Results.lean)
  suffices in place of a homogeneous subclique. We take the
  [intersection of the closed sets](GeneralDeltaIP/SignedShared/Results.lean)
  for all scalar networks, retaining roots outside the union of the
  deletions. This preserves the path closure used for later trimming.
* **f01cac4fe85d985a, exclusion.** We also subdivide two-contact
  links at their cell centers. We do not construct a subcubic ladder.
  The [three-section argument](GeneralDeltaIP/CliqueThreeSections/Results.lean)
  realizes an allowed scalar reading as the sum of three readings on
  the same links, each in an actual pinned space. This uses the
  two-dimensional bound on the public image. [Contracting one common
  forest](GeneralDeltaIP/CliqueTripleMinor/Results.lean) preserves the
  odd discrepancies on the matching in the sum. At least a third of the
  discrepancies survive in one list. A [monochromatic rectangle](GeneralDeltaIP/CliqueDoubledCycle/Results.lean)
  supplies the connectors of an even cycle of doubled edges. Pinning
  one edge gives the two-star obstruction. The [exclusion theorem](GeneralDeltaIP/CliqueExclusion/Results.lean)
  uses the extra matching itself, without requiring a full labelled
  clique minor.
* **62094460a58e9461, testing through gains.** The
  [second selection](GeneralDeltaIP/CliqueEliminate/Assembly.lean)
  avoids the repeated tests, deletions and restarts in this part of
  the proof. In the visible graph, allow both bits on a mixed link
  whenever a folded elementary through word has a nonzero bit.
  [No two active centers](GeneralDeltaIP/CliqueInner/Basic.lean)
  share an undeleted exterior contact. Consequently the [private
  pins](GeneralDeltaIP/CliqueFoldList/Results.lean) remain independent
  after imposing the exterior equations. This gives the same signed
  exclusion in the new graph. A second bounded ordinary deletion
  removes every such variation on the surviving traversals. [Stability](GeneralDeltaIP/CliqueStableThrough/Results.lean)
  handles the change of the folded word spaces. This proves a stronger
  zero-through-gain conclusion for the retained region.
* **5e82acfa2afed816.** The [routing result](GeneralDeltaIP/RouteMain/Results.lean)
  assumes at least `2r + t` branches for `r` terminals and `t` spare
  branches. The original threshold is `⌊3r/2⌋ + t`. The extra branches
  let us [match every terminal](GeneralDeltaIP/RouteFinish/Results.lean)
  to a clean singleton branch in the last case. We can keep edges
  between terminals throughout. We only use existence.
* **62094460a58e9461, folding and routing.** We work with the connected
  components of the folded word space. [Connections between old cells](GeneralDeltaIP/CliqueFoldFocus/Connections.lean)
  are witnessed by paths through the eliminated labels. The zero gain
  on traversals lets us [move spokes](GeneralDeltaIP/CliqueSpokes/Results.lean)
  using two-dimensional spaces of words within a single new component.
  [Separating the rare types](GeneralDeltaChallenges/RouteRare.lean)
  uses the larger recurrence `a ↦ 5a + 5d + 5` starting at zero, where
  `d` bounds the number of types. We route to degree-at-most-two
  centers and [move each root to a neighbor](GeneralDeltaIP/RouteReserve/Results.lean)
  with the help of spare branches. This leaves the selected centers
  available for physical pins.
* **62094460a58e9461, physical repair.** The [pinned relation](GeneralDeltaIP/CliquePhysical/Relation.lean)
  stores the physical word and all terminal prices jointly. We prove
  equality of its projected range with the original interior readings.
  We [repair a sample](GeneralDeltaIP/CliqueRepairSample/Results.lean)
  of independent evaluations, [reattach the dependent terminals](GeneralDeltaIP/CliqueRestoreTerminals/Results.lean)
  and [paste the row equations](GeneralDeltaIP/CliquePaste/Results.lean)
  directly. This avoids constructing the quotient as an explicit direct
  sum of physical column spaces. The distance budget stays at `b`.
* **50ebfa2a14f2a9af.** The [rank-error comparison](GeneralDeltaIP/RankError/)
  adjusts a regular comparison to a graph over the prescribed basis. The
  minimum rank error is between the regular distance and twice this
  distance. The supplied-matrix polynomial-time conversion is outside
  this mathematical comparison.
* **973039b88b59315d.** We [identify the detected forms](GeneralDeltaIP/DeviceDetect/Results.lean)
  using the equations of the zero-input fiber of the entire product.
  We [split two-mark blocks](GeneralDeltaIP/DeviceSplit/Results.lean)
  along the connected components of those equations. The simultaneous
  extraction uses a [section with prescribed first word](GeneralDeltaIP/CliqueSection/Results.lean)
  when two readings share a component. This replaces the search for
  paths of overlapping words in a chosen basis. On a star we keep the
  label set and add the parity of the three bits to all three entries,
  which puts each pair difference in the opposite slot. The proof
  [tracks the affected layers](GeneralDeltaIP/DeviceTurns/Results.lean)
  of a flag and uses the earlier single-star comparison. Only the upper
  bound on the compressed flag count is used. The reverse flag inequality
  for a star and the two invariants of additional external marks are
  outside this argument.
* **0ff30f94239354cf and d649a9e2d7c89201.** We permit zero, one or two
  input bits in each block. An ordinary label uses one bit. For the
  distance comparison we repair all disjoint parity constraints together
  and pay [a factor of four](GeneralDeltaChallenges/DeviceTurns.lean).
  The [two-round proof](GeneralDeltaIP/DeviceSteps/Results.lean) uses
  the number of nonregular flag layers throughout. It includes the
  [rank and width conclusions](GeneralDeltaIP/DeviceLimits/Results.lean)
  of part 4 with explicit cut bounds. For restoration it suffices to
  keep a rank **or corank** bound after the first compression. After
  the second, we bound the distance to a product on blocks of at most
  three labels. At distance b its branch-width is at most 6b + 9.
  This avoids needing large width separately on every device complement.
  Both final projection widths are measured before choosing the polarity
  for the join. The argument only addresses up to two rounds and does
  not claim the triangular-length estimate or the clique exclusion
  extension in parts 2 and 5.
* **8e85b3c047189bf6, retaining a large grid.** We prove a
  [binary alternative](GeneralDeltaIP/PruneGrid/Results.lean) to
  the halving argument for a rational projection. A lift attaining the
  triangular length is enough. We take three independent smaller copies.
  If the projection on the pins and first copy is nonregular, we
  [choose an active pair](GeneralDeltaIP/PrunePivot/Results.lean) there.
  One of the other two copies can be corrected without changing the
  pairing. One selection of lines clears the word on that copy. A
  second clears the functional induced by the half-cycle pairing. We can
  then [append the active pair](GeneralDeltaIP/PruneShorten/Results.lean)
  to a lifted triangular list on the retained projection. This gives
  strict descent directly on triangular length. Selecting rows and
  columns by cumulative gains is also used in the later binary argument
  `f33636a399666d95` on the research branch. The present proof does
  not use a forbidden-minor characterization of regularity. The result
  gives a regular binary restriction with a large grid or cone minor.
  A rational cap-one restriction and a wall projection are separate claims.
* **f35400e2dce7f4c1.** The [thresholds](GeneralDeltaChallenges/WallSteps.lean)
  allow the size requested for the next step to depend on the cost of
  the first edit and compression. We prove [equivalence](GeneralDeltaIP/WallSequence/Results.lean)
  with the sequence formulation in which a fixed budget works arbitrarily
  late at every requested size. This avoids requiring a single bound
  uniform over all subsequences.

* **98827562a3129724.** We bypass the proper sum tree. Two successive
  center maps and the classification of internally four-connected
  regular spaces give [even cell equations](GeneralDeltaIP/FocusCells/Results.lean)
  directly. For a cographic center, a selected star uses its own balance
  and a shared edge imposes agreement between its endpoints. The
  [final statement](GeneralDeltaChallenges/FocusList.lean) permits the
  small shores to cover every label. The inclusive order budget
  `2*t+10` is enough for every strict threshold in the source.
* **f33636a399666d95 and 8e85b3c047189bf6.** For a projection retaining a
  large minor, we can choose a smaller grid freely. We use this freedom
  to [tile the grid](GeneralDeltaIP/MosaicExpand/Results.lean) and
  select labels in distinct cells. This avoids the four disjoint paths
  argument for a fixed deep grid. We recover a graphic representation
  of independent cells by [local simplification and series extension](GeneralDeltaIP/MosaicIndependent/Results.lean).
  The cone obstruction uses the complete bipartite graph on two sets of
  three vertices as in the earlier argument, in place of the five-vertex
  clique. These results concern a binary projection retaining a minor.
  They do not assert the rational shared-square or spanning conclusions.

* **f33636a399666d95 and f35400e2dce7f4c1.** The [wall theorem](GeneralDeltaChallenges/WallGeometry.lean)
  uses bounded triangular length or a rational cap. These hypotheses
  suffice here. The more general assumption on the nonregular layer
  count in the first source remains separate. The bound is uniform
  and only the dual must exclude a clique. The [proof](ROUTES.md#from-a-graphic-or-cographic-grid-minor-to-wall-potentials)
  uses a tiling argument in the spanning grid in place of the flat wall
  theorem. Jumps across selected rows connect disjoint bands, yielding
  a clique minor. Edges leaving the square give a cone if they touch
  the interior of every tile. Otherwise the remaining local argument
  allows both diagonals of the same face. No planar embedding is needed
  for this step. These are binary potential differences on a subdivision.
  No assertion about exact rational differences is used or proved here.

* **307009b1bfcc0899 and 4bad452c348a28b6.** We [extend relative bases](GeneralDeltaIP/TableExpose/Results.lean)
  after using the linking bound for a binary space. This gives common
  physical pins without prescribing their distribution across a
  minimizing split. [Uncrossing](GeneralDeltaIP/TableUncross/Results.lean)
  works directly on the two lists of requested additions. For the
  comparison with a split space we take a [blockwise inverse](GeneralDeltaIP/TableSection/Results.lean)
  and bound the rank of the difference by disjointness from the
  intersection. This avoids a second basis completion.
* **4bad452c348a28b6, simultaneous corrections.** We group rows by the
  tuple of their errors in all tests. If two entries force different
  corrections at one column, every row agrees with one of the two
  corresponding tags there. [Splitting the group](GeneralDeltaIP/TableUniform/Results.lean)
  decreases the number of varying tests in each part. This replaces
  the successive rectangle edits. Untested entries need not stay fixed.
  [The first locality conclusion](GeneralDeltaIP/TableDisplay/Results.lean)
  requires a separated basis bound. Its input is an exact binary
  projection. The proof makes no claim about regularity of a square
  or the loss from exceptional paths.

* **ff814bdea25362f0 and 4bad452c348a28b6, binary readings.** We only
  use the binary field. [Two successive selections](GeneralDeltaIP/SwitchRectangle/Results.lean)
  on a rectangular array replace the coloring of triples. The
  [interior correction](GeneralDeltaIP/SwitchTemplates/Results.lean)
  starts with rows that are distinct on both lists. Independence is
  needed later to exchange the exterior readings. For that exchange
  we use [disjoint pairs of strips](GeneralDeltaChallenges/SwitchBorder.lean).
  Each variable switches directly to ground. Only an edge within each
  pair and two contacts to ground are needed. A basis of low-weight
  correction words bounds the [number of pairs](GeneralDeltaIP/SwitchReduce/Results.lean).
  The [result](GeneralDeltaIP/SwitchReady/Results.lean) is conditional
  on a geometric partition property of the actual graph. It asserts
  neither a characteristic-zero version nor a search time bound.

* **ff814bdea25362f0 and 4bad452c348a28b6, deep sites.** The
  [interior construction](ROUTES.md#interior-routing-on-the-subdivided-wall)
  works directly with the trimmed wall and arbitrary positive path
  lengths. Local offsets and consecutive interval partitions replace
  the finite search for a planar template and the drawing theorem.
  Actual vertices, including internal vertices of subdivided links,
  are selected independently. This avoids changing to suffix marks
  or expanding determinants to choose between grid positions for
  the interior test. The fringe can be kept at ground throughout.

* **4bad452c348a28b6, first conclusion.** [The two wall statements](GeneralDeltaChallenges/PerimeterLocal.lean)
  start from exact binary gradients. This hypothesis is supplied by
  the binary wall extraction in this proof. They do not cover the
  initial rank loss in passing from a rational projection to its
  saturated reduction. The paired boundary strips may use different
  depths along the same side. The corner exclusion grows with the
  strip width, still independently of the wall height. The resulting
  diameter assertion holds on a larger region, including the
  [exact central box](GeneralDeltaIP/PerimeterWindow/Results.lean).
  The labelled formulation permits a choice of the completed labels.
  For fixed labels and a specified subdivision use the statement
  `Perimeter.First`.

* **4bad452c348a28b6 and 05e1c24780005d2a.** The [rational input](GeneralDeltaChallenges/RationalWallInput.lean)
  uses one increasing orientation and a displayed sum of label types.
  The [first edit](GeneralDeltaIP/RationalWallInput/Results.lean)
  completes the missing binary gradients. The [path test](GeneralDeltaChallenges/PortCutWall.lean)
  is confined to squares in the source window, with outer side a
  multiple of four. This avoids all rounding conventions. The
  [proof of the test](GeneralDeltaIP/ExchangeWindow/Results.lean)
  works for arbitrary subsets of this window avoiding the two ends.
  We make no claim about the test outside this window. [Sign changes](GeneralDeltaIP/RationalWallSigns/Results.lean)
  and [relabelling](GeneralDeltaIP/RationalWallLabelled/Results.lean)
  recover all orientations and arbitrary original label types.
* **The single long path in 05e1c24780005d2a(1).** The
  [proof by exchanging steps](ROUTES.md#testing-one-path-of-arbitrary-length)
  counts individually detected columns. Joint independence of the
  selected columns after the exchange is unnecessary. We take the
  rational minor on the actual surviving steps and the independent
  readings. A missing link costs at most one extra parameter in a
  two-color contraction. This gives bounded row support directly on
  the subdivision, without passing to an ordinary grid or estimating
  bonds. The binary counting step uses saturation of individual
  rational lines, extension of the surviving readings and the earlier
  switch theorems.
* **Exceptional coordinates.** We use a [cut with two lists of demands](GeneralDeltaIP/PortCutRemove/Results.lean)
  in place of the shortest row path and greedy selection of
  elementary words. The new partition refines the old one. The
  physical equation space itself may change. This suffices for
  4bad452c348a28b6, which asks for one final display. It does not
  prove the more restrictive assertion of 05e1c24780005d2a(2)
  that edits only the charge map on a given domain.
* **Joint regularity.** The [exterior proof](GeneralDeltaIP/PatchworkExterior/Results.lean)
  uses intact four-column strips. The neighborhoods have radius
  at least five instead of two. The proportional lower bound is
  expressed as `r ≤ c*n` for a positive integer c independent of
  r. The common square has side n. Its labels are exactly the
  [indicated physical parts and paths](GeneralDeltaChallenges/PatchworkRow.lean).

* **8e85b3c047189bf6, rational extraction.** We use the
  [labelled binary grid minor](GeneralDeltaChallenges/SignLiftExtract.lean)
  needed by the later reduction, with dual clique exclusion. The
  [cap argument](GeneralDeltaIP/CapPruneKeep/Results.lean) matches a
  single binary word on selected lines. If reduction fails to commute
  with the new projection, the cap already decreases. Otherwise the
  surviving binary witness lifts to a rational section which projects
  onto a line of cap above one. This avoids estimates on rational
  cycle gains. We use strict descent and existential thresholds.
  We do not establish the source's numerical bounds or its assertion
  about the column matroid over either field.
* **Signing the wall.** The [graphic lift](GeneralDeltaIP/SignLift/Results.lean)
  uses a ternary lift of each binary star and a dependence among them.
  [Extraction](GeneralDeltaIP/SignLiftExtract/Results.lean) gives distinct
  original step labels and surjectivity onto the whole gradient space.
  Injectivity on the ambient rational space, extra pendant trees and
  a finite search for them are unnecessary for the use in
  [localization](GeneralDeltaIP/RationalWallStart/Results.lean) and
  are omitted.

* **7a2123a066145e9f, lifting the layout.** The [width proof](GeneralDeltaIP/BlockWidthLift/Results.lean)
  assigns a piece to the first subtree that supports a word meeting
  it. Two disjoint subtrees cannot both do this for a singleton or
  triangle. At a fork the pieces appearing for the first time have
  joint rank bounded by the three incident cut orders. This replaces
  the median placement argument and gives the explicit bound
  `b + 3*w` for physical size bound `b` and marked width `w`.
* **7a2123a066145e9f, exterior labels.** [The partial device proof](GeneralDeltaIP/PartialDeviceCompress/Results.lean)
  uses agreement of the projection and supported section on the chosen
  pieces. These two conditions pass through the compression and are
  self-dual together. This avoids writing separate primal and transpose
  shifts of the fringe. [Boundary readings](GeneralDeltaIP/CompassRead/Results.lean)
  follow by choosing a linear section of the edge projection and
  subtracting a lift of its private exterior component. The proof
  requires a selected region with every interior incidence retained.
  It does not supply the geometric selection or a rural division.

* **7a2123a066145e9f, the rectangle.** [The scale argument](GeneralDeltaIP/WallRegionMode/Results.lean)
  first tests for an avoiding square of the size needed in the case of
  no activity at the exceptional vertex. If this fails, that same size
  witnesses density. This gives the finite threshold used by the
  reduction. At scale `t` the rectangle has height `12*t` and width
  `24*t`. Physical parts meet the central square of side `6*t`, and
  the fringe consists of paths starting outside a square of side `4*t`.
  These square margins replace the fractional rectangles. [The one-bit
  edit](GeneralDeltaIP/FringeEdit/Results.lean) adjoins the restriction
  of a single word by zero. This keeps the entire original projection
  and is sufficient for the two-polarity argument. The source edits the
  omitted readings by subtracting a common potential.
* **7a2123a066145e9f, height and width.** The [wall argument](GeneralDeltaIP/BrickHeight/Results.lean)
  uses four parity classes of bricks and a tangle directly on the
  subdivided paths. Induction on a binary layout rules out small width.
  The source instead balances one step from each of a collection of
  disjoint bricks.
* **0ff30f94239354cf(5).** [The edit bound](GeneralDeltaIP/DeviceCliqueLimit/Basic.lean)
  uses the earlier repeated-minor result with factor `2*b+1` in
  place of homogenizing extra edge readings. [The subclique choice](GeneralDeltaIP/DeviceCliqueChoose/Results.lean)
  uses the existing finite rainbow lemma. The pinning proof follows
  the star argument.

### Bounding the sites and diameter of a piece (7a2123a066145e9f)

* [WallRegion.bounded](GeneralDeltaIP/WallRegionSites/Results.lean)
  treats split and whole physical factors together. On words supported
  on a shore, pin one base vertex and the endpoints of every path met
  by the shore. The remaining paths have zero differences. Connectivity
  of the wall forces all original potentials to vanish, leaving only
  subdivision vertices of the paths that meet the shore. A separated
  family of sites away from those paths gives independent linear tests.
  Their rank is at most the number of pins plus the cut order. This
  bypasses the private-coordinate projection and the majority mesh in
  the source. It gives the required uniform site bound without a
  separate claim about at most three split factors.
* [WallRegion.annulus](GeneralDeltaIP/WallRegionAnnulus/Results.lean)
  uses inner radius `u` and outer radius `8*u`. The four overlapping
  strips give a common potential, and activity at the ground decides
  whether it must vanish. The source permits a fixed additive thickness.
  We use a geometric sequence of radii to get the vacant annulus for
  [the diameter estimate](GeneralDeltaIP/WallRegionDiameter/Results.lean).
  The radius from one deep occurrence is `reach a m`, so the pairwise
  diameter is at most twice this radius.

### Connectivity in both polarities (7a2123a066145e9f)

The source proves the statements for the dual by pinning incident
physical labels, using wall stars and routing charges.
[WallRegion.stable](GeneralDeltaIP/WallRegionStable/Results.lean)
uses the section of the primal space instead. When the projection on
an inner list is independent of the exterior, the section supported in
the larger region projects onto exactly that inner list. Duality now
transfers every direct split and the width bound to a primal projection.
[One argument](GeneralDeltaIP/WallRegionAlignment/Results.lean) with
brick cycles and local tests works for either polarity.

The disk proof uses a radius ratio of 80. The band proof joins
overlapping disks along square annuli and uses a fixed ratio of 128.
Changing these constants changes the choice of a sufficiently large
wall. The estimates assert connectivity of labels in an inner region
within the larger projection.

### Selecting the region in the marked graph (7a2123a066145e9f)

* [The edge separation proof](GeneralDeltaIP/WallGraphCrossing/Results.lean)
  uses the cut of a single vertex. Its restriction to one side after
  pinning the band must again be a cut. Connectivity away from that
  vertex forces all its incident edges to be on one side. This replaces
  the closed walk after contraction in the source.
* [Two disjoint regions](GeneralDeltaIP/WallGraphMiss/Results.lean)
  suffice once they are provided after deletion and have all their
  perimeters on the disk. A surviving band meeting both would meet
  each perimeter, contradicting the bound of one vertex in common
  with the disk. The source asks for four subwalls before deletion.
* [Wall extraction](GeneralDeltaIP/WallGraphExtract/Results.lean) uses
  the proved binary grid theorem, skips construction of a graph
  width certificate and retains the actual edges in the wide set.
  Only the existence conclusion of e4f09be066b21de7(1) is needed.

### Dividing subwalls and compasses (41707c2dbea0f68b, d4d8dd50cb491165)

* [The pair statement](GeneralDeltaChallenges/WallGraphDivide.lean)
  asks for two equal-height subwalls and a bound depending on the
  excluded clique. It does not require the sharp deletion bound or
  restoration of deleted wall vertices. Any two of the equal-height
  good tests produced in the source suffice. Removing restored
  vertices outside the selected walls can only shrink their compasses.
* [Division](GeneralDeltaIP/WallGraphConfine/Results.lean) is expressed
  using a single extra edge or a connected set off the wall attached
  to both ends. [The closure proof](GeneralDeltaIP/WallGraphSector/Results.lean)
  avoids choosing a first crossing path. Flatness uses two disjoint
  connected sets containing opposite corners. [Simple paths](GeneralDeltaIP/WallGraphTravel/Results.lean)
  can be extracted in each set.
* The [second compression](GeneralDeltaChallenges/WallGraphCompass.lean)
  starts from the absence of a cross. [The finite duality argument](GeneralDeltaIP/FacesRetained/Results.lean)
  supplies the face data directly. The source's algorithm for finding
  a rural division is outside this existence proof.

### The short-bridge argument (41707c2dbea0f68b, e4f09be066b21de7)

[The locality proof](ROUTES.md#a-rectangle-with-only-short-bridges)
uses a different deletion argument. The source removes high-degree
star centers, restores the original wall and uses a distance defined
by arcs in the drawing. Lean needs a surviving rectangle of arbitrary
size. It uses the two coordinates of each vertex's owner, taking the
lower endpoint on a subdivided link.

A maximal family of paths with distant deep tips and a surrounding
frame give one target for [directed Menger](GeneralDeltaIP/WallGraphBlock/Results.lean)
from the earlier papers. The cut can meet the wall outside the chosen
block. To rule out the linkage, [recursive splitting](GeneralDeltaIP/WallGraphHalve/Results.lean)
pairs marks in a support of bounded degree. This proof gives a larger
deletion bound, fixed before the size of the desired rectangle. It
does not prove the source's sharp bound or its independent statement
on stars.

### From a bad test to a crossing (41707c2dbea0f68b)

Lean connects opposite sides within two prescribed strips. It can
then use the [whole gap between adjacent tiles](GeneralDeltaIP/WallGraphCell/Results.lean).
The source routes paths to corners and turns in the gaps.
[One set of sites](GeneralDeltaIP/WallGraphCloth/Results.lean)
retains subdivision vertices only when both ends of the link are
selected. The other set can retain them with just one end selected.
This handles a bridge ending inside a subdivided link, including
those beside the omitted corners. The [clique construction](GeneralDeltaIP/WallGraphChain/Results.lean)
uses the diagonal tiles to join each row with its column.

### Repairing even relations (4d1f0effd577fcb1)

The target is the existence of a uniform bound in 7e6ff06d492eceee,
part 2. The [Lean bound](GeneralDeltaChallenges/RepairFinish.lean)
is larger than the explicit function in 4d1f0effd577fcb1.

* The [pin exchange](GeneralDeltaIP/RepairVotes/Results.lean) implies
  that exceptional releases with matching readings agree on the exterior.
  Counting the patterns on three lists costs up to `2^(3u)` at rank
  `u`. The source instead bounds the dimension of a space of products by
  `u(u+1)/2`. Lean also counts words when bounding the union of short
  supports and the blocks without exceptional pins.
* The [thresholds](GeneralDeltaChallenges/RepairInterval.lean) start at
  `4n + 4`. This makes the three-list argument apply at every step,
  including the first. To transport short lifts we minimize the number of
  active basis coordinates of one projected elementary word, then exchange
  a pivot if that number exceeds one. This avoids a separate connectivity
  proof for the graph of bases.
* The [final adjustment](GeneralDeltaIP/RepairEven/Results.lean)
  intersects the enlargement with the even subspace. The earlier clique
  repair proof already shows that this preserves pair generation.
  The research note instead changes one mark by the total parity.

### Tables and displays (7e6ff06d492eceee, 92396f0d593ba6fd)

The [three predictions](GeneralDeltaIP/RepairTriple/Results.lean)
specialize d47f1bbb24212c63 to binary rows and three bases. This proves
the `4t` estimate in 92396f0d593ba6fd, part 2, improving on the earlier
estimate in 7e6ff06d492eceee. [A separate equivalence](GeneralDeltaIP/RepairMatrix/Results.lean)
checks that the common space of corrections indeed measures matrix rank.
The proof for general relations intersects with a parity kernel first,
at cost at most one. At witness rank zero there is also a
[direct equivalence](GeneralDeltaIP/RepairUniform/Results.lean) with
pair generation. For graphs the [correction](GeneralDeltaIP/RepairCorrection/Results.lean)
extends a right inverse on the repaired physical domain to control the
rank on the entire ambient space.

### Joining at a boundary (06a06473f48ffd73, 75f4f19e0f24420a)

A [coordinate projection](GeneralDeltaIP/RepairCollapse/Results.lean)
with prescribed kernel serves as the common quotient of the two mark
spaces. The [vertex calculation](GeneralDeltaIP/RepairInterface/Results.lean)
uses closure under pointwise multiplication of the attainable potential
words. For [disk gaps](GeneralDeltaIP/RepairDisk/Basic.lean) we assume
consecutive contacts are adjacent and forbid alternating pairs in
disjoint connected sets. A monochromatic component of an elementary cut
contains all boundary contacts of its color. This proves the pair bound
without a theorem about faces of a drawing. The [interface requirement](GeneralDeltaChallenges/RepairRoute.lean)
still includes finding a suitable cut after compression and bounding
the exterior witness ranks.

### Interpolation and the two boundary tests (ace49c9e3665779d, 75f4f19e0f24420a)

We use a coordinate basis of a binary subspace and its unique unit
preimages. These are the rows of the normalized matrix in the
corresponding column basis. The [label comparison](GeneralDeltaIP/InterpolationMove/Results.lean)
allows repeated choices for unmatched rows. The [uniform theorem](GeneralDeltaIP/InterpolationUniform/Results.lean)
uses a bijection as in the source. The proof of the bounded submatrix
and the inverse pivots follows the source with explicit finite counts.

For the [gap calculation](GeneralDeltaIP/InterpolationExtend/Results.lean)
we retain an independent sublist of the active physical columns and
extend it to a basis. This handles every set of pins, including when
the marks do not determine the physical word. The span of laminar
indicators and the constant vector is closed under multiplication,
so its perpendicular is generated by pairs by the earlier duality
criterion. This replaces the construction of a partition by subtracting
children. The resulting witness bound is `3r` in place of `5r`.
The general even repair still uses the constants described above.

### Finite laminar exclusion (2b586dafe770d7e7)

The [induction](GeneralDeltaIP/LaminarCollapse/Basic.lean) chooses the
next exclusion length using the current rank budget. It avoids a
sequence of counterexamples. Four rows suffice for the local test.
The relative complements of two rows require those rows and one
witness each, and the argument at incident groups also uses four.
The [color count](GeneralDeltaIP/LaminarColors/Results.lean) bounds
the rank cost of the discarded patterns in one step. The order of
the three slots is fixed to `10, 01, 11` by using the same permutation
in every copy.

### Converse and sampling (75f4f19e0f24420a, 307644ec05dd0c45)

The [gap converse](GeneralDeltaIP/LaminarInverse/Basic.lean) uses
the earlier `3r` witness estimate and works on all coordinate bases.
The [sparse sample proof](GeneralDeltaIP/CyclicSparse/Results.lean)
uses the bounded submatrix result, giving the original cost bound
even on the full list. The [laminar sample proof](GeneralDeltaIP/CyclicSample/Basic.lean)
uses the triangular obstruction bound after observing that low
laminar cost gives pair approximations for the parity constraints
on every subset of rows. This replaces the separate check of 4,096
block patterns in the research record.

### Transferring repairs (75f4f19e0f24420a, 06a06473f48ffd73)

The proof [matches relations](GeneralDeltaIP/TransportSeries/Results.lean)
and factors linear functionals through the matching equations.
Closure under products on annihilators replaces paths of pairs.
The annular statement takes finite incidence data with parity at every
vertex and face and an Euler inequality accounting for components.
Producing these data from a polygonal drawing is a separate step,
not established by the transfer theorem.

### Traversal bound (225128f7621988ac)

The [potential proof](GeneralDeltaIP/TraversalRank/Results.lean)
uses the codimension of the sum of the spaces of functions constant
on each color. It tests indicators on the connected sets to find a
common component and rules out a change of color between consecutive
prefixes. This avoids the auxiliary bipartite graph. The conclusion
allows arbitrary disjoint connected traversals, including paths
that visit an end level more than once.

### Specialization and strip clearing (06a06473f48ffd73)

For the levels experiment the [submatrix theorem](GeneralDeltaIP/ExteriorApex/Results.lean)
replaces the selection of three disjoint square blocks. Apply it with
rank budget `12e+1` to the entire table, including the apex. An edit
of the merged table of rank at most `12e` would lift to the witness
by paying at most one more dimension at the apex. The resulting
experiment size can be larger, but still depends only on `e`.

The [pin selection](GeneralDeltaIP/StripClear/Basic.lean) allows
arbitrary partitions into pins and projections. It minimizes the
remaining horizontal and vertical labels under inclusion, holding
the terminal response fixed. Any second partition of these labels
giving that response would strictly shrink the remaining set.
This gives the unique minor condition directly, bypassing the
normalized basis pivot calculation. The [width theorem](GeneralDeltaIP/UniqueWidth/Results.lean)
applies to this minimum choice. The new pins need not be
independent. A ring can collapse to a single vertex. A geometric
application must handle this possibility or retain a redundant loop.

The [barrier theorem](GeneralDeltaIP/LinkagePaths/Results.lean)
uses the earlier Lean proof of directed set Menger. Connections are
represented by connected vertex sets. A set touching a tight separator
once has connected restrictions on both sides, so both sets of
disjoint links follow without tracking individual arcs. The bound
uses `2w+2` separating layers as in 225128f7621988ac, in place of
`w+2` in the strip proof. The required strip length can grow with
the fixed width bound.

### Bordered charts and alternating cycles (3f38b8ba287c254a, 0b5f226bf32c624e)

The unique minor is recorded as the binary space on the specified
terminal set. Terminal outputs in the chart include the terminal
basis positions themselves, so the additional entries of each
nonterminal row are zero. The proof uses the equations for unit
inputs directly. Normalization and restoring the terminal positions
cost at most twice the number of terminals in width.

For acyclicity we use a shortest circuit in the relation of two
consecutive arcs on the row roles. The selected column roles are
automatically distinct. We prove the vanishing sum criterion and
the two periods needed for this permutation. The optional shorter
period under extra parity assumptions is not used.

### Hitting interval pairs (0dbfd1953f104aec)

Instead of merging probability weights, we choose a member with
small total weight among the members meeting it. Removing that
neighborhood reduces the packing bound by one. The fractional
cover then follows from the rational Farkas theorem already used
in the pricing proofs. Charging each order only for the mass
assigned to it gives `8b` points in total in place of `16b`.

### Ordering tracks and selecting returns (722de37c2fa318e7)

The lists use the support size within each column class. We orient all
active coordinates relative to one nonconstant coordinate. If two
orientations conflict, a reversing pair lies at a common level of the
reference coordinate. Splitting there drops an active coordinate on
each of the three parts. This replaces the incremental tie-breaking
argument and gives a direct induction on the number of active coordinates.

Positions need not be consecutive. Each surviving contact has an
immediate predecessor, and the proofs use only those predecessors.
A cut partitions rows by which side they occupy at each selected gap.

When thinning the family of samples, the Ramsey color records equality
between roles across copies. Each role is injective across copies, so
a constant collision pattern on three copies must be empty. This takes
the place of the greedy disjoint-sample selection. For `m` intermediate
tracks the length is `m+1` and the packet size is `3*(m+1)+2`.

### Extracting jump paths (722de37c2fa318e7 and 8b2b9ab361263dee)

The graph uses a vertex for each position on each list. A row is
identified with its own position. A column is adjacent to its contact
position, which lies strictly after the preceding row. The paths can
include unused positions.

The earlier directed Menger theorem supplies the minimum separators.
For the packing argument we keep both original end positions and an
interior connected set. We use a shortest path in its incidence relation
to shortcut repeated visits. A Ramsey color records which intermediate
spans overlap. A constant color either gives disjoint spans or a common
point on one track by the interval property. This replaces repeated
greedy interval selection.

To bound the cut order we label a row by its track and at most three
bits per vertex of the cover. The bits compare positions or record an
entry in a covered column. Rows on the same side with equal labels
agree on every opposite column. The resulting rank bound suffices
without proving the exact off-diagonal rank formula.

### Timed tables and endpoint schedules (3f38b8ba287c254a and 9627e87152876f65)

We permit coinciding integer times, putting columns before rows at
a tie. Scaling the times and separating the two types gives the same
table. Repeated same-time occurrences are harmless because duplicate
rows or columns cannot both participate in a nonsingular square.

Each schedule contains just the increments and tests used. Tests can
be redundant. If the map from increments to readings is injective, a
subset of the tests gives an invertible square and retains the same
silent solutions. This avoids having to complete a forest and count
its edges. The Lean exclusion covers the order-preserving routing
with consecutive joins used in path compression. It makes no assertion
about the three-arm tree variant.

### Matched path compression (9627e87152876f65)

The proof uses the path case. It measures the error by the number
of distinct discrepancy vectors, which is two to the rank over the
binary field. It counts broken adjacencies within the two shores.
Removing the two cyclic joins affects the error bound by at most
two further preimages.

A representative of every joint discrepancy and output value
replaces the complementary basis. The homogeneous equations can be
redundant. The proof bounds their number by counting the dual space.
A common alphabet records the resulting functions at all arguments.
On each shore the weights on secondary labels are zero. Prefix sums
therefore run along the whole shore, with the first primary of each
run always retained. Each omitted primary inherits the preceding
value. This also covers a final gap and an empty shore of primaries.
The subsequence step imports Mathlib's Higman lemma.

### Spatial samples and induced lines (49c1bc207c5416ff and 3f38b8ba287c254a)

This route treats the binary, unpinned case. Two matching assignments
of sites to tracks suffice. An early and a late copy of each link,
outside all row rounds, exclude any other site of the same parity
between the two retained readings. These copies take the place of
the first and fourth selected row rounds.

An ultrafilter on ordered pairs records all compatible choices of
finite observations. Its existence here uses the proved finite Ramsey
split and Mathlib's ultrafilter extension. Every finite collection
of observations must still hold on arbitrarily long finite lists.
This lets the same extraction handle all radii at once. For distinct
binary rows the existing triangular submatrix lemma supplies distinct
witnesses directly, avoiding a separate thinning on triples.

A directed walk through spatial incidences gets one fresh occurrence
per vertex visit. A fixed comparison closing this walk would give a
finite timed cycle. The separate first-bit statement remains necessary
when interpreting the actual readings.

Given the two local contact tests, the singleton argument works even
when the two induced lines overlap. It can therefore be applied again
after replacing one site. A column on a line then has zero or two
contacts both before and after the replacement. Changing a single
entry cannot preserve this condition. This gives equality on path
columns without reconstructing a common indexing for the whole class.

### Selecting partners (49c1bc207c5416ff)

The finite rule always includes the far end of the gap. Its other
candidates are precisely the internal sites where both incident links
change. It does not check every maximal run of changes. On the moving
samples, the two-link test and the local contact tests characterize
the intervening aligned sites. The far end comes last.

Only minimality is required of the chosen candidate. An irreflexive
transitive relation on a finite nonempty set has a minimal element.
A failure gives a loop or a transitivity failure. Each witness lifts
to the sampled positions, where the comparison has already been
proved to be a strict order. Arbitrary finite choices on the remaining
exceptional inputs are harmless because the matched errors are tested
again on every moving sample.

### Contact tests (3f38b8ba287c254a)

The endpoint proof uses one through test per possible assignment to
the colors, with repetitions allowed. It then discards pairs with equal
color and equal contribution to the tested coordinates and output.
This gives a larger bound depending only on the borders. The proof
uses [rectangular tables](GeneralDeltaIP/SignalSquare/Results.lean)
to extract a square after imposing all the equalities. It needs
neither a forest of tests nor a count of internal levels. A direct
comparison on a proper subset of sites leaves at least one free
increment, so the extracted square is nonempty.

For separated contacts, the two sites immediately next to the first
contact determine which exchange to use. If either is a contact,
use a triple. Otherwise the left neighbor is available for storage.

For a singleton, add the fixed column offset to every stored site
value, leaving the extra value w unchanged. Choose the working side
with a shift of zero to the singleton site. Write d for the shift
coefficient to the opposite side. Let s and t be the two input signals
with t nearer the singleton. [One sequence](GeneralDeltaIP/TransferSteps/Results.lean)
handles both values of d.

1. Store w + dt on the opposite side. For d = 0 read w there
   directly. For d = 1 transfer t there.
2. Set the extra value to t. Send s across, place t in the far
   slot on the original side, then return s. Both crossings of
   s add dt, giving t and s in the required order.
3. Bring the stored value back, adding dt once more. This gives
   w and restores the extra row.

Only the selected slots and singleton must have the prescribed
relative parities. Contacts beyond them need not lie inside the
working interval. Four sites on each side suffice before adding
the parking space.

### Grids with spokes (92396f0d593ba6fd and 7c7a2176ef8ed44a)

The proof uses the separate prefix argument of 7c7a2176ef8ed44a.
This makes the spoked case a direct consequence of the perimeter
alternative. The first spoke is pinned and kept as the empty prefix.
Repeated or identically zero coordinates cause no difficulty for
[the flag inequality](GeneralDeltaIP/ReadoutCopy/Results.lean).

The proof of [the prefix bound](GeneralDeltaIP/PrefixBound/Results.lean)
uses a different way to find consecutive splits. Color each gap by the
corrections of the three cuts around it and the value of each correction
at the left position. If 21 exceptional gaps have this color, alternate
ones give 11 separated gaps. Normalize each correction by its recorded
bit. On the 11 left positions the corrected rows are literal prefixes.
Any disagreement between two normalized corrections elsewhere would
produce all four binary pairs with the help of five gaps on one side.
The common correction must vanish also at the right position of the
middle gap, by another four-pair test. Thus the three cuts there differ
by successive singleton changes. The middle split has at least three
positions on each side. The [unique removal argument](GeneralDeltaIP/PrefixSeparate/Results.lean)
then applies as in the source.

### Selecting and centering the two lists (92396f0d593ba6fd)

The [selection proof](GeneralDeltaIP/RecordsSelect/Results.lean)
first keeps a long sample of the forbidden triples away from the
corners. When choosing each new record we already exclude those rows
and positions. Their number is bounded in terms of the requested
lengths. A rectangular thinning step makes all cross comparisons
and readings constant for fixed roles. This separates the tracks
and removes the need to cut the record tracks afterward.

[Centering](GeneralDeltaIP/RailsCenter/Results.lean) costs at most
three ranks for both lists together. For each of the two first-list
row roles, one word cancels the upper block on its own slots and the
cross block on the second list. A third word serves the second-list
rows in the same way. Disjoint slot sets and equal readings at any
coincident endpoints make these prescriptions consistent. Thus the
increase in flag nonregularity is at most six.

Both lists use groups of four. On the record side only the first
three rows can be used. The remaining mark is set to zero. This
lets us index the two groups by the same type throughout.

### From a cylinder to a square (51e7861ac79337eb)

[The branch set construction](GeneralDeltaChallenges/CylinderShell.lean)
uses a closed formula for the successive corner contractions. At
depth d on a square of side N, clamp each coordinate of the outer
vertex to the interval from d to N − d. Use only depths up to half
the side length. Equal images on a ring give a connected set,
including at the center. Every grid edge comes from a ring step or
a radial step. This keeps the prescribed outer labels literally fixed.

[The small boundary case](GeneralDeltaIP/LinkedShort/Results.lean)
pins the entire mark vector to zero in the dual relation. Its cost
is bounded by the number of marks even without a free input
assumption.

### The levels alternative (06a06473f48ffd73)

The [levels statement](GeneralDeltaChallenges/TerraceLayered.lean)
records an inside minor by branch sets on the original vertex set.
It includes the ordinary approach edges and requires their incident
vertices to meet the model only at the designated top contacts.
A proof from a wall must supply this information. The contact list
for the exterior can be any nonempty finite list of distinct vertices
satisfying the separation conditions.

For a grid with n + 1 vertices on each side we start with 3(n + 1)
levels above level zero and n + 1 paths. [Subtracting two from
the heights](GeneralDeltaIP/TerraceAdjust/Results.lean), with negative
results rounded up to zero, allows us to use the same n in the strip
bounds and the zero-based grid indices. Only n paths are then needed.

The [strip](GeneralDeltaChallenges/TerraceWindow.lean) includes edges
leaving its end levels. This keeps all other pins away from the whole
closed band. We count both endpoint levels among the 2w + 2 layers
of the traversal test. At the tight separator we intersect both the
outer side and the separator with the lower levels. [Equality with the
path count](GeneralDeltaIP/TerraceEarly/Results.lean) proves that the
truncation lost no separator vertices. This avoids choosing the outer
side as a reachable set.

### Choosing and connecting paths in a finite annulus (51e7861ac79337eb)

The [rerouting proof](GeneralDeltaIP/JourneyTimed/Results.lean)
uses integral assignment duality. Fix the original terminal sets.
Close the paths by allowing a return from each terminal to a start
at zero cost. Unused vertices are fixed points. The existing
[assignment proof](GeneralDeltaIP/Assignment/Tight.lean) supplies the
two heights. This replaces the split network and residual cycle
argument. Paths may visit the inner boundary earlier. The proof
uses only the final hit and works even with such earlier contacts.
The first selected ring can be the first one in the list, with
the same spacing between successive choices.

The [connections proof](GeneralDeltaIP/AngularConnect/Results.lean)
uses face potentials over the two-element field. The sum of two
paths, their outer gap and a suitable set of inner gaps is a dual
cut. Normalize its face potential to be one at just this outer
gap. Multiply by the potential separating the two sides of the
ring. The resulting boundary contains a connection across the
ring. Vanishing in the other sectors gives disjointness. This
replaces the triangulation and crosscut argument.

The [finite input](GeneralDeltaChallenges/Surface.lean) requires
the two graphs to satisfy binary duality, a local constancy
condition on incident faces, and a separating face cut supported
on each specified ring. The proofs do not construct these data
from a topological drawing. For the change of boundary in
06a06473f48ffd73 we use the [disjoint outer arms](GeneralDeltaIP/SurfaceLand/Results.lean)
instead of thickening a tree into a disk.

## Where the strip and separator lie, 06a06473f48ffd73

The [disk proof](GeneralDeltaIP/RingsRinged/Basic.lean) puts the
unobserved strip before all the rings needed for the cylinder.
Assign even heights to rings and odd heights to intervening vertices.
Bucket two successive heights together to count observations.
All edges touching the chosen buckets are included. Equal heights
allow contraction, including between vertices at the same odd
height. This enlarges the horizontal class. The proofs check
preservation of the ring connections and of each protected annulus
under these moves.

Use [equally spaced targets](GeneralDeltaIP/RingsTwin/Results.lean)
and repeat a cut size by the pigeonhole principle. The earlier
target supplies the separator, the later one its disjoint arms.
Both uses of their induced boundary order now share one witness.
The [wall input](GeneralDeltaChallenges/RingsRoute.lean) states a
sufficient finite form of the two cases of 85d70e677f1bc9ad. It
requires no claim of equivalence to a topological embedding.

## The retained graph and its pieces, d4d8dd50cb491165 and 85d70e677f1bc9ad

For the structural assertion [choose a minimum retained set](GeneralDeltaIP/TorsoTrim/Results.lean)
under the three-attachment condition. This avoids the repeated flow
tests. No runtime claim about finding a rural division follows.

Each omitted component with all its incident edges is a separate
piece. [The compression](GeneralDeltaIP/TorsoPatch/Results.lean)
leaves all edges between retained vertices alone. Components with
the same node set may produce parallel edges. It suffices to match
adjacencies between distinct vertices at the chosen nodes. The
[disk condition](GeneralDeltaChallenges/TorsoRoute.lean) quantifies
over all such realizations. This includes arbitrary exterior
readings and parallel edges.

The [two-round argument](GeneralDeltaIP/DeviceSteps/Results.lean)
does not use the source's separate width condition for the
complement of every device. The two final shore widths follow
from [the existing grid bound](GeneralDeltaIP/SceneWidth/Results.lean).

## Finite disk duality, d4d8dd50cb491165

[The induction](GeneralDeltaIP/RuralInduct/Results.lean) maximizes
the part of the graph that can still reach the remaining rim when
a path is removed. [Restoring the path](GeneralDeltaIP/FacesStitch/Results.lean)
builds a finite dual and records exactly which faces touch each
boundary interval. This supplies the incidence data for the annulus
argument. It does not construct a polygonal drawing or prove the
source's quadratic running time for finding one.

## Cycles and wall blocks, 85d70e677f1bc9ad

[Two face values](GeneralDeltaIP/CarvePaint/Results.lean) give the
separation argument for a cycle in the finite disk. The inner witness
retains full duality. For the outer order only
[one implication of duality](GeneralDeltaIP/CarveOutside/Results.lean)
is needed. The [outer annulus](GeneralDeltaIP/CarveFinish/Results.lean)
has both implications. The intermediate even heights here are for the
disk alternative. They are independent of the unit level increments
in the spoke alternative.

For the initial grid the source spaces rooms apart and trims the
connecting walks. Instead [pair horizontal neighbors](GeneralDeltaIP/RoomsCells/Results.lean)
and group the resulting cells into contiguous two by two blocks.
Each block has four disjoint exits to the corners. Its trace is
therefore nonempty. The trace of each adjacent union is connected,
so the corresponding traces touch in the torso. This gives the
same grid indices before and after projection.

## Locating the exterior, 85d70e677f1bc9ad

[Stop at the first contact](GeneralDeltaIP/RectangleAnchor/Results.lean)
of a connection from the rim to the array. Keep a smaller subarray
on one side of that contact. An extension through the discarded
columns reaches the new boundary and misses the strict interior.
This [fixes the exterior](GeneralDeltaIP/RectangleWindow/Results.lean)
without selecting between two disjoint disks in a sphere drawing.

## The level cut, 85d70e677f1bc9ad

The [separators](GeneralDeltaIP/LiftGridStop/Results.lean) in the
original compass are the full borders of the rectangular arrays.
Tracing any crossing to the retained vertices proves separation.
The [level of a vertex](GeneralDeltaIP/FencesAssign/Results.lean)
is determined by the first separator before which it can be reached.
This gives connected intermediate levels and unit increments on
ordinary edges.

[The cut](GeneralDeltaIP/FencesShore/Results.lean) puts every graph
edge with both ends at the highest level inside. All high vertices,
including the apex and the grid, are permitted as common contacts.
The source uses a smaller connected fence and requires its grid to
miss the fence. Here the outside graph used for the paths omits all
grid incidences except at the arrivals, as required by the
[finite levels statement](GeneralDeltaChallenges/TerraceLayered.lean).
No claim about connecting the enlarged contact set is needed.

The [restoration corollaries](GeneralDeltaIP/Comparison/Consequences.lean)
use the uniform distance bound with the minor hypotheses unused.
They form no part of the argument for that bound.

## Signed lift on actual graph vertices, 82975ffa8d150672

The statements cover existence. In particular, [the deletion rule](GeneralDeltaIP/StarFilter/Results.lean)
minimizes a bounded potential and uses cap-one sections with the correct
binary reduction. This suffices to [lift each surviving star](GeneralDeltaIP/StarLocal/Results.lean).
An implementation needs an efficient way to choose such signed stars.

The source uses five local charts and a sixth deletion set. Here three
charts and a fourth deletion set suffice. Every vertex of the fourth set
is a root. This avoids restoring deleted rows. [The reference](GeneralDeltaIP/ForestReference/Results.lean)
comes from lifting rows of one normalized chart to the original space.
The difference between any two such lifts vanishes on the common pivots.

[The pattern argument](GeneralDeltaIP/ForestPattern/Results.lean) uses
boundedly many distinct difference columns. When endpoint signs are
opposite throughout, the differences identify the disputed portions of
both arms. For equal signs the sum of two restricted root paths determines
them [up to exchange](GeneralDeltaIP/ForestSwap/Results.lean). For mixed
signs the disputed memberships are determined separately. Thus there is
no need to find a set meeting all negative fundamental cycles.

In [each region](GeneralDeltaIP/ForestRegions/Results.lean), normalize
each chart's row signs at the region's highest edge. Take a [majority](GeneralDeltaIP/ForestVote/Results.lean)
at every row. All three charts see every internal pair. On a retained
unary segment, at least two charts see the entire segment including that
highest edge, so their normalized signs agree. Only terminal paths remain
in the error. The rank bound here depends exponentially on the input
error bound. No linear dependence is claimed.

To enforce the relations, [bound the union of their violations](GeneralDeltaIP/ActualThin/Results.lean)
and take a binary column basis among the retained vertices. For the
[determinant bound](GeneralDeltaIP/ActualSquare/Results.lean), encode
each nonzero permutation term by the rows on which it differs from
one fixed term. The code lies in the binary left kernel and determines
the term because a row has at most two nonzero entries. This replaces the
cycle expansion. The matrix is transposed so the graph labels index rows,
as in the [existing signed pricing interface](GeneralDeltaChallenges/ReadingProgram.lean).

### Testing a star without computing a chart

For the algorithm in `82975ffa8d150672`, [two rational span tests](GeneralDeltaIP/StarDualTest/Results.lean)
decide whether a pair of coordinates agrees or is opposite on the section.
[At cap one](GeneralDeltaIP/StarTransfer/Results.lean), with full binary
support, these pairs are exactly the pairs identified by all binary
words. [Each binary class](GeneralDeltaIP/StarGroups/Results.lean) has
its own indicator in the graphic star section. This lets us fix the first
coordinate of each class to one and recover the other signs by comparison.
We check only that the resulting vector belongs to the projected space.
The algorithm can therefore accept additional sections. [A failed test](GeneralDeltaIP/StarPass/Basic.lean)
still implies that the section is unclean, which suffices for the budget.
This avoids testing the cap or computing the saturated reduction.

### Computing the signed comparison and using it for IP

[The terminal computation](GeneralDeltaIP/ForestLimits/Results.lean)
takes the first and last required vertices on each path. Every sufficient
set of terminals contains these vertices. This makes the choice
deterministic and preserves the bound from the existence proof.
[The program](GeneralDeltaIP/ActualProgram/Results.lean) accepts any
fixed support bound per relation. Setting it to three gives the
condition of `82975ffa8d150672` and Part 2 of `7982c65a46aad06d`.
The output is in vertex-by-label order. The input includes the vertex
count so that isolated vertices are allowed.

[The graph and parity solvers](ROUTES.md#ip-from-a-graphic-comparison)
are additional consequences of the lift. The latter constructs a
comparison directly in the supplied column coordinates by reducing
the input coefficients modulo two. The solver does not assume that
this reduction is already saturated. The logarithmic rank loss is
included in the distance bound. Neither consequence constructs a
general regular comparison from an existence guarantee.

## Saturation and recognition, e001c5d5dcba9a11, 7982c65a46aad06d and 001da3e02a387b52

**Fixed cap.** The [saturation program](GeneralDeltaIP/OddCompute/Results.lean)
is specialized to a fixed positive cap D. This is the quantifier order
needed by the IP solver. The research record also discusses a single
binary-time algorithm for unbounded caps. The Lean implementation tests
denominators and computes residues by [lookup](GeneralDeltaIP/OddLookup/Results.lean)
among ratios of normalized minors at the fixed cap. The proof of
termination uses factorization, which the program never computes.

**Alternative signing proof.** The binary path test in 001da3e02a387b52
splits cycles at chords. Here [the signing procedure](GeneralDeltaIP/SignFinish/Results.lean)
builds the rows successively. For two occupied columns of the new row,
keep those columns and all columns outside its support. Try each relative
sign with [the TU test from Paper II](GeneralDeltaIP/SignTest/Results.lean).
Uniqueness of TU signing forces the relative sign along chains through
the unoccupied columns. The [sufficiency proof](GeneralDeltaIP/SignSuffices/Results.lean)
allows whole connected components to switch signs. This characterization
assumes a valid extension exists. [Prefix extension](GeneralDeltaIP/SignExtend/Results.lean)
proves that hypothesis on signable inputs. The algorithm tests the
completed candidate even if the relative sign equations are inconsistent.

**Representation conventions.** The [graphic basis proof](GeneralDeltaIP/PathBasis/Results.lean)
chooses independent vertex rows and identifies all other vertices.
This includes the rank-zero case. The binary programs take the fixed
pair of units in [their input](GeneralDeltaChallenges/SignProgram.lean)
for the literal-free integer machine. [The IP composition](GeneralDeltaIP/GraphRecoverIP/Results.lean)
constructs the pair from the original data for positive dimension and
handles zero dimension separately. The exact tests alone give no guarantee
of finding a nearby regular or graphic space at positive distance.

## Recovering a containing graphic space, 001da3e02a387b52

**Alternative proof using all input pivots.** Let V be the input and W
a hidden graphic space. Interpolate a vector from its readings on the
pivots of V and subtract the interpolant. On W this discrepancy map
has rank d equal to the codimension of the intersection in W. Let t
be the codimension in V, so d + t ≤ b. The pivot readings of W have
rank at least dim V − t. The proof retains every row of V.

Let Q be the span of discrepancies obtainable by a majority of five
sums of at most two input chart rows each. Call a vertex exceptional
if the discrepancy of its incidence row is outside Q. For s exceptional
vertices, [linear elimination](GeneralDeltaIP/EnvelopeTags/Results.lean)
gives vertex tags distinguishing them, changing on at most s + t
pivot edges. Take their [disjoint tag classes](GeneralDeltaIP/EnvelopeSlices/Results.lean).
Each class still has discrepancy outside Q. At most four classes with
the same discrepancy can have boundary size at most two on the pivot
edges, by [the majority argument](GeneralDeltaIP/EnvelopeFive/Results.lean).
The total of the boundary sizes is at most 2(s + t), so
s ≤ 12·2^d + 2t ≤ 12·2^b. This replaces the rooted subtree argument.

Identifying the exceptional vertices gives a graphic subspace of
V + Q. The [dimension bound](GeneralDeltaIP/Envelope/Results.lean)
is b + 12·2^b. The error in passing from V to V + Q is at most b.
The original, slightly looser budgets therefore still suffice.

**Naming parts.** A vertex is represented by its binary path from
a root. Keeping selected coordinates contracts the other edges.
The code guesses a [table of projected endpoint names](GeneralDeltaChallenges/PathLabel.lean)
indexed by the correction class and the original selected entries.
It does not have to guess the contracted tree. Each nonzero projected
path has a [unique unordered pair of endpoints](GeneralDeltaIP/PathCubePair/Results.lean).
The [error argument](GeneralDeltaIP/PathPlanError/Results.lean) only
needs a realization of the internal paths and the differences within
each crossing group. The final positive answer is checked by the
exact graphicness test.

**Assigning blocks and assembling the chart.** In the proof of
[the two trials](GeneralDeltaIP/PathOptions/Results.lean), each
crossing group has a separate label for each end. The first changing
difference at a block gives the two possible parts. At all other
coordinates the test still checks the exact difference. Empty blocks
and dummy marks keep the arrays rectangular. A successful choice
only needs to give [a chart with the required differences](GeneralDeltaIP/PathPaint/Results.lean).
The proof joins all the projected blocks at once. There is no need
to recover a global assignment of edges to the hidden parts.

**Determining positions.** The [exceptional occurrence](GeneralDeltaIP/SlotLinks/Results.lean)
uses one coincident pair for each meeting of groups. Selecting a
subset of the resulting differences records a translation, since
two equal terms cancel over the binary field. For a repeated pattern,
[one leaf](GeneralDeltaIP/SlotAnchors/Results.lean) supplies the common
marks at every other occurrence. The exceptional test handles that
leaf. For an inactive group the [direction argument](GeneralDeltaIP/SlotDirect/Results.lean)
uses a witness where two consecutive groups on a co-occurrence chain
vary together. No nearest occurrence is needed. If the cover gives
two possible positions, [the copying proof](GeneralDeltaIP/SlotUniform/Results.lean)
uses the same representative for all occurrences with the same
active pattern and the same two-position partition. The comparison
at the witness uses the original equalities before copying.

**Testing a common base.** [The auxiliary-edge test](GeneralDeltaIP/PathBundle/Results.lean)
adds one edge for each unknown base. It asks for each offset both
alone and with that edge added. Attaching a leaf at the base proves
necessity. In any recognized tree, even if the extra edge is internal,
[projection](GeneralDeltaIP/PathTwigCommon/Results.lean) forces the
two paths to give the requested offset from the projection of the
edge. This replaces the triangle and independence test.

**Choosing two-valued assignments.** The Boolean solver uses the same
implications. It orders their [predecessor sets](GeneralDeltaIP/TwoChoice/Results.lean)
lexicographically, with a strict superset later. Equal predecessor
sets give mutual reachability. Testing the resulting assignment
avoids a separate topological sort.

## Constructive regular comparison

* **7982c65a46aad06d, Part 1.** [The cut list](GeneralDeltaIP/RegularCuts/Results.lean)
  tries all bounded rectangular predictions. A rank factorization supplies
  a correct prediction across any target cut. This avoids constructing and
  inverting a particular nonsingular crossing minor. Closing a pinned set
  of labels still gives a subset of the required shore.
* [The search](GeneralDeltaIP/RegularAdvance/Results.lean) can remove one
  region even at a balanced split. A mismatched cut has a side with at
  least half of the marks, and its listed refinement admits a lower-budget
  answer. The program tests the candidate regions directly. The proof
  uses the marks only to guarantee success. With regular exterior, continue
  on the remainder if its exterior is regular. Otherwise finish with
  three pieces when the remainder is regular on both restrictions, or try
  both sides at the lower budget. This avoids the binary partition tree
  and sink search. At most three pieces enter the final cost.
* [Minimum separation](GeneralDeltaIP/RegularMin/Transfer.lean) uses
  the earlier classification of large internally four-connected regular
  spaces. [Triangle augmentation](GeneralDeltaIP/RegularAugment/Results.lean)
  uses the earlier exposure lemma across the cut. Clearing the private
  coordinates on the opposite side makes every nonzero boundary reading
  available at a single label. This replaces the appeal to a signed
  factorization theorem at this step.
* [The reverse step](GeneralDeltaIP/RegularExpand/Results.lean) reuses
  the binary gluing lemmas, including degenerate readings on the recovered
  side. [The program](GeneralDeltaIP/RegularHopLoop/Results.lean)
  composes linear relations and takes a single final preimage. It
  enforces all equations of width at most three on the terminal input,
  which includes all the pending ones. The error estimates only need
  nonincrease in both directions. The same recursive error bound applies.

## Clean centers and private blocks

* **Tree pruning** (`d5b46cb4fd52afc5`, `7717900e5695bb05`, `38fba2301c2d0c1a`).
  The [tree builder](GeneralDeltaIP/DisplayTree/Results.lean) uses the
  signed display constructed in Paper II before its final change of
  physical signs. We need its binary projection. An alternative
  [descent proof](GeneralDeltaIP/DisplayScore/Results.lean) charges
  twice the cap plus the sum of the two binary codimensions.
  At an edge with two unclean shores, a failed projection on the opposite
  shore pays for taking a section here, and a failed section pays for a
  projection. Each child has smaller score. With no such edge a
  [count of the incident edge choices](GeneralDeltaIP/DisplayOrient/Results.lean)
  yields a center all of whose wings pass both tests. This avoids the
  loop removing wings. It gives different constants and can change
  which minor survives. The approximation can be incomparable with the
  original space under inclusion. [The procedure](GeneralDeltaIP/DisplayProduct/Results.lean)
  runs in polynomial bit time and produces a product of clean centers.
  Converting these centers to signed matrices and pricing them are separate tasks.
* **Simultaneous signing** (`965da393d6e43b97`).
  [Circuit detection](GeneralDeltaIP/PortDetection/Results.lean)
  proves that circuits outside any proper subspace span a connected
  dependency space. This replaces the shortest-path basis exchange.
  At an order-one cut we splice normalized crossing circuits. Their
  two readings have squared norm `a² + b² − ab` fixed by any shared
  nonzero coordinate. Four splices with equal norm form a parallelogram
  whose increments are parallel modulo the common kernel. One increment
  must vanish in the quotient. [The shore argument](GeneralDeltaIP/PortRigidity/Results.lean)
  then gives a simultaneous signing. The program uses two sets of chart
  equations as in the source. Its [explicit input](GeneralDeltaChallenges/PortProgram.lean)
  has two reading rows and a full triangle, with redundant rows allowed.
  The [general sign finder](GeneralDeltaChallenges/PortLocate.lean)
  needs only the existence of a common signing.
* **Substitution** (`3eb76beea09cabc0`). To realize all three directions,
  [apply circuit detection](GeneralDeltaIP/PortAttain/Results.lean)
  to pairs among the two readings and their difference. The
  [determinant proof](GeneralDeltaIP/PortMultiple/Results.lean) eliminates
  one block at a time with the earlier Schur complement lemma. We
  pad a single port by a zero column and a repeated column, and an
  empty interface by three zero columns. These have no effect on the
  nonzero full-minor magnitudes. The public columns can be rational.
  [The primitive-circuit conclusion](GeneralDeltaIP/PortExport/Results.lean)
  uses Paper II's integral circuit definition, including support
  minimality over the reals and the gcd condition.

* **Signed expansion and additive equations** (`38fba2301c2d0c1a`).
  The [three-site proof](GeneralDeltaIP/PortPolarity/Results.lean)
  uses both directions of the Ghouila-Houri criterion on the three
  rows `x, y, -(x+y)`. The total absolute mass gives at most three sites.
  Parity then makes the signed sum on every pair zero.
  [The graph program](GeneralDeltaIP/ThreeRead/Results.lean) can recover
  a different graph. It tests every ordered triple of labels for an
  equation `x_i + x_j = x_k`. Repeated indices enforce zero coordinates.
  A triple can touch six vertices in this graph. We use the general
  [bounded-support lift](GeneralDeltaChallenges/ActualLift.lean)
  at six, which changes the constants from the three-vertex argument.
  [Signed determinants](GeneralDeltaIP/ThreePowers/Results.lean) have
  magnitude exactly two raised to the binary rank loss when nonzero.
  We combine divisibility with a determinant upper bound to prove this.
  The [panel program](GeneralDeltaChallenges/PortStack.lean) takes the
  private rows and both integer maps explicitly. It returns the signed
  matrix and both parts of the physical stack. Its wing witness proves
  the site and sign conditions for exported pairs. It does not encode a
  site list or require every pair of listed sites as a link.
* **Binary marker changes** (`38fba2301c2d0c1a`).
  We allow a regular wing with three even markers whose individual
  readings need not be determined by its physical coordinates. We
  lift the two chosen residual rows to arbitrary marker words.
  [Matching with a two-row matrix](GeneralDeltaIP/PortJoin/Results.lean)
  realizes their combination and provides two fresh axes, including
  dummy axes. This treats zero, one and two channels in a single chart.
  Inactive channels disappear when we return to the physical rows.

* **Central graph and private components** (`38fba2301c2d0c1a`,
  `d5b46cb4fd52afc5`). We use the binary tree available from Paper II.
  We retain all virtual coordinates during row gluing and impose one
  further match by joining two copies across the corresponding branch.
  We prove the dual projection formula directly. Keeping a single
  marker gives a regular extension with a possibly smaller zero fiber.
  Dropping or repeating its coordinates recovers the desired fiber.
  This avoids a separate proper-tree construction. A matrix node in
  this tree has rank at most five. We can set its readings to zero
  at a cost of at most five dimensions.
* **Searching the two orientations** (`38fba2301c2d0c1a`). Each native
  coordinate starts as a singleton private part. A rational identity
  chart determines the components. The proof only needs every
  quotient functional to read an edge in one common graph. It does
  not assume that private lifts for different blocks are independent
  in the binary comparison. The program tries the other orientation
  on rejection. The product records a separate packing bound for
  the actual signed readings at each leaf.

* **Signed product output** (`38fba2301c2d0c1a`). The comparison retains
  the tree and each factor's orientation. The explicit terminal sets
  include a sign on every active vertex. The packing proof counts
  disjoint vertex sets admitting no consistent signing, including
  pairs with opposite parallel links. To obtain the strongly polynomial
  bound we shorten a greedy basis first, using the factorial of the
  cap to clear the pivot denominators.
* **Potential sections** (`649bcbccfe437923`). Only the existence of
  a suitable section is used for splitting. The Lean result gives a
  uniform small-input threshold for each positive output tolerance.
  It does not compute the section or assert the explicit expansion
  constant of the source. Peeling one height layer at a time gives
  the symmetric bound 3c + 3. The interior margin uses the factorial
  of the minor bound. The proof removes vertices at a controlled
  distance from patch complements. A distance inequality with a height
  allowance implements the propagation of zeros. Coordinate rounding
  proves regularity after the cut. Separation uses geometric
  Hahn–Banach, and rank induction bounds the diagonal error.
* **Splitting the factors** (`8fb83a34d99146b1`). The theorem here
  concerns the bounded-depth products returned by comparison. It
  assumes the minor bounds on both the original and extended stacks
  used by the transfer. It treats the factors successively, preserving
  the total gain and shrinking the support at each step. The bounded
  depth gives uniform thresholds. No constructive splitting procedure
  is required by the pricing program.

* **Polynomial transversals** (`03d84e6d968d51e8`). The bound is
  qualitative. The proof combines triangular expansion on finite set
  families, alternating sums and the prime-power filtration from
  Paper II. It uses finite homogeneous families and coprime return
  arguments without asserting the explicit estimates in the notes.
  All slots use the same support, with simultaneous switches on
  common coordinates. The application only requires a bound for each
  fixed group order and degree.
* **Potential pricing** (`696d3f971f111525`, `e4308bb9ec8de1c6`).
  The formalization uses discrete sorted layers and pairs of reflected
  ranks to pass from the LP to the doubled lattice. The proof of local
  improvement uses complementary integer midpoints. A single selector
  prices all unmarked sites. Each exceptional site is pinned to the
  full private word returned by a marked query. There are fewer such
  sites than the group order bound. A partial three-bit table is
  extended by a Hamming-distance penalty and represented by eleven
  nonnegative bonuses and a constant. The penalty exceeds the entire
  attainable price spread. On a failed trial, a separate acceptance
  test prevents returning an infeasible word.
* **Private flow tables** (`0d281c0d96b3c1da`, `55f5317eef12344d`).
  We keep the signed triple in path order and price the binary box
  directly. A menu includes physical witnesses. An empty menu encodes
  infeasibility. Both pricing problems use the three-terminal displays
  from comparison, with a single packing bound across all components.
  The records also consider separate bounds in individual components.

## Signed flow pricing

* **Scalar realization** (`b1cbb840a7dc7317`). The proof builds a
  rectangular binary flow mesh. Four-term Plücker relations identify
  the price array from the rectangular values. It proves the flow
  realization and polynomial construction used here. It does not
  require a separate tension realization or the stated graph size
  formula.
* **Binary signed transshipment** (`61cdd616858261d0`). The cut-cone
  proof uses integer perturbations on the support and two smaller
  contractions. It avoids an appeal to a perfect matching or max-flow
  algorithm. Two compact price programs use coefficient magnitudes
  at most two. To recover a binary improvement from minimum cost per
  edge, we perturb a scaled displacement using the box tilt. Feasibility
  uses artificial links on two copies. Objective compression supplies
  the bound for iteration. The certificate lowers heights directly in
  the residual system. It lists cuts at vertex levels and proves that
  both shores are unbalanced when needed. An arbitrary cut decomposition
  is unnecessary.
* **Lifted gains** (`4a9fa9feb7ba166b`). We prove the consequence of
  an omitted gain required for repair, for simple cycles and for closed
  walks. We do not assert the full equality of gain spectra or an
  independent directed packing theorem. Linkage minors use a triangular
  specialization. Ordinary vertex frontiers guard near separators.
  Infinitesimal rescaling avoids adjoining square roots. The geometric
  detection argument uses direct subgroup inclusion.
* **Short walks and orders** (`61cdd616858261d0`, `e55682aab8178ec9`).
  The toll calculation reuses Paper II with adjusted constants. The
  order theorem gives a uniform crossing bound for each length limit.
  The pricing application needs no explicit growth rate.
* **Table recursion** (`55f5317eef12344d`). We record the polarity of
  the terminals when gluing the networks. The tie breaker uses the full
  integral absolute distance with a corresponding objective multiplier.
  The program branches on finitely many addition tables. Child instances
  use masks of the permitted slots. In the repair argument the number
  of subgroups bounds the number of trials. Allowing \(2d+6|G|^2\)
  deletions accounts for reserve moves in the lift. Minimal balanced
  realizations and strict growth of attainable marks bound the number
  of simple cycles. The trace records coordinate usage and reduced
  cost. The target mark is checked on the menu choices themselves.
  Recursive restriction compares the price against all inexpensive
  permitted choices. It does not promise that its output is inexpensive.

* **Order and reconstruction** (`55f5317eef12344d`). The search
  fixes the exceptional entries first. A physical vertex is processed
  when the first of its two lifted states leaves the remaining set.
  We charge a table once, when its second placed slot has been
  processed. A change confined to fewer than two slots has zero key
  movement and can be handled among the exceptions. The boundary
  record carries only entries with nonzero contributions on both
  sides. A telescoping sum corrects the difference between when a
  table is charged and when its vertices are processed. The proof
  establishes both feasibility of every accepted path and inclusion
  of a path at most as expensive as an optimum.
* **Time bounds.** Internal table pricing uses polynomial time in
  dimensions and bit width, under a single packing bound across the
  instance. The short-query reduction bounds the width of those inputs
  by a polynomial in the original dimensions. The final IP programs
  have dimension-only operation bounds and polynomial register widths.

## Imported proofs

The replay uses the source trees of the trimodular project at
`cf98bf2cb95a51aec74b015222ebb02f5e083db8` and its pinned Papers I and II
release at `b26a0a2c1f6b689299b1797341abae60898c7f29`.
The original release tree is `1a7cf50dbcd7c3c29ae3bdec5c1bc6264f57c1c1`.
The [partitioned build](../trimodular/low_memory.py) has tree
`2e25da637ad8ad5c3f48a0c2f766eab496687de6`. It uses the trimodular
project's existing partition of private finite checks in `SeymourDecomp`
with kernel decision proofs. Public interfaces are unchanged. The
verification record identifies which variant actually ran.
