# Independent semantic review of Theorem 1.1 and Sections 2–3

PK-agent:algorithm-review. LLM-verified source comparison only. I compared
the TeX in `introduction.tex`, `reduction.tex`, `algorithm.tex` and Appendix
A.1–A.2 with the statement index, challenge definitions, Lean proofs,
implementation notes and the pinned `.lake/papers` tree. Paths below are
relative to `TrimodularIP/` unless otherwise stated. This review is separate
from kernel replay and ledger verification. The structural results and
imported libraries are used at their stated interfaces.

After the initial independent review I contributed the row-count
strengthening in the mathematical trial definitions and proofs, and
`Adaptive/Divide.lean`. Those changes need separate review. Here I take
their interfaces as given in assessing the new machine code by other
authors. The declaration comparisons are in `adaptive-bits.tsv` and
`adaptive-recovery.tsv`.

## Follow-up on the one-call reduction and rational displays

This source recheck supersedes the earlier dependency trace through
`Timing/Reduction` and the paragraph on `Timing/Invoke` below. I retained
those observations as a record of the earlier construction. I contributed
`SingleCall/Invoke.lean`, so I rely on the separate declaration review in
`single-call-final.tsv` for that file. I checked the current source hashes
against both single-call batches, both fraction and display batches and
the two adaptive batches cited above. I did not run a new build.

**Challenge and Proposition 2.3.** The expanded challenge, the three
maximization outcomes and the acceptance application in `../audit.py`
still agree with the contract described below. The proof in `Main.lean`
still supplies `UnitBox.binarySolver` to `trimodular_of_unitBox`. That
implication in `UnitReduction.lean` now uses `SingleCall.compose`.
The same `SingleCall.reduction` supplies both this composition and the
standalone `SingleCall.timed` in `SingleCall/Reduction.lean`. This resolves
the earlier concern about expressing the one-call limit independently of
the chosen solver.

* `SingleCall/Contract.lean` fixes two programs and all five exponents
  before the instance. Preparation on the original input produces a skip
  marker or one encoded box. The request is fixed before the universal
  quantifier over valid replies. The decoder receives just the original
  input paired with that reply. Its uniformity follows by indexing its
  runs by **all** valid input and reply pairs together. This includes
  every optimal witness when the box has ties. A skipped request requires
  the distinguished empty marker. Neither stage receives a solver.
* `SingleCall/Lineality.lean`, `Window.lean` and `Active.lean` retain
  arbitrary rank, skip the zero-variable and LP-infeasible cases, and
  bound each active dimension by 7mn in the original dimensions. The
  message width has a bound (m+n+2)ᵏ independent of coefficient length.
  Full column rank and rank-order minors bounded by three are checked
  on the actual queried matrix. The mask and integral objective are
  included in the encoding. Both stages have time parameter m+n.
  Decoder width is charged against the paired input, including the
  reply. In the composition the binary solver's own bound controls that
  reply on the short query. The reply is stored before decoding. The
  one-request interface and zero external machine calls are compatible
  because the composed program runs the solver internally.

**Lemma 3.1.** The explicit fraction interface now covers arbitrary
rational LP displays. `SearchCode/FractionSeparation.lean` still assumes
integral displayed coefficients and right hand sides. Its empty and
zero-dimensional branches cover the boundary cases. In
`SearchCode/Display.lean` each augmented row includes its right hand side
and is scaled by one positive common multiplier. This preserves every
real inequality and hence the whole projection. The computation reads
the supplied numerators and positive denominators directly, including
unreduced presentations. The variable count survives an empty row array.
`SearchCode/DisplaySeparation.lean` preserves the enclosing data, oracle
input, hidden set, acceptance predicate and half-margin guarantee.
`displaySeparation` chooses a single program and both degrees before
**all** instances and presentations. Scaling is charged against the
original display. No integral-display restriction remains at this endpoint.
The earlier rational-register theorem remains available separately.

## Main finding

The revised construction resolves the earlier concern about hard-coding
the unknown weight bound. The main theorem proves existence of one program
and fixed degrees before the instance. The construction also gives an
adaptive schedule whose code uses the number of rows and the current trial.
The absolute weight bound controls its cost.

**Final check of the challenge.** The standalone file
`../challenge-trimodular.lean` imports only `TrimodularChallenges.Main`.
Its `rfl` example identifies the expanded proposition definitionally with
`Trimodular`. The example alone checks the contract. The proof is
`GroupOptimization.TrimodularIP.trimodular` in `Main.lean`. The acceptance
step in `../audit.py` inserts the solution import, includes the challenge
text and applies that proof directly at type `challengeTrimodular`.
Printing the axioms of the proposition alone would not check the proof.
This was a source review of the final chain, without a new build.

I found no outstanding discrepancy in the challenge hypotheses, result
encoding, or resource quantifiers. I rechecked the files in the two
adaptive review batches against their recorded hashes. The earlier
concerns about a fixed trial ceiling, unrolled restart depth and duplicate
evaluation of the trial to recover its payload are **resolved**.

### How the adaptive program stops

The parameter discovered by doubling is a trial sufficient to settle
the current instance. Nothing requires recovering the value of R or
proving that the final trial is large enough for every other instance.
`RecoveryCode/Trial.lean` separates the two directions. Any actual stop
is sound. Reaching either sufficient bound forces a stop. A negative
answer at the initial lower endpoint rules out every feasible integer
point. For a candidate, the exact integer quotient check tests all
final fixed equations and the attained threshold. Fixation transports
feasibility back to the original box, and the upper endpoint rules out
a strictly better point. This allows early success even with provisional
false positives. The machine restores the original objective order.

* `Adaptive/Token.lean` chooses a single program and both degrees before
  **all** T ≥ 2. Its internal input carries the unary trial and the exact
  quota (m+1)^(2340 T). Both contribute to size. This alone would be
  insufficient for the original input. `TokenCode.lean` builds the first
  quota at T = 2 from m and squares it on each doubling. The bounded
  `TimedTests` result now follows separately by computing the padding for
  bounded trials. `Main.lean` uses `paddedTests` directly for optimization.
* `BitCode/Digits.lean` indexes all depth-K leaves by base m+1 digits,
  including the do-nothing digit. `every` proves coverage and `storage`
  bounds the traversal register. `Batch.lean` tabulates the leaves under
  the paid count and either locates a qualifying point or proves failure
  across the entire range. `Composition.lean` supplies this procedure on
  variable K. `FallbackCode/Fallback.lean` passes 2340 T for the **current**
  T. The earlier ceiling-dependent enumeration is gone.
* `RecoveryCode/Access.lean` obtains one tester for all legal queries.
  Its abstract extension outside the promise is irrelevant on every
  machine call. `Transition.lean` constructs a driver before the mass
  theorem is used. The combined stop bit and candidate are computed
  together and shared before branching. Halting freezes the state.
  A failure doubles the trial and updates the quota. No table of trial
  answers or weight estimate enters the solver input.
* `History.lean` proves that each live iteration i has T = 2^(i+1),
  i+1 ≤ ⌈log₂ R⌉ and T < 2R for **every** valid R ≥ 2. The active state
  is polynomially bounded using this absolute constant. A newly halted
  payload is bounded by one transition on an active state and subsequent
  rounds leave it unchanged. A failed trial also has T < m by the
  strengthened guarantee. Thus m+1 rounds suffice including m = 0.
  `Doubling.lean` computes that counter directly and invokes the counted
  loop with the reachable-state storage proof. In `SearchCode/Binary.lean`,
  `Binary.loop` builds the instruction from the counter, initialization
  and body. Its storage estimate enters `rescale`, which keeps the same
  program and changes the bounds. Thus the estimate supplies no executable
  constant. The mass theorem is also instantiated in the termination
  proof because `Outcome.final` quantifies over valid bounds even for
  the row-count alternative.
* `TrialCode.lean` sequences the lower endpoint into the fixing procedure
  and shares the resulting box and candidate. `Midpoint.lean` and
  `FixCode.lean` branch before testing an already closed interval or a
  previously fixed row. The number of live trials is distinct from the
  padded round count.
  The machine cost judgment counts external oracle queries, without an
  internal counter for threshold subroutines. The mathematical bisection
  and fixation call estimate should not be read as an exact count of
  invocations in inlined code. The machine checks polynomial time and
  register width directly. This is a proof of program existence, with
  no claim that an executable file has been extracted from Lean.

## Theorem 1.1

The statement at `introduction.tex:66` agrees with
`../TrimodularChallenges/Main.lean`. The program and both degrees precede
the instance quantifier. Only A, b and a fraction array for c are encoded.
The lengths of b and the numerator array recover both dimensions even with
empty arrays. Positive denominators allow unreduced rational inputs.
`Challenges/GroupConstrainedIP/MatrixPromises.lean` in the dependency tests
order rank over ℚ, with both row and column selections arbitrary. Repetitions
add only zero determinants and order zero has determinant one. There is no
all-minors or full-rank side condition at the top.

`Instance.Correct` checks integer infeasibility, feasibility and dominance
over every integer competitor, or an integer base point and an integral
direction with nonpositive constraint displacement and **strictly positive**
gain. `Reduction/Lineality.lean` negates the numerators and proves the
minimization-to-maximization equivalence for all three answer constructors.
The rank reduction retains a possible improving kernel direction. An LP
ray alone cannot satisfy the unbounded reply.

The dependency's `Challenges/GroupConstrainedIP/Minimizer.lean` requires the
same successful `IExec` to return the encoded answer, make zero calls, spend
at most (m+n+2)ᵈ time and use at most (m+n+input.width+2)ᵉ register bits.
`Challenges/Model.lean` has finite code, deterministic operations, a silent
oracle, positive-divisor integer Euclidean division, unary index word charges,
and a step cost quadratic in input and output words plus one. Rational
registers count as one word, with a separate maximum width. Thus index and
explicit vector operations are charged. Binary-time conclusions here use
the usual polynomial bit simulation on bounded-width operands. These
endpoints do not themselves formalize a separate Turing-machine simulation.

I traced `Main.lean` through `UnitReduction` and `Timing/Reduction` for
the outer reduction. `RecoveryCode/Decision` applies `Recovery.solver`
to `timedCompression`, the padded tests and `chargedWeight`. The last
comes from the gain bounds in `Structural.lean`. `SearchCode/Adaptive`
supplies the tests via `TestCode/Timed`, `SearchCode/Fractional` and
`FallbackCode/Applied`. The latter uses the timed representative and
the variable-depth nearby search. This closes the subroutine hypotheses.
The imported LP, TU and lineality routines enter below the final theorem.
I found no use of the desired top-level solver as an input to that chain.
The mathematical `Short.Trace` is auxiliary and would be insufficient alone.

## Section 2

**2.1(a)** `Toolkit/Basis.lean` uses bijective coordinate restriction for
any basis and proves TU, identity rows and the converse circuit-column
assertion up to sign. This gives ternary entries. In
`Representatives/Integral.lean`, `tuIntegralRepresentations` minimizes over
real competitors, with integral output and independent support. The input
row can be any given representation. Its signed version respects weak signs
including prescribed zeros, as in the appendix. Zero weights are allowed.

**2.1(b)** `Toolkit/Minor.lean` produces actual TU equations. Coordinates
outside a restriction or removed by a projection are zero-padded.
`Toolkit/Section.lean` fixes the specified coordinate basis of the projection
kernel, with one linear right inverse preserving both lattice points and
circuits. These are simultaneous properties of the same map.

**2.1(c,d)** The imported conformal decomposition and
`Representatives/Lattice.lean` give real weights, positive integer weights
for lattice inputs, and additive subgroup generation on the support of a
nonnegative vector. `Toolkit/Timed.lean` and `Toolkit/Rational.lean` encode
the exact rational sum with positive conforming terms and zero padding,
including the zero vector and empty coordinates. The algorithm takes the
equations and fractions alone. `Representatives/Projection.lean` gives
both signed lifts with the same visible circuit, including empty support.

**2.1(e)** `Toolkit/Graph.lean` takes an arbitrary column basis and the
no-vanishing-position premise. Equivalence closure of fundamental incidences
equals common-circuit membership. Closure under cutting to component unions
gives the direct sum by disjoint supports. Each piece is a connected TU
kernel. `Representatives/Components.lean` proves simultaneous detection,
the exact two-circuit sum and lattice generation for a nonzero form.

**2.2(a,b)** `Sites/MarkRounding.lean` quantifies over the closed interval
[0,1], the whole nonnegative cone and all real kernel vectors for equality.
It gives the required cardinality and domination, and a disjoint covering
for p = 2 or 3. Empty classes are allowed, necessarily so for empty S.
`Toolkit/SplitTimed.lean` uses the matrix, mask and p encoded by a length-p
array of ones. It returns p masks and requires no partition witness.

**2.3** `Reduction/OneCall.lean` and `Reduction/Query.lean` describe the
query after rank reduction. In positive reduced dimension n, at most 6mn
private columns and as many new rows give the claimed O(mn) dimensions.
The matrix entry bound is 3, offsets have magnitude at most 6n, and the
objective has polynomial bit length. The strip difference is strictly below
12n² in ℓ₁. `Timing/CompressionInput.lean` demands sign preservation at
this cutoff and a dimension-only output bit bound. The timed proof uses
its own compression theorem, so the general Frank–Tardos formula is not
needed. The split preserves full rank and the maximal-minor bound. The
ordered encoding includes the fixed mask and padded integral objective.

I found one solver invocation in `Timing/Invoke.lean`, consumed once in
`SolveWindow` and passed through `Finish` and the lineality decoder.
Zero reduced dimension and the LP-infeasible path need no box query.
An improving ray is saved while solving the feasibility problem at price
zero. The dimension and width of the **actual** query are bounded before
charging it. The one-call property is visible in the construction and
mathematical query contract. The final implication
`trimodular_of_unitBox` does not expose a machine subroutine counter.

## Section 3

**3.1** `Algorithm/Projection.lean` uses a projected rational inequality
system, with real projected membership. `SearchCode/Problem.lean` requires
one supplied procedure on all rational members, with bounded coordinates
and margin 1/2 on every hidden point or an accepted reply. The encoding
contains the explicit LP, machine units and enclosing data. No description
of S is required. `SearchCode/Separation.lean` checks LP emptiness first,
then handles k = 0 by one query. `Algorithm/Margin.lean` uses 1/(4k),
1/(4k²), mesh denominator 64k⁴, progress 1/(32k³) and 32k⁴+1 steps,
matching the strict stopping inequality. The result certifies emptiness
or returns the answer, without a closure, convexity or rationality premise
on S.

**3.2(a–d)** `../TrimodularChallenges/Chart.lean`, `Positions.lean` in
that directory and `Algorithm/Thirds.lean` retain row indices, repetitions
and the inward orientation, including fixed rows. They give existence and
every nonsingular tight basis, least denominator by divisibility, p = 2 or
3, determinant magnitude p, TU with identity rows, and all transformed
minor bounds 3/p. The congruence kills B, has nonzero target and gives an
iff on all integer chart coordinates. Both loose signs have the bound 3
on circuits. Identity rows ensure that an integral image already has
integral preimage. For thirds the complemented values are 1/3 and the
common residue has target 2. The ray definition uses gcd one and real
extremality. The bijection, binary images and both decompositions are
explicit, with an empty sum available at zero.

**3.3(a,b)** `../TrimodularChallenges/Bits.lean` enforces independence
over ℝ, a nontrivial modular dependence supported on J and the stated sum
of distances. `BitCode/Reference.lean` computes the prime from an extended
basis and takes neither prime nor dependence as advice. The mathematical
enumeration has (m+1)ᴷ indices. More than K exceptions gives the ternary
cut with margin at least one in the required direction. Successful replies
include an integer witness. `Algorithm/PositionCost.lean` passes the whole
lattice congruence to the integer images and `SupportCode/Rows.lean`
computes the mask from padded chart, representative and position costs.
The time statement uses the full encoding, including t. The wording at
`algorithm.tex:201` that lists only m, n and the size of u needs the
standing short-data convention for all other inputs, including t, to
deduce that literal estimate. An unrestricted threshold has no such bit
bound merely from being integral. This does not affect the binary bound
for the enclosing solver.

**3.4** `SearchCode/PriceCertificate.lean`, `InnerCode.lean` and
`Inner.lean` read the box, objective, threshold, rational u and v, and B.
They do not read the real loss form, a solution, or the mass witness.
The target premise only needs existence of a qualifying point for each
cheap target, which follows from the paper's prescribed point.
`Algorithm/Slabs.lean` proves the prescribed point in the application.
The price condition includes both coordinate bounds, budget T and unit
coverage of every charged ray. Extension to padded prices transports
emptiness back to the original system. The third reply is a distinguished
tag with a correctness proof of infeasibility, without a separately
encoded Farkas witness. The consequence for integer existence holds at
T ≥ R, and reaching the tight row count independently precludes the third
reply. The fallback uses the 1/2 test, doubled price and factor 1170.

**3.5(a,b)** `TrialAnswer` in `../TrimodularChallenges/Threshold.lean`
forces yes whenever a qualifying point exists, and the converse for any
valid R ≤ T or when T reaches the row count. The proof branches on the relaxation without a threshold
constraint, handles an integral optimum and all-tight charts, and uses
the odd minimum with a secondary weight in the denominator-two case.
`Algorithm/Transfer.lean` includes equality at g = 2δ in the small-gap
case when δ > 0. Zero loss can enter the shift case. `ShiftVertex.lean`
establishes the new vertex and denominator three. The nested searches
preserve the one-sided guarantee. The machine units in `TimedTests` are
fixed constants supplied by the caller. For the general TU-label problem
with arbitrary cost, a nontrivial kernel can cause unboundedness, as
`../notes/timing.md` observes. The direct routine allows that outcome.
The chart applications do not assume a minimizer in an unbounded problem.

**3.6** `Algorithm/Objective.lean` proves the exact factorial bound for
real feasible points. `Bisect`, `FixAll`, `Trial` and `Double` give the
mathematical search, including nonmonotone provisional yes answers.
The machine uses a different bracket. `RecoveryCode/Weights.lean` scales
the objective on basis images by det(B)² and compresses it. Feasible
integral differences there have ℓ₁ norm at most n, preserving order in
both directions. `Window.lean` shifts by the basis offsets and uses a
counted halving budget. This also handles zero objective. Row fixing and
complementation retain admissibility. The final check tests consistency
and qualification, and the bracket excludes any better integer point.
The zero-variable path checks idempotent integral offsets and fixed
zeros directly. `RecoveryCode/Solver.lean` and the challenge
`BinarySolver` use the original objective and charge m+n+input.width
for time. They establish polynomial binary optimization under precisely
the full-column and rank-order promises. The predicate in
`TestsReduction.lean` takes the padded solver as a hypothesis and
`Main.lean` supplies that solver without any remaining machine premise.
