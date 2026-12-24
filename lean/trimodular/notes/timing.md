# Machine proofs

## Equation (tu-label) and Section 3

`Timing/SmallOrders.lean` specializes Paper II, Corollary 5.4
(`inequalitiesAndCoordinateBounds`). The two constants for the two fixed
cyclic groups are absorbed into one pair of exponents. This includes the
full coordinate bounds and equality flags of that corollary. The same
machine works in both cases.

`Timing/Solve.lean` adds the conversion for rational costs on the positions
of the binary vector `D y`. `Label.timedLabel` takes the modulus as an
index, the original matrix, a bit for each fixed position, the integral
label row, an integral representative of the target residue, and the
numerator and denominator arrays. The answer is either an infeasibility
certificate in the sense of Paper II's `IP.Answer` predicate or an integer
minimizer. No improving direction is possible for this cost, even when
`D` has a nontrivial kernel. `Label.optimizeAct` accepts the two initial
units already built by a caller.

[Standalone](../TrimodularIP/Timing/Standalone.lean) proves
`Label.timedLabelAll` and `Label.timedDirectAll` with no positivity
requirements on either dimension. With a nonempty cost vector, a positive
denominator supplies the rational unit. With no cost entries the machine
[tests the target for zero](../TrimodularIP/Timing/TargetSeed.lean).
If it is nonzero, division by itself and a count up to the positive modulus
give the two units. This also handles nonzero multiples of the modulus.
If the target is exactly zero, the
[all-zero point is optimal](../TrimodularIP/Timing/EmptyCost.lean),
including for the secondary objective. The machine can
[output that point](../TrimodularIP/Timing/ZeroOutput.lean) directly
from the column count and the zero register.

The lexicographic rule in `Timing/Cost.lean` clears denominators with the
Paper II certificate routine and multiplies by the number of rows plus
one before adding the weight. This realizes the secondary minimum in one
call. Both this construction and the entry-by-entry conversion to the
cyclic group use the costed programs from Paper II. Private proof details
used to run the dependency on low-memory machines are described in the
[build notes](../README.md).

**Issue in the general wording of (tu-label).** With arbitrary `w` and
rank-deficient `D`, the objective can be unbounded. For instance take
one variable, a single zero row, label and target zero, and cost −1.
[DirectCode](../TrimodularIP/Timing/DirectCode.lean) retains all three
outcomes of Paper II in `Label.directAct` and hence `Label.timedDirectAll`.
The two-outcome interface above covers the position-cost applications.

## Proposition 2.3

The strongest standalone endpoint is
[`SingleCall.timed`](../TrimodularIP/SingleCall/Reduction.lean).
Its [contract](../TrimodularIP/SingleCall/Contract.lean) separates the timed
preparation and decoding programs. There is only one optional request.
Every valid reply is accepted, independent of which optimizer it encodes.
For each request both dimensions are at most 7mn. The payload width has
its own polynomial bound in m+n. The reply has at most 14mn+3 words.

### Composition used in Theorem 1.1

[Main](../TrimodularIP/Main.lean) uses [composeCramer](../TrimodularIP/SingleCall/Cramer.lean).
[Measured dispatch](../TrimodularIP/SingleCall/Measured.lean) checks the
tag before solving and pairs the reply with the original input for decoding.
For a request with positive column count, [byAllowance](../TrimodularIP/SingleCall/Allowance.lean)
computes W = (m + n + 2)^k from the original array lengths. The degree k
comes from the bound on the query dimensions plus encoded width. This
works after lineality removal and needs no operation for measuring the
width of a register. Zero columns are handled directly.

[cramerSolver](../TrimodularIP/RecoveryCode/CramerSolver.lean) receives W
as an index alongside the query. Its time parameter is the query dimension
sum plus W, polynomial in the original dimensions. It uses the objective
as received, so the only compression in this composition is the one in
Proposition 2.3. The active invocation is internal. The external oracle
counter in `Runs` stays zero.

### Other composition results

[UnitReduction](../TrimodularIP/UnitReduction.lean) and
[Once.run](../TrimodularIP/SingleCall/Invoke.lean) allow an arbitrary
`UnitBox.BinarySolver`. That interface takes no W. The standalone proof
[UnitBox.binarySolver](../TrimodularIP/Main.lean) satisfies this interface
by compressing prices in basis coordinates to obtain a computable search
budget. Both versions use the same adaptive loop.

The [alternative direct composition](../TrimodularIP/Timing/Reduction.lean)
also proves `trimodular_of_compression_and_box` under two hypotheses.

* `Short.TimedCompression` requires a single strongly polynomial program
  returning a short signed representative at cutoff 12n². The bit bound
  for the result is independent of the input price width.
* `UnitBox.BinarySolver` requires a single program, with polynomial
  binary time, for optimizing a linear form on a full-column-rank
  integral unit box with maximal minors of magnitude at most three.

The proof combines the earlier lineality reduction with an actual
full-column program. [Empty](../TrimodularIP/Timing/Empty.lean) tests
every inequality directly when n = 0, including empty input. Otherwise
a positive denominator supplies the unit registers. The basis, signed
adjugate and change of variables are computed before invoking Paper II's
column-space proximity routine. [Finish](../TrimodularIP/Timing/Finish.lean)
branches on its answer. In the feasible branch the program retains any
improving direction and works with price zero in that case.

The program floors the vertex and computes both endpoints of the window.
It uses separate integer divisions for the lower and upper rounding,
where the manuscript shares a quotient and remainder. It numbers the
private columns by selecting from an m by 6n grid with an order-preserving
index map. In this direct composition [Invoke](../TrimodularIP/Timing/Invoke.lean)
contains the only call to the unit-box routine. Its input width and dimension bounds
are proved before charging that call. [SolveWindow](../TrimodularIP/Timing/SolveWindow.lean)
drops the private variables, translates back and uses proximity to
recover the working optimum. The final step applies the unimodular map
to the answer, including the saved ray in the unbounded branch.
