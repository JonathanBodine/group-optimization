# Reduction and challenge audit

This is an LLM comparison of Sections 1 and 2 against the declarations in
`results.tsv`, including the new endpoints in `TrimodularIP/Main.lean`.
It distinguishes the mathematical reduction, the executed program and the
machine cost convention. I authored parts of `Toolkit` and the recovery
and fallback code. The conclusions about those parts complement the
other agents' independent declaration reviews. I did not author the main
challenge, the final assembly or the general-rank reduction.

## Theorem 1.1 and the challenge

The statement of `trimodular : Trimodular` matches the optimization claim.
`challenge-trimodular.lean` checks the expanded proposition by definitional
equality. Its only imported local statement is `TrimodularChallenges.Main`.
The standalone challenge and the named predicate have the same definition.

| Question | Source check |
| --- | --- |
| Uniformity | One `ICode` and two natural exponents are existentially quantified before the instance and the determinant promise. No group parameter, rank, bound on dimensions, trial, LP program, advice or coefficient-dependent exponent is a free argument. |
| Domain | The matrix and RHS have entries in ℤ. `Fractions n` supplies integral numerators and positive denominators, allowing unreduced inputs. Only these arrays are encoded. The objective length supplies n even for a matrix with zero rows. There is no nonempty dimension premise. |
| Determinants | Paper II's `IP.RankMinors A 3` quantifies at the rank over ℚ. Its selections can repeat indices, which only adds zero determinants for repeated rows or columns. The order-zero determinant is 1. There is no assumption on smaller minors or matrix entries. |
| Answers | `Instance.Correct` rejects exactly when no integer feasible point exists. An optimum is an integer feasible point dominating every integer feasible point in the maximization order. The unbounded answer supplies both an integer feasible point and an integer direction with Ad ≤ 0 and strictly positive rational objective. A direction by itself cannot certify feasibility. |
| Machine guarantees | The same `IExec` run has zero oracle calls, time at most (m+n+2)^d, and maximum register size at most (m+n+input.width+2)^e. The accepted `ipAnswer` is the output of this run. No separate fast run and correct run are quantified. |

### Exact model comparison

The imported definitions are in Paper II's `Challenges/Model.lean` and
`Challenges/GroupConstrainedIP/Minimizer.lean`. I compared them with
`manuscripts/group-constrained-ip/sections/foundations.tex` §2.1 and
`verification.tex` Appendix J.

* A bit or rational register occupies one word. Index i occupies i+1 words.
  Pairs add one word to their components. A length-k vector adds k+1 words
  to its entries. Thus a large binary coefficient cannot serve as a cheap
  index or loop bound. Rational width is the normalized numerator and
  denominator bit size, maximized over the registers. The input fractions
  themselves are separate integer registers, so unreduced encodings are
  charged at their actual sizes.
* A primitive costs (1 + words read + words written)². Combining runs adds
  their times plus one and takes the maximum width. Pair formation is
  charged explicitly. Loops and tabulations pay the sum of body costs and
  quadratic overhead in the iteration count. The tests and the chosen
  branches are accounted for in `IExec`. Integer division requires two
  integral registers and a strictly positive divisor and gives Euclidean
  floor quotient and remainder, including for negative dividends.
* The strong time measure excludes numerical width. `Program.subroutine`
  transports callee time only after its dimension charge has a time bound.
  It transports callee register sizes using the actual input-width bound.
  `Act.finish` supplies the final degrees. The silent machine cannot query
  any external service for a solution. The strong result uses the standard
  fixed coefficient one of `Solves`.
* For `BinarySolver`, the size parameter is m+n+width. For a dense input
  these dimensions and the maximum register width are polynomially
  equivalent to total binary length. The count of entries is quadratic
  at most in the dimension sum. Consequently ordinary binary arithmetic
  can simulate the bounded-width runs in polynomial bit time. In the
  main theorem time is charged against m+n alone. The proof of the
  reduction bounds the box width by a dimension polynomial before using
  this binary subroutine.

## Proposition 2.3

`trimodular_of_unitBox` consumes exactly `UnitBox.BinarySolver`. The
latter optimizes an integral objective over a full-column-rank integral
unit box with rank-order minors bounded by three and an explicit mask for
rows fixed to zero. It accepts all such input widths. The caller constructs
only short boxes. Here k denotes the rank remaining after reduction, m
the original row count and n the original column count.

1. **Rank and sign.** `trimodular_of_fullColumnMin` uses Paper II's
   `removingLineality` at determinant bound three and a trivial labeling.
   Its two maps factor the original matrix through k columns and recover
   the original outcome from a single reduced reply. The quotient has a
   trivial group. The preprocessor also handles an improving kernel
   direction when the quotient problem has a feasible point. Negating
   the rational numerator vector changes maximization to minimization.
   `correct_reverse` transports all three answer types. At n = 0 the
   sign is vacuous. The zero-variable program checks the RHS directly,
   including when k = 0 after reduction. Otherwise a positive denominator
   supplies machine units internally.
2. **Small coefficients.** `transformationCode` computes a greedy
   row basis B and the basis change. `transformation_spec` proves
   `Normalizes` for that very computation. The determinant magnitude is
   1, 2 or 3. In the two prime cases the selected nonzero residue may
   occupy any pivot column. The integer transformation is unimodular,
   keeps full column rank and maximal minor magnitudes, bounds all new
   entries by three and keeps the block needed for the difference bound.
   Denominator clearing after the rational lineality reduction gives
   the transformed integral maximization cost −clear(c)U for the reduced
   minimization problem, with a strictly positive scale factor.
3. **Proximity.** `Short.preprocess` uses Paper II's
   `proximityInColumnSpace` with the one-element group and bound three.
   Infeasibility can stop immediately. In the other cases the proof uses
   rational vertex fractions, LP feasibility and retention of an integer
   working optimum within 3k in the row image whenever the integer set is
   nonempty. The LP-unbounded branch keeps an integral improving ray and
   switches to zero working cost. Infeasibility of the subsequent integer
   problem still takes precedence.
4. **Window and compression.** Flooring the vertex and using the offset
   M(v−⌊v⌋) gives magnitude at most 3k. The endpoints are the ceiling at
   −3k and the floor at +3k, with the latter capped by b−M⌊v⌋. Their
   magnitudes and interval widths are at most 6k. Nonempty intervals are
   proved before taking natural widths. Separate divisions for lower and
   upper rounding preserve the endpoints. The retained block gives
   strict ℓ₁ distance below 12k² for any two allowed integer points.
   `Preserves` compares nonnegativity in both directions. Applying this
   also to the negated difference preserves ties and both strict signs.
5. **Executed weight reduction.** `timedCompression` constructs a signed
   integer vector with entries of magnitude at most 2^((k+2)^f) for a
   fixed f. It uses the verified sign-rounding program and a paid dialogue
   simulation at cutoff 12k². This supplies the needed polynomial width.
   The proof does not claim the general Frank–Tardos numerical estimate
   for arbitrary inputs and cutoffs. The separate `compress_exists` and
   `cap_bits` give the mathematical witness used in `Short.oneCall`.
   That sharper existence bound is not the runtime width estimate.
6. **Split and dimensions.** `column_count` gives exactly max(width−1,0)
   private columns per row. Width zero fixes the retained row to zero.
   The other blocks have the private bits and final residual prescribed
   by the manuscript. With r private columns, r ≤ 6mk, the box has m+r
   rows and k+r columns. A call requires k ≥ 1, hence m,n ≥ 1 and both
   dimensions are at most 7mn. `split_full` and `split_minor` preserve
   full rank and the maximal-minor bound. Entries have magnitude at most
   three, offsets at most 6k and private objectives zero. `packed_width`
   bounds the encoded width by (k+2)^f + 6k + 6. Together with the row,
   column and mask sizes this bounds the total binary length.
7. **One call and recovery.** `Short.OneCall` states the full-column
   mathematical alternatives, short query and fixed decoder for any valid
   reply. In the executed reduction the only box invocation is
   `Short.Translation.invoke` in `solveWindow`. The rank reduction uses
   one full-column reply. The empty and stopped branches cannot reach
   the box call. The active branch passes the single reply through
   translation, restoration of the solution and saved direction, then
   the quotient decoder. The proof uses the reply once in each enclosing
   program composition. The machine's `calls = 0` counts oracle requests.
   The single box invocation is an internal composition, so its count is
   established by this construction and the separate mathematical
   one-call specification, not by that oracle field.

## Remaining statement checks

### Theorem 1.2

`Representatives.representingCongruence` covers arbitrary real
nonnegative x and c on a TU equation kernel, p ∈ {2,3}, the absolute
bound three on all signed circuits and lower payment one on the
nonnegative charged circuits. Its output is integral and agrees modulo
p on **all** integral points of the kernel. The weighted absolute cost
bound is 1170 cx. `RepresentativeCode.timedKernelRepresentative`
adds the direct rational-input algorithm. It takes exactly the equation
matrix, p, h, x and c, and has an `ICode` bound with size m+n. The
computed TU column generator and the empty-vector branch are in
`RepresentativeCode/Kernel.lean`. The price fallback calls the
column-space version `timedRepresentative` directly, since the position
chart already gives those columns. The general equation-kernel
interface need not occur in the main theorem's proof graph.

### Theorem 1.3

`chargedWeight` proves `WeightOfChargedCircuits`. A natural bound
R ≥ 2 is quantified before all dimensions, matrices, losses, queries
and representations. `MassRows` requires all identity rows, at least one
loose row, all stacked square minors bounded in magnitude by one, and
the shared nonzero reduction of 3F. `MassData` adds nonnegativity of L on
the cone, 0 ≤ Dz ≤ 1, −1/3 ≤ Fz ≤ 2/3, Lz ≤ 2 and strict loss above one
for every integral target in the box. `TargetResidue` tests residue two,
and `Charged` tests any nonzero residue. A finite index family with
nonnegative real weights handles repetitions. Zero terms may be
arbitrary. The support-circuit encoding of a positive-weight ray is
equivalent to primitive integral extremality by `positionRay_iff`.
See [structural coverage](structural-coverage.md) for the discharge of
the integral and signed packing steps.

### Lemma 2.1

| Clause | Check |
| --- | --- |
| (a) | `any_basis` applies to any bijective coordinate restriction and gives a TU generator with identity rows. `circuit_column` includes either orientation. The TU one-entry minors bound each coefficient by one. `tuIntegralRepresentations` permits zero weights and minimizes over all real representatives or, with the signed flag, the conformal representatives. Independence concerns the positions in the support. |
| (b) | `subspaces` gives TU equations for both restriction and projection. Projected coordinates are retained as zero rows. `section_preserves` zeros the chosen coordinate basis of the kernel and preserves lattice points and circuits. |
| (c) | Paper II's `Circuits.decomposition` gives the real conformal statement from stability, supplied by `stable_null`. `integralDecomposition` gives positive integer coefficients and `positiveGenerators` the supported lattice. `timedDecomposition` supplies the rational algorithm. Its zero-weight, zero-vector slots are padding. |
| (d) | `signedLifts` gives both choices of weak sign on the support of the original nonnegative vector, with a circuit of the projection as input. |
| (e) | `fundamental_components` identifies the graph and circuit components under the nonvanishing premise. `fundamental_direct` gives closure under zeroing unions of components, hence the coordinate direct sum. `fundamental_connected` proves each piece is a connected TU kernel. `bothForms`, `splitForm` and `generatesForm` give simultaneous visibility, the two-circuit decomposition and lattice generation. |

### Lemma 2.2

`Sites.tu_mark_rounding` covers λ ∈ [0,1], domination on the whole
nonnegative cone, the real cardinality lower bound, and the disjoint
partition for p = 2 or 3 with equality on the entire real kernel.
`Toolkit.timedSplit` returns p masks. Its literal-free input encodes p
as a length-p array of ones over ones. This is a fixed-size encoding
of the small modulus and supplies an arithmetic unit even for empty
arrays. It contains no solution data.

## The trial and recovery interfaces

`SearchCode.Adaptive` closes `UnitBox.paddedTests` from the fractional
procedure and both fallback routines. One machine handles all T ≥ 2.
Its token is the current T and the index (m+1)^(2340 T). The promised
time is polynomial in the size including those indices. They count in
unary. One must bound the indices generated during recovery to get the
theorem for the original box. The caller of the solver supplies neither
index. Separately, `Main.lean` also derives `UnitBox.timedTests`, whose
fixed-ceiling program constructs its own padding. This is a corollary
for the fixed trial formulation of Lemma 3.5.

`TrialAnswer` rules out false negatives at every legal trial. The answer
is exact if T reaches a valid weight bound R or the number m of rows.
`UnitBox.binarySolver` directly invokes `binarySolver_of_paddedTests`.
Its counter, initial state and loop body have independent binary
implementations before using Theorem 1.3. The counter is m+1. At each
active iteration the program evaluates the combined trial, starts again
with twice the trial and the square of the quota on failure, and stores
the result unchanged after success. The row-count criterion ensures
termination. For any valid R, `Driver.live_bound` proves that every
active trial is 2ʲ for 1 ≤ j ≤ ⌈log₂ R⌉ and is strictly below 2R.
The exponent of the polynomial size estimate may therefore depend on
R. The program does not need its value.

Recovery still uses sign compression on a row basis of the slack
coordinates to get a computable upper bound on bisection iterations.
The machine charges the actual input width and answers for the original
objective. The counted loops check for a completed interval and fixed
rows before issuing a threshold test. See [recovery code](../notes/recovery-code.md)
for sharing, the different interval and the distinction between
internal subroutine calls and the external oracle count.

## Scope of the background algorithms

Two unnumbered phrases in Section 2.1 need care when read outside their
applications.

* A finite optimum need not have a vertex. For example, the zero objective
  is finite on the whole real line. The vertex guarantee in Paper II
  requires the existence of a vertex. Here the calls needing a vertex are
  made after rank reduction or with full-column box constraints. Other LP
  calls, including the support reduction, can use optimality and dual
  multipliers without a vertex.
* The congruence problem (tu-label) can be unbounded with a general TU
  matrix and arbitrary rational objective. Take one zero column, a zero
  row, no fixed rows, modulus two, zero label and target, and minimize
  the negative variable. The timed routine `Label.timedDirect` accounts
  for the third outcome in positive dimension. Zero variables can be
  handled separately. Where a minimum is used the application supplies
  boundedness through the positions or full column rank.

Neither wording issue introduces a hypothesis into a numbered conclusion.
I found no missing premise or numerical gap in the assembled results of
Sections 1 and 2.

## Compiled proof checks

I imported `TrimodularIP.Main` in the compact Lean workspace, copied the
expanded definition and definitional equality from the challenge into a
scratch file and checked the following application directly.

```lean
example : challengeTrimodular := GroupOptimization.TrimodularIP.trimodular
```

Lean reported exactly `propext`, `Classical.choice` and `Quot.sound` for
`UnitBox.paddedTests`, `UnitBox.timedTests`, `UnitBox.binarySolver` and
`trimodular` with
`#print axioms`. The body of the last theorem applies
`trimodular_of_unitBox` to `UnitBox.binarySolver`.

I also traversed `ConstantInfo.getUsedConstantsAsSet` transitively from
the compiled declarations. In the adaptive snapshot before the final
register-sharing refinement I found 90,014 distinct names
from `trimodular_of_unitBox` and 133,299 from `trimodular`, roots included.
The traversal found no missing, partial or unsafe constant. This checks
dependency reachability and is separate from a fresh kernel replay.

* The reduction reaches the rank and lineality transformations,
  `proximityInColumnSpace`, `Short.Basis.transformationCode`,
  `Short.Translation.solveWindow`, `column_count`, `packed_width`,
  `invoke`, `timedCompression` and the Paper II lattice rounding driver.
  The sharper cap for the mathematical single-call proof is not a
  dependency of the timed reduction.
* The closed theorem reaches `UnitBox.paddedTests` directly, bypassing
  the fixed-ceiling corollary. Other reachable declarations include
  `UnitBox.binarySolver_of_paddedTests`, `UnitBox.tokenDouble`,
  `Recovery.Driver.transition`, `counter`, `start`, `body`,
  `UnitBox.fractionalTrials`, `FallbackCode.timedFallback`,
  `FallbackCode.timedPriced`, `UnitBox.closeRowsCode`,
  `RepresentativeCode.timedRepresentative`, `chargedWeight`,
  `oneSignReduction`, `positiveGainBound` and `Caps.integral`.
  Machine dependencies include the LP program and its oracle simulation,
  `Act.finish` and the integral simulation of seeded computations.

## Follow-up of 23 December 2026 · Final reduction and rational displays

This source review supersedes the execution path described in point 7 of
Proposition 2.3 above. The earlier dependency counts, axiom checks and
reachability list describe the earlier build only. I did no build or
kernel replay for this follow-up. I wrote the subsequent
`SingleCall/Lineality.lean` and `SearchCode/Display*.lean` files. The
assessments of these files below are those of the independent statement
reviewers. Their TSV hashes match the current files. For my earlier work
see also the independent [recovery and fallback](adaptive-recovery.tsv)
and [toolkit](toolkit2.tsv) reviews.

### Proposition 2.3

The [final single-call review](single-call-final.tsv) records **MATCH**
for both `SingleCall.reduction` and `SingleCall.timed`. It marks
`SingleCall.arbitrary` alone **PARTIAL** because it takes the full-column
case as a hypothesis. [Reduction.lean](../TrimodularIP/SingleCall/Reduction.lean)
supplies that case from `SingleCall.full`. The new result thus covers
arbitrary rank, including zero, and all three maximization outcomes.

The [two-program contract](../TrimodularIP/SingleCall/Contract.lean)
fixes both programs and their exponents before the instance. Preparation
computes either a skip marker or one full-column unit box satisfying
the rank-order minor bound of three. Each dimension is at most 7mn and
the request width is at most (m+n+2)ᵏ for fixed k. The decoder receives
only the original input paired with a reply. It works for **every**
correct reply to that request, including the prescribed marker on a
skip. Both time bounds use m+n. Each register-width bound uses the
actual input of its stage. This formulation requires no solver premise.

The final source path from [`trimodular`](../TrimodularIP/Main.lean) goes through
[`trimodular_of_unitBox`](../TrimodularIP/UnitReduction.lean) to
`SingleCall.compose`. It invokes [`Once.run`](../TrimodularIP/SingleCall/Invoke.lean)
on the same `reduction` used by `timed`. Only a present request runs the
binary solver. The reply is stored with the input before decoding.
The earlier `Short.Translation.solveWindow` route remains a separate
construction. The external oracle counter still measures a different
quantity from the number of internal box requests.

### Lemma 3.1

The [independent display review](display-separation.tsv) records **MATCH**
for [`Margin.Problem.displaySeparation`](../TrimodularIP/SearchCode/DisplaySeparation.lean).
For any family of problems as in the lemma, its only premise is the
timed half-margin `FractionOracle`. One program and fixed exponents cover
every family member and **every** exact presentation of its rational
rows. Numerators are integral and denominators positive, possibly
unreduced. The right hand side shares the row's positive clearing
factor. The real projection, hidden subset, oracle data and acceptance
predicate are unchanged. Time and width are polynomial in the supplied
input size. Empty projections and zero dimensions are included.
This is a general interface alongside the specialized searches used
in the main algorithm.

Neither the former need to infer a single internal call from the proof
structure nor the restriction to integral LP displays remains a gap in
these two endpoints. The background wording qualifications above still
apply.
