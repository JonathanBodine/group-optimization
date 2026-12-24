# Recovering an optimum in Theorem 3.6

[Main.lean](../TrimodularIP/Main.lean) uses two entry points to the same
trial and recovery code. They differ in how they determine a sufficient
number of bisection steps. Register width is available to the cost
analysis, while counted loops need a computed integer.

## Theorem 1.1 uses the manuscript's Cramer interval

[`SingleCall.composeCramer`](../TrimodularIP/SingleCall/Cramer.lean)
uses the short unit-box request from Proposition 2.3.
[`Once.byMeasured`](../TrimodularIP/SingleCall/Measured.lean) dispatches
on the optional request and caches the reply for decoding. On the active
branch it bounds the sum of the request dimensions and encoded width by
a polynomial in the original dimensions. The objective is compressed
only in the reduction. Recovery bisects on the objective it receives.

* For an original input with M rows and N columns,
  [`byAllowance`, `allowanceCode`](../TrimodularIP/SingleCall/Allowance.lean)
  compute W = (M + N + 2)ᵈ for a fixed exponent d from the polynomial
  bound. The caller reads both original array lengths, even when the
  request has fewer columns. A zero-column request goes directly to
  `emptyCode`. Otherwise the caller pairs the computed index W with
  the request. The external input to Theorem 1.1 needs no width hint.
* For a request with m rows and n columns,
  [`cramerSolver`](../TrimodularIP/RecoveryCode/CramerSolver.lean)
  works for every W at least the maximum register width of the encoded
  box and objective. Its `Runs` parameter is m + n + W.
  [`cramerBoundsCode`](../TrimodularIP/RecoveryCode/CramerCode.lean)
  computes −B∗ and B∗ + 1 for the [Cramer bound](../TrimodularIP/Algorithm/Objective.lean)
  B∗ = n! · max(1, ‖Q‖ₘₐₓ, 1 + ‖a‖∞)ⁿ · ‖w‖₁.
  The factorial and power are rational register values.
  [`cramerWindow`](../TrimodularIP/RecoveryCode/CramerWindow.lean)
  bounds the interval length by 2ᵏ for k = n² + (W + 1)n + n + W + 2.
  `cramerCountCode` computes this index for the counted loop.

## Theorem 3.6 as a standalone solver

[`UnitBox.binarySolver_of_paddedTests`](../TrimodularIP/RecoveryCode/Decision.lean)
takes the uniform [padded trial threshold procedure](../TrimodularIP/Adaptive/Token.lean)
from Lemma 3.5. It supplies [the binary unit-box solver](../TrimodularChallenges/UnitProgram.lean)
using the proved weight bound and the timed signed objective compression.
Its input remains the original matrix, offset, fixed-bit mask and unmodified
objective. No row basis, numerical seed, register-width estimate or trial bound
is supplied. It works on every admissible full-column-rank matrix, including
matrices with zero columns.

This solver accepts arbitrary admissible unit boxes without the shortness
guarantee from Proposition 2.3. It uses signed compression internally
to obtain an equivalent objective with a shifted interval. Its bisection
budget depends only on the column count.

## Preparing the search

The following statements are in `GroupOptimization.TrimodularIP.UnitBox.Recovery`.

* [Start](../TrimodularIP/RecoveryCode/Start.lean) obtains the discrete
  unit from a positive array length. In positive dimension a selected
  nonzero entry in the first column gives the rational unit by division.
  In [Empty](../TrimodularIP/RecoveryCode/Empty.lean) the unique empty
  vector is feasible exactly when each offset is idempotent under
  multiplication and each fixed offset is zero. This check uses no
  nonzero rational constant and works even on entirely zero input.
* In the standalone solver, [Weights](../TrimodularIP/RecoveryCode/Weights.lean) chooses an invertible
  row basis B of Q by the verified greedy routine. Write d for its signed
  determinant. The row d w adj(B) evaluates to d² w x on Bx.
  Differences of feasible integral slacks on these n rows have 1-norm
  at most n. The cutoff 12 n² in [signed compression](../TrimodularIP/Compression/Timed.lean)
  therefore preserves the order of every pair of feasible integer points.
  With c the compressed row, the objective used by the trials is cB.
* [Window](../TrimodularIP/RecoveryCode/Window.lean) takes the endpoints
  −‖c‖₁ − c a_B and ‖c‖₁ + 1 − c a_B. All feasible objective values are
  at least the first and strictly below the second. With the fixed
  compression exponent f, the count n + (n+2)^f + 2 suffices.
  [WeightCode](../TrimodularIP/RecoveryCode/WeightCode.lean) and
  [Budget](../TrimodularIP/RecoveryCode/Budget.lean) compute the
  transformed data, both endpoints and the loop count.

## Trials and recovery

* [Access](../TrimodularIP/RecoveryCode/Access.lean) selects the answers
  of one machine across all legal trial parameters starting at two,
  including all changed unit boxes. The charges use the actual widths of
  the newly encoded instance and threshold. The extension of the test
  off this domain only supplies total mathematical functions.
* [Halve](../TrimodularIP/RecoveryCode/Halve.lean) proves a bracket
  invariant using only the impossibility of a false negative. The lower
  endpoint has an affirmative answer and the upper endpoint rules out
  a qualifying solution. [Midpoint](../TrimodularIP/RecoveryCode/Midpoint.lean)
  uses integer floor division even for negative midpoints. Both stored
  integers stay between the original endpoints.
  [HalvingLoop](../TrimodularIP/RecoveryCode/HalvingLoop.lean) pads
  completed iterations by leaving the bracket unchanged.
* [Prefix](../TrimodularIP/RecoveryCode/Prefix.lean) reuses the mathematical
  fixing lemma on rows in natural order. A fixed row stays fixed.
  [FixCode](../TrimodularIP/RecoveryCode/FixCode.lean) computes a tentative
  zero fixing and decides whether to complement the row. The code checks
  the fixed mask before the query. Bisection similarly checks for a unit
  interval before calling the tester. [Storage](../TrimodularIP/RecoveryCode/Storage.lean) bounds
  the size of every reachable state using the two possible orientations
  of each original row. [StageLoop](../TrimodularIP/RecoveryCode/StageLoop.lean)
  runs the loop once per input row.
* [Candidate](../TrimodularIP/RecoveryCode/Candidate.lean) and
  [CandidateCode](../TrimodularIP/RecoveryCode/CandidateCode.lean) solve
  the fixed square subsystem with the adjugate and integer quotients.
  The candidate must satisfy all fixed equalities and meet the threshold.
  These checks suffice for consistency and integrality because the system
  has at most one solution. The fixing invariant gives feasibility in
  the input system. When an integral solution exists, division recovers
  it exactly.
* [Trial](../TrimodularIP/RecoveryCode/Trial.lean) and
  [TrialCode](../TrimodularIP/RecoveryCode/TrialCode.lean) establish that
  every returned answer is correct and sufficiently large trials always
  stop. A trial succeeds whenever T is at least the row count m or
  at least the weight bound R.
* [Transition](../TrimodularIP/RecoveryCode/Transition.lean) constructs a
  single transition on *all* legal trial inputs. An active state carries
  T and the index (m+1)^(2340 T). The code evaluates the combined trial
  once and branches on its returned flag. On success it stores the answer.
  On failure it doubles T and squares the index. A halted state is copied
  unchanged. The transition takes no upper bound on T.
* [History](../TrimodularIP/RecoveryCode/History.lean) proves that m+1
  iterations suffice by the row-count criterion. For the resource proof,
  a failed trial had T below R. For every valid R, `Driver.live_bound`
  gives the exact active trial T = 2ʲ, where j starts at one and is at
  most ⌈log₂ R⌉, and proves T < 2R. Its word count is polynomial in m
  for fixed R. The size of a
  newly halted state is polynomial in its predecessor's input size by
  the uniform transition bound. Subsequent rounds preserve its size.
* [Doubling](../TrimodularIP/RecoveryCode/Doubling.lean) uses the machine's
  counted loop with the computed m+1 counter, the initial token for T=2
  and that single transition. None of the counter, initial state or body
  uses the constant from Theorem 1.3.
* In the standalone solver, [Positive](../TrimodularIP/RecoveryCode/Positive.lean) transfers the
  output to the original objective. [Solver](../TrimodularIP/RecoveryCode/Solver.lean)
  changes the size measure from words plus maximum register width to
  m + n + input width using the exact word count of the dense input.
  Both time and width bounds are charged in the final `Runs` judgment.

## Counting questions for the paper's bracket

The [binary decision trees](../TrimodularIP/Algorithm/QueryPlan.lean)
describe threshold queries without unfolding the threshold procedure.
A leaf contains a result. An internal node asks one question and continues
according to its Boolean answer. The [path count](../TrimodularIP/Algorithm/PlanCount.lean)
charges only the chosen branch. The trees are mathematical descriptions
of the decision process. The program does not allocate them in memory.

* [Bisection](../TrimodularIP/Algorithm/BisectPlan.lean) stops once the
  interval has length at most one. For initial endpoints −B∗ and B∗ + 1
  the depth is at most ⌈log₂(2B∗ + 1)⌉. This covers B∗ = 0.
* [Fixing](../TrimodularIP/Algorithm/FixPlan.lean) skips fixed rows and
  asks at most one question for each remaining row. Both trees evaluate
  to the original functions for arbitrary replies.
* [One trial](../TrimodularIP/Algorithm/TrialPlan.lean) adds the initial
  lower-endpoint question. Its depth is at most
  1 + ⌈log₂(2B∗ + 1)⌉ + m without any assumption on the replies.
* [Restarts](../TrimodularIP/Algorithm/SeriesPlan.lean) attach a trial
  parameter to every question. The tree starts at two, doubles on failure
  and stops on the first successful verification or certified infeasibility.
  Its fuel uses the row count alone. `countedOptimization` bounds the
  actual count by the number of attempted trials times the preceding
  budget. For every good test procedure and every valid R ≥ 2,
  `thresholdCalls` gives the bound ⌈log₂ R⌉ · (1 + ⌈log₂(2B∗ + 1)⌉ + m)
  and an optimal answer. This uses the original Cramer bound B∗ and
  requires no monotonicity of provisional answers.

## Agreement with the ordered Cramer search

The following results relate the trial code to a tree that fixes rows in
increasing index order. The endpoint hypotheses are essential. The
standalone solver can have a different objective, bracket and query count.

* [`bisectPlan_fuel`, `interval_trialValue`](../TrimodularIP/RecoveryCode/BisectMatch.lean)
  show that any two sufficient iteration budgets give the same bisection
  tree, even on branches with inconsistent replies. The padded loop
  therefore reaches the threshold selected by the manuscript's tree.
  `interval_count` counts precisely the steps before the bracket freezes.
* [`stage_prefix`, `orderedTrialPlan_run`](../TrimodularIP/RecoveryCode/FixMatch.lean)
  identify each stage with the corresponding prefix of the ordered row
  list and evaluate the complete trial. [`orderedTrialPlan_count`](../TrimodularIP/RecoveryCode/FixCount.lean)
  counts the initial test and, following a yes, the active bisections
  and the rows still unfixed when reached.
* After all rows are fixed, [`checkBits_candidate`](../TrimodularIP/RecoveryCode/CandidateMatch.lean)
  proves agreement of the direct linear-system check with testing the
  integer candidate. [`MatchesPlan.rejected`, `MatchesPlan.checked`](../TrimodularIP/RecoveryCode/TrialMatch.lean)
  cover a negative initial answer, a checked vector and a failed check.
  The last case specifies a restart and leaves the output register free.
  `Driver.agrees` carries this comparison for the tester used by the code.
* [`orderedSeries`](../TrimodularIP/RecoveryCode/RestartTree.lean)
  attaches the parameter 2^(j+1) at index j. It stops on either completed
  answer and advances only on restart. [`Driver.questions_cramer`](../TrimodularIP/RecoveryCode/Attempts.lean)
  expands the question count at the reached parameter. Halted states
  contribute zero. [`Driver.orderedHistory`, `Driver.counted`](../TrimodularIP/RecoveryCode/OrderedHistory.lean)
  identify the tree's answer with the final history data and its path
  count with the sum over the m+1 rounds. This yields the same bound
  ⌈log₂ R⌉ · (1 + ⌈log₂(2B∗ + 1)⌉ + m) for every valid R ≥ 2.

### Agreement from the encoded input

[`timedCounted`](../TrimodularIP/RecoveryCode/CountedCode.lean) gives one
program for every prepared search. On the Cramer interval the execution
returns the last history data, equal to the answer on the counted path.
[`CramerRequest.solveCounted`](../TrimodularIP/RecoveryCode/CramerSolver.lean)
also includes preparation of that interval from W and the unmodified
unit-box data. In positive dimension its conclusion identifies both the
answer and the number of questions with a tree that never refers to W.
This is the theorem used by `cramerSolver` in the main composition.

[`timedCramer` and `allowance_invariant`](../TrimodularIP/RecoveryCode/CountedCode.lean)
give the unconditional program and the explicit independence result.
A larger allowance can add padded iterations, so the time bound charges W.
The zero-dimensional branch checks offsets directly.

## Threshold calls in the timed implementation

The initial lower-bound check runs once. After a positive check,
`positiveCode` sequences bisection into the fixing phase with its threshold
stored in a register. It also shares the final fixed box and the candidate
between verification and output. `advanceCode` makes at most one test per
nontrivial interval. `fixNextCode` makes at most one per unfixed row. Both
use machine branches, so the unused iterations still pay for a guard
without running the threshold test.

For either interval the source-level composition uses at most one plus
the ceiling of log₂ of the initial interval length plus m threshold
invocations per trial. The formal execution judgment bounds all time
and register widths. Its oracle-call counter records external queries
only. The ordered tree and history supply the count of threshold
questions separately, without instrumenting inlined machine code.
