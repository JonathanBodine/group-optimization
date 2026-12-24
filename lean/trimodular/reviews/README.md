# Independent statement review

There are **6,214 current local declaration reviews**, counting each source file
and declaration name once. The reviewers are `gpt-6.3-astra` agents using
medium reasoning effort. Each compares another agent's statements with
the manuscript and may have written proofs elsewhere in the project.
These are AI judgments about mathematical correspondence. The audit
checks coverage and file fingerprints. It cannot establish reviewer
independence or decide whether a translation captures the intended claim.

### Finding a result

1. Look up the number or label in [STATEMENTS.md](../STATEMENTS.md).
   Each of the 72 results has a solution-independent proposition and
   a theorem of that exact type. The [scope guide](../TrimodularChallenges/SCOPE.md)
   explains how to print the statements without loading the solutions.
2. Read the paper section, including its standing assumptions, and follow
   both Lean links. The [register](../results.tsv) also identifies supporting
   proofs. The [registry review](results.md) explains the metadata checks.
3. From `trimodular/`, run `python3 audit.py --check-report` before using
   archived evidence. If it reports stale inputs, use the source and review
   batches directly until the evidence is refreshed. The
   [declaration index](../verification/Declarations.tsv) links each source
   location and review in that replay. `UsesRows` gives line numbers in
   the same table for the next reviewed dependencies, including dependencies
   of types. `InMainProof` indicates reachability from Theorem 1.1.
4. Run `python3 audit.py --trace SingleCall.composeCramer` to follow a
   dependency from Theorem 1.1, or use `--start` to change the starting
   declaration. The [offline explorer](../tools/explore.py) combines
   signatures, source, reviews and dependency links. These views use the
   saved report. [Fresh replay](../README.md#checking) rechecks proofs
   and their axioms in Lean.

### Reviews by topic

The three [§§1–4](whole-1-to-4.md), [§§5–7](whole-5-to-7.md)
and [§§8–10](whole-8-to-10.md) reviews compare the primary pairs with
the manuscript section by section. Earlier narrative reviews record the
state at the time of their checks. Technical notes and current TSV rows
track later changes, including the Cramer solver and the probability
proofs in §§9–10.

* [Reduction and challenge](reduction-coverage.md) and
  [algorithms](independent-algorithm.md) cover §§1–3. See also the
  [integral-coefficient check](integral-output.tsv), [query-size
  bound](short-query.tsv), [arithmetic time](strong-bit.tsv)
  and [threshold example](threshold-example.tsv).
* [Expanded challenge and named equality](challenge-named.tsv) check
  the standalone statement. [Neutral price](neutral-price.tsv) covers
  the charged-ray qualification in Lemma 3.4. [Singleton cover](singleton-cover.tsv)
  checks the distinct-site condition in the six-set step of Lemma 10.3.
* [Input and answer encoding](contract-encoding.tsv), [matrix promise](contract-promise.tsv),
  [outcomes](contract-outcomes.tsv) and [determinism](contract-determinism.tsv)
  check the interpretation of Theorem 1.1.
* The [current main proof](cramer-main.tsv) uses the [one-request caller](cramer-caller.tsv)
  and [Cramer endpoints](cramer-code.tsv). The [trial checks](trial-count.tsv)
  and [restart history](ordered-history.tsv) relate the timed output to the
  ordered decision tree. The threshold count is a count of active questions
  on that path. The machine executes the tests internally, with zero
  external calls. Its execution record does not count internal invocations.
* [Cramer solver and allowance](cramer-counted.tsv) check the same
  guarantee from the encoded unit box and a sufficient width bound.
  [Basis extension](extend-basis.tsv), [edge and auxiliary optima](edge-optimum.tsv)
  and the [incident family](incident-family.tsv) and [two-face](incident-faces.tsv)
  records cover additional arguments from §§2, 3, 6 and 9.
* [Timed magnitude](explicit-magnitude.tsv) records the numerical estimate
  for the imported compression program. [Projected representatives](projected-representative.tsv),
  [their program](projected-solve.tsv) and [the expansion step](representative-batch.tsv)
  verify that the final cost minimization is on the retained positions.
* [Unimodular faces](unimodular.tsv), [optimal faces](optimal-face.tsv),
  [LP alternatives](unbounded-lp.tsv), [status transfer](relaxation.tsv)
  and [fractional vertices](fractional-vertex.tsv) cover the two background
  arguments at the beginning of the introduction.
* [Slack example](intro-example.tsv), [triangular family and converse](intro-family-converse.tsv)
  and [duality](intro-duality.tsv) cover other assertions in the introduction.
* [Paper II dependency](dependency.md) examines the low-memory proof
  changes. The separate [partition audit](partition.md) and its
  [608 rows](../verification/Partition.tsv) cover all 598 generated helpers
  and the ten modified private proofs. These imported declarations are
  outside the local declaration count. [Comparison](comparator.md) checks the challenge and its
  separate acceptance and comparison procedures.
* [Both TU programs](standalone-tu.tsv) use [the target](target-seed.tsv)
  to initialize the machine with empty cost arrays. The
  [zero answer](empty-cost.tsv) and its [construction](zero-output.tsv)
  cover the remaining case without an initial unit.
* [Uniform threshold test](uniform-tests.tsv) checks the order of the
  program and trial-bound quantifiers in Lemma 3.5.
* [Physical dual lattice](dual-lattice.tsv) checks the index and generation
  assertions in §5. [Localized prices](local-price.tsv) checks exclusion and
  the retained-site qualification in §10.
* [Fiber images](fiber-image.tsv) and the [chart example](chart-issue.tsv)
  distinguish preservation of sites from preservation of particular lifts.
  [Unit range](unit-range.tsv) and the [marked triple](unit-fiber-issue.tsv)
  check the related distinction between full fibers and lifts in §7.
* [Modular dependence](physical-dependence.tsv) checks the transported site
  rows in §5. [The §7 review](section-seven-alignment.tsv) covers both
  the projected half-step in 7.A and the integral count in 7.H.
* [The minimum price](minimum-price.tsv), [integral optimum](integral-optimum.tsv)
  and [deletion argument](deletion-optimum.tsv) check §§8.1–8.5.
  [The batch count](batch-pass.tsv), [expense accounting](reserve-ledger.tsv),
  [height bound](dyadic-height.tsv) and [final estimates](capped-accounted.tsv)
  check Lemma 8.9.
* [Duality and the vertex law](law-dual.tsv), [recession decomposition](law-vertex.tsv),
  [Markov's inequality](averaging.tsv) and [the covering proof](cover-law.tsv)
  check the probability argument in Lemma 9.2.
* [Independent draws](independent-draws.tsv), [collisions](collision.tsv),
  [tail probabilities](tail-probability.tsv), [limits](pair-limits.tsv),
  [ordered samples](ordered-sample.tsv), [third steps](third-grid.tsv),
  [extremality](third-extreme.tsv), [midpoints](midpoint.tsv), the
  [one-patch argument](triple-conflict.tsv) and [Theorem 10.1](sampling-bound.tsv)
  cover the sampling proof used in the main theorem. [Retained mass](retained-limits.tsv)
  also checks the manuscript's shrinking cutoff and the probability limits.
* [Representatives](independent-representatives.md),
  [structure](structural-coverage.md), [linkage](independent-linkage.md)
  and [gain bounds](independent-gains.md) cover the geometric arguments.
  These overviews preserve earlier findings. The declaration batches
  and [differences log](../DIFFERENCES.md) record subsequent changes.

### Reading the records

[inventory.tsv](inventory.tsv) indexes all 72 results in the order of the section
inputs in `manuscripts/trimodular-ip/main.tex`. Read `Section` as the stem of
`sections/<stem>.tex` there and `Line` as a one-based source line. The check
column highlights obligations. The text at the cited label governs all clauses,
including standing assumptions. Appendix A–C give deferred proofs. Claims use a
separate letter counter in sections 5–7.

The review batches (`statements.tsv`, `geometry.tsv`, `rays.tsv` and the
other TSVs apart from `inventory.tsv`) record declarations with paths relative to
`trimodular/`. Names include the source namespace, omitting internal mangling
for private declarations. Each record uses the first 16 hexadecimal
characters of the SHA-256 digest of the indicated file's bytes. Earlier
batches are retained as history. A superseded digest excludes a row
even when the name is unchanged. For each public proposition and theorem
the strict audit requires a current `MATCH` under its own paper label.
It prefers the last such row in sorted file and line order. For other
declarations it uses the last current row. `OtherReviews` links the
remaining current rows. Supporting declarations can be shared across
labels. A file digest alone cannot detect a change to an imported
definition, so compare affected statements again after such changes.

| Verdict | Scope |
| --- | --- |
| MATCH | All clauses of the indicated paper result are present, or follow directly from a stronger statement. |
| PARTIAL | A proper part of the result is covered. The scope column identifies the boundary. |
| MISMATCH | The claimed correspondence fails. The audit rejects this verdict for a current file. |
| HELPER | Definition or auxiliary statement supporting the indicated result. No standalone coverage of the result is implied. |

## Theorem 1.1

The input consists of integral A and b and rational c for arbitrary dimensions,
including zero and rank-deficient cases. The only matrix promise bounds absolute
minors of order rank over the rationals by 3. A single deterministic program and
fixed degree bounds must work uniformly in both dimensions. Check that the input
encoding retains the dimensions, that the execution has no oracle dependence,
that time is polynomial in m+n, and that intermediate bit lengths are polynomial
in the input length. Compare Paper II's `IP.RankMinors`, `GroupConstrainedIP.Runs`
and `Solves` and the shared `Challenges.Model` machine.

For infeasibility require no feasible integer point. An optimal answer must be
integer feasible and maximize the given objective against every feasible integer
point. Unboundedness requires both an integer feasible point and an integer
direction with Ad ≤ 0 and strictly positive objective gain. Paper II's
`IP.Outcome` minimizes, so using it here requires reversing the objective.
