# Reuse guide for the trimodular proofs

The [release pin and source ledger](../README.md#sources-and-dependencies)
identify the common Paper I and II source tree. [The bootstrap](../bootstrap/prepare.py)
reconstructs the audited dependency from the public repository under `.lake/papers`.
Below, names beginning with `GroupConstrainedIP`, `GroupSFM`, `Circuits`
or `CongruencySubmodular` omit the common prefix `GroupOptimization.`.
Links point to local uses. Paths into the release below are relative to
`.lake/papers/GroupOptimization/` unless otherwise specified.

## Start at the main proof

[Theorem 1.1](../TrimodularIP/Main.lean) applies
[`SingleCall.composeCramer`](../TrimodularIP/SingleCall/Cramer.lean)
to [`UnitBox.paddedTests`](../TrimodularIP/SearchCode/Adaptive.lean)
and [`chargedWeight`](../TrimodularIP/Structural.lean). The
[reduction](../TrimodularIP/SingleCall/Reduction.lean) produces an
optional short request. [Measured dispatch](../TrimodularIP/SingleCall/Measured.lean)
stores the reply before decoding. On the positive-dimensional branch
[the caller](../TrimodularIP/SingleCall/Allowance.lean) evaluates a
polynomial in the original dimensions to obtain a width allowance W.

[`cramerSolver`](../TrimodularIP/RecoveryCode/CramerSolver.lean)
receives W and uses the objective as supplied. The [interval program](../TrimodularIP/RecoveryCode/CramerCode.lean)
computes the maximum entry magnitudes, factorial and power using
`Run.envelopeQ` from `Minimization/Pricing.lean` and `Run.prodQ` and
`Run.powQ` from `LP/Product.lean`. The [standalone solver](../TrimodularIP/RecoveryCode/Decision.lean)
accepts no width allowance. It compresses basis prices to get its own
search budget. Both use the [doubling loop](../TrimodularIP/RecoveryCode/Doubling.lean).
The [ordered decision tree](../TrimodularIP/RecoveryCode/OrderedHistory.lean)
counts internal threshold questions for the Cramer endpoints.

## Labelled TU optimization and the role of Paper I

[The label search](../TrimodularIP/SearchCode/Labels.lean#L42) uses
[`Label.optimizeAct`](../TrimodularIP/Timing/Solve.lean#L32), whose
[Program.smallOrders](../TrimodularIP/Timing/SmallOrders.lean#L34) invokes
Paper II, Corollary 5.4, `GroupConstrainedIP.inequalitiesAndCoordinateBounds`.
It keeps the same program for both cyclic groups and absorbs the two
group-dependent constants into common time and width exponents for
`ZMod 2` and `ZMod 3`. The [timing guide](timing.md) describes the
position and cost encodings supplied to this solver.

Paper I, Theorem 6.2, enters through the table update. The first four
paths below start in `GroupConstrainedIP/` in the pinned release.

| Source line | Role |
| --- | --- |
| `InequalitiesAndCoordinateBounds.lean:409` | Uses `tuOptimization`, Paper II, Theorem 1.1. |
| `TotalUnimodularity.lean:1045` | Obtains the update program from `tableComputation`. |
| `Lemmas/TUAlgorithm.lean:2353` | Calls `optimizationOverPotentials`. |
| `OptimizationOverPotentials.lean:1793` | Uses the first conjunct of `minimizationWithTables`. |
| `CongruencySubmodular/MinimizationWithTables.lean:39` | Paper I supplies a uniform program for finite abelian groups given by addition tables. |

Another branch in `TotalUnimodularity.lean:837` uses signed decomposition.
The [dependency review](../reviews/dependency.md) follows this branch
to private finite checks in `Matroid/SeymourDecomp.lean`.

## Proposition 2.3 and the machine model

* [SingleCall/Lineality](../TrimodularIP/SingleCall/Lineality.lean#L105)
  applies Paper II, Lemma H.1, `GroupConstrainedIP.removingLineality.1`
  at determinant bound three. Its [recovery step](../TrimodularIP/SingleCall/Lineality.lean#L60)
  uses `.2` for preprocessing and lifting. The [local reduction](../TrimodularIP/Reduction/Lineality.lean#L5)
  adapts the composition from Paper II's `Dilation.lean`, reversing the
  objective and dispensing with dilation. The source of Lemma H.1 is
  `GroupConstrainedIP/Lemmas/DependentColumnsAndRecognition.lean:1443`.
* [BlockCode](../TrimodularIP/Timing/BlockCode.lean) casts the identity
  computed by `RAM/Eliminate.lean`. [BasisAct](../TrimodularIP/Timing/BasisAct.lean)
  multiplies rows by columns via dot products and `Certificates.castMM`.
  These short adaptations of Paper II's `MinorExchange` proofs avoid
  importing that module. [CostCode](../TrimodularIP/Timing/CostCode.lean)
  uses `clearProgram` and charged vector operations. This lets the
  normalization code be checked separately from the labelled TU solver.
* [Short.preprocess](../TrimodularIP/Reduction/Preprocess.lean#L35)
  applies `GroupConstrainedIP.proximityInColumnSpace` (Lemma 11.2)
  at three over the trivial group. In the unbounded case it retains an
  integer improving direction and a working vertex for zero cost. See
  `GroupConstrainedIP/Lemmas/StrictModularityAndProximity.lean:128`.
* [Program](../TrimodularIP/Program.lean#L75) adapts private composition
  lemmas from `Dilation.lean` and invokes `GroupSFM.Machine.Seed.Integral.simulated`.
  [SingleCall/Contract](../TrimodularIP/SingleCall/Contract.lean#L62)
  uses `GroupConstrainedIP.Certificates.Act.finish` twice to produce
  preparation and decoding programs. The decoder must work for every
  correct reply to the prepared query.

## Circuits and minors

[Sites/Matrix](../TrimodularIP/Sites/Matrix.lean#L66) combines Paper II's
`Circuits.mu_orth` and `Circuits.circuit_bound` to bound circuit entries
in TU null spaces by one in absolute value. [Representatives/Lattice](../TrimodularIP/Representatives/Lattice.lean#L56)
uses `Circuits.decomposition`. The local integrality argument reads
coefficients at fresh pivots with entries ±1.
[completeMinor](../TrimodularIP/Structure/Minors.lean#L106) uses Mathlib's
`Matrix.det_fromBlocks_zero₂₁` to complete a minor with identity rows.
The [Lake manifest](../lake-manifest.json) pins Mathlib at
`bbff2954fe5ee3b7a4b33cc26ef873a1c3277d91`.

## Public LP and rounding results

The release bundles selected sources from `openai/math` at
`0a7d702ba75db81ba09de7600adeefcd637588c1`. Its `SOURCES.md` records
the release authors' adaptations of `RAM/Basic.lean` and
`Specification.lean` as `GroupOptimization/LP/Basic.lean` and
`GroupOptimization/LP/Core.lean`. We import those interfaces through the
release. Below, `LP` abbreviates `OAI.Optimization.LinearProgramming`.

* [FractionSeparation](../TrimodularIP/SearchCode/FractionSeparation.lean#L60)
  passes `LP.strongly_polynomial_optimization` to Paper II's
  `GroupSFM.Machine.lpProgram`. [Projection](../TrimodularIP/SearchCode/Projection.lean#L56)
  runs the solver using `GroupConstrainedIP.Certificates.call_program`.
  For rational displays, [Display](../TrimodularIP/SearchCode/Display.lean#L59)
  uses `GroupConstrainedIP.Certificates.cleared` and
  `GroupConstrainedIP.Certificates.clearProgram` to scale each augmented
  row by a positive factor from the supplied denominators.
* [Compression/Dialogue](../TrimodularIP/Compression/Dialogue.lean#L30)
  uses `LP.Lattice.Bit.Driver.rounding_session_on_history` and
  `LP.OracleSpec.WordDialogue.machine_computes` for the timed dialogue,
  and `LP.Lattice.lllRoundingProgram_correct` for sign preservation and
  output width. The [local implementation](compression.md) answers
  sign queries by exact dot products. Proposition 2.3 uses the fixed
  cutoff 12n². [BinaryPrice](../TrimodularIP/Compression/BinaryPrice.lean)
  accepts rational weights and an arbitrary positive cutoff in binary.
  These programs prove a polynomial output bit bound. The exact numerical
  estimate cited in §2.1 is proved separately by
  [rational_witness](../TrimodularIP/Compression/RationalWitness.lean)
  using a finite test set, with no time bound for that construction.

## Checking the dependency paths

From `trimodular/`, use a matching [replay report](../README.md#following-a-proof)
and its declaration graph. The first command follows reviewed local
declarations. The others use [the full graph](../tools/dependencies.py)
to include imported proofs and intermediate constants.

```sh
python3 audit.py --trace SingleCall.reduction
python3 tools/dependencies.py --to UnitBox.Recovery.cramerSolver
python3 tools/dependencies.py --to GroupOptimization.CongruencySubmodular.minimizationWithTables
python3 tools/dependencies.py --module GroupOptimization.Matroid.SeymourDecomp
```

These commands inspect recorded dependencies of types and proof terms.
They do not run Lean or count calls during execution. For a fresh check,
follow the [build instructions](../README.md#checking). The checks have different scopes.

* `python3 audit.py --strict --replay` checks the main challenge acceptance,
  the local logical declarations and their dependencies for the source
  tree being built. A [low-memory replay](../README.md#optional-low-memory-check)
  checks the version with partitioned private proofs in
  `SeymourDecomp.lean`. It does not establish that the original module
  compiled unchanged.
* [original.py](../original.py) checks a subset against the unmodified
  release. It selects modules whose transitive imports avoid
  `SeymourDecomp`, checks the imported module list in Lean and replays
  the selected declarations and dependencies. This criterion can exclude
  a declaration merely because of another proof in its module. The check
  excludes Theorem 1.1. See the [supplementary replay instructions](../README.md#additional-replay-with-the-unmodified-release)
  for generating and inspecting its exclusion list.
