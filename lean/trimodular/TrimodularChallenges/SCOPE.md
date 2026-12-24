# Scope of the 72 Lean statements

Find a result by number or label in the [statement index](../STATEMENTS.md).
The first two Lean links lead to its proposition in `TrimodularChallenges`
and a theorem in `TrimodularIP` whose type is exactly that proposition.
The [register](../results.tsv) gives the two names and any supporting
declarations. This covers 57 numbered results and 15 lettered claims.

To read all 72 propositions independently of the solutions, run
`lake env lean challenge-results.lean` from `trimodular/` with the
statement modules built. The [statement file](../challenge-results.lean)
checks its imports and prints the propositions in manuscript order.
The [replay tool](../tools/Replay.lean) checks all 72 distinct pairs,
their owning modules and the exact types. It also checks the transitive
dependencies of the propositions for any use of solution declarations.
Comparing those propositions to the mathematics still requires reading
the definitions and the standing assumptions in each section.

## Introductory results

All six names below are in the namespace `GroupOptimization.TrimodularIP`.

| Paper | Proposition | Theorem |
| --- | --- | --- |
| [1.1](../../manuscripts/trimodular-ip/sections/introduction.tex#L66) | [`Trimodular`](Main.lean) | [`trimodular`](../TrimodularIP/Main.lean) |
| [1.2](../../manuscripts/trimodular-ip/sections/introduction.tex#L181) | [`RepresentingCongruence`](Representative.lean) | [`representingCongruence`](../TrimodularIP/Introduction/RepresentativeContract.lean) |
| [1.3](../../manuscripts/trimodular-ip/sections/introduction.tex#L221) | [`ChargedRayWeight`](Weight.lean) | [`chargedRayWeight`](../TrimodularIP/Introduction/WeightContract.lean) |

## Theorem 1.1

The [public challenge](../challenge-trimodular.lean) expands the execution
and cost conditions. An equality proved by reflexivity checks that this
expansion agrees with `Trimodular`. The solution is a proof of that
proposition. In a separate module, the audit applies it to the compiled
challenge by name.

* **Uniformity.** The program and the two degrees precede all instances.
  Neither a rank, a row basis nor the value of the structural constant
  appears in the input. [Determinism](../TrimodularIP/Contract/Determinism.lean)
  gives a unique cost and output on each promised instance. It leaves room
  for other optimal points.
* **Input.** A and b are integral. A pair of arrays with positive
  denominators presents the rational objective, including unreduced
  fractions. The [encoding lemmas](../TrimodularIP/Contract/Encoding.lean)
  handle either dimension equal to zero.
* **Promise.** The determinant bound is three on submatrices of order the
  rational rank. [Equivalence](../TrimodularIP/Contract/Promise.lean)
  with the real-rank formulation uses invariance of rank and the vanishing
  of determinants with repeated indices. The empty determinant is one.
* **Output.** The [three tags](../TrimodularIP/Contract/Outcomes.lean)
  signify integer infeasibility, attainment of the integer maximum or
  unboundedness. In the last case the output contains an integer feasible
  point and an integer direction d with Ad ≤ 0 and strictly positive gain.

The computation model is the one in Paper II's `Challenges.Model`.
For a size parameter s, the program has zero external calls, time at most
(s + 2)ᵈ and register width at most (s + input.width + 2)ᵉ, in the same
execution. In Theorem 1.1, s = m + n. The proof establishes the existence of
a program in this model. It gives no practical running-time estimate.

The [main proof](../TrimodularIP/Main.lean) uses
[`SingleCall.composeCramer`](../TrimodularIP/SingleCall/Cramer.lean).
The reduction of Proposition 2.3 makes at most one short unit-box request.
The [caller](../TrimodularIP/SingleCall/Allowance.lean) computes a width
allowance from the original dimensions. The [solver](../TrimodularIP/RecoveryCode/CramerSolver.lean)
uses the received objective and the interval $[-B_*, B_* + 1]$ from Theorem 3.6.
The [standalone theorem](UnitProgram.lean) for 3.6 also works without
a width allowance in its input. Its [proof](../TrimodularIP/RecoveryCode/Decision.lean)
uses internal objective compression.

## Theorem 1.2

An integer TU matrix T defines the real kernel. The previous papers'
`Circuits.Circuit` gives the primitive, nonzero vectors of minimal support.
The bound on the absolute pairing with h is tested on every circuit. The
cover condition is tested on nonnegative charged circuits only. The output
row is integral, agrees with h modulo p on the **entire integer kernel**,
and has weighted absolute cost at most 1170 times the fractional cost.
The real statement includes fractional cost zero.

One program works for p equal to two or three and for arbitrary rational
input arrays satisfying these hypotheses. Its statement uses the binary
size parameter `input.words + input.width` from the machine encoding.
The [implementation theorem](../TrimodularIP/RepresentativeCode/Timed.lean)
proves the stronger arithmetic time bound at s = m + n. The matrix and
the row h already account for that many input words.

## Theorem 1.3

A single integer R ≥ 2 precedes all matrix sizes, matrices, loss rows,
points and representations. The reduction of 3F is a nonzero row over
`ZMod 3`. The statement spells out the slab inequalities, the loss limits
of two and one and the exclusion of a residue-two integer point.
[PrimitiveExtremeRay](Positions.lean) expresses content one in the original
coordinates and extremality under real decompositions in the cone.
Positive weights may repeat a ray. Terms of zero weight do not affect the
sum. No numerical value of R is asserted.

[The proof](../TrimodularIP/Introduction/WeightContract.lean) lifts the
character using a loose row and invokes the
[extreme-ray equivalence](../TrimodularIP/Structure/Extreme.lean)
to apply the [position formulation](Mass.lean).

## Checking the correspondence

For a numbered or lettered result, read the standing assumptions in the
linked section, then read the mapped Lean types in the
[signature archive](../verification/Endpoints.json). Supporting proofs
can cover individual clauses or unnumbered examples.
The [explanations](../DIFFERENCES.md) distinguish changed proofs from
corrections to the manuscript text. The [statement reviews](../reviews/README.md)
are independent AI comparisons.

Use `python3 audit.py --check-report` to check the archived evidence
against the checkout before relying on it. The [full replay report](../verification/Replay.json)
identifies the dependency build. The [additional check](../verification/Original.json)
with the unmodified release excludes modules requiring Paper II's
`SeymourDecomp`, including the proof of Theorem 1.1. See the
[checking instructions](../README.md#checking) for fresh kernel replay.

The optional [sandboxed comparison](../tools/compare.py) defaults to
Theorem 1.1. Use `--all-three` for the introductory results or
`--all-results` for the [72 targets](../challenge-results.json).
Its temporary expected declarations are separate from the checked proofs.
The full replay also checks local helpers outside the selected proof paths.
