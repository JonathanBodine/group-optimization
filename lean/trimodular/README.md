# Trimodular integer programming in Lean

This project formalizes [Paper III](../../trimodular-ip/trimodular-ip.pdf).
The [current index](../../trimodular-ip/SCOPE.md) links to the released paper.
The archived reviews and report refer to the [audited snapshot](../manuscripts/trimodular-ip/main.tex).
Theorem 1.1 is [`GroupOptimization.TrimodularIP.trimodular`](TrimodularIP/Main.lean).
There are no solver, rank-computation or geometric-bound hypotheses on that
theorem. The matrix promise bounds the absolute values of minors of order rank
by three. The [verification record](verification/README.md) distinguishes
the full low-memory check from a second check using the unmodified Paper II
release.

## Where to start

* [challenge-trimodular.lean](challenge-trimodular.lean) expands the execution
  and result contract without importing a solution. The named equality
  `challengeTrimodular_eq` checks the public [`Trimodular`](TrimodularChallenges/Main.lean) proposition.
  The program is chosen before all dimensions and data. The three allowed
  answers are infeasibility, an integer maximizer, and an integer feasible
  point with an integral improving recession direction.
* [Main.lean](TrimodularIP/Main.lean) applies the
  [arbitrary-rank reduction](TrimodularIP/SingleCall/Reduction.lean#L15) to the
  [Cramer interval solver](TrimodularIP/RecoveryCode/CramerSolver.lean)
  through [SingleCall.composeCramer](TrimodularIP/SingleCall/Cramer.lean).
  [Structure](TrimodularIP/Structural.lean) proves the uniform weight bound
  in Theorem 1.3. [Representatives](TrimodularIP/RepresentativeCode/Timed.lean)
  gives the general TU-kernel algorithm of Theorem 1.2.
* [STATEMENTS.md](STATEMENTS.md) links all 57 numbered results and 15
  lettered claims to the TeX, a solution-independent Lean proposition and
  a theorem of exactly that type. [challenge-results.lean](challenge-results.lean)
  prints all 72 propositions without importing their solutions. The
  [scope guide](TrimodularChallenges/SCOPE.md) explains the conventions.
  [results.tsv](results.tsv) registers the pairs and their supporting
  declarations. [Independent reviews](reviews/README.md) cover the
  translations and auxiliary lemmas. The Lean replay checks the proofs.
* [Proof differences and issues](DIFFERENCES.md) records twelve findings and
  nine clarifications for the authors, including input-size qualifications
  and corrections to intermediate arguments. The [low-memory variant](#optional-low-memory-check)
  changes private proofs in one imported Paper II module. The
  [optional wording patch](notes/trimodular-wording.patch) leaves the
  checked manuscript untouched.
* [Verification results](verification/README.md) distinguish the full proof
  check from the supplementary check with the unmodified release. The
  [replay report](verification/Replay.json) identifies the exact inputs and
  build variant checked. The [mapped declarations](verification/Endpoints.json)
  include all 72 pairs and their supporting statements.
  The [declaration index](verification/Declarations.tsv) gives the source,
  review, label and local dependencies for each of 6,214 reviewed entries.
  The [signature archive](verification/Signatures.jsonl) gives every entry's
  compiled type, compiler name, source range and transitive axioms.
  The [offline explorer](#offline-explorer) combines paper excerpts,
  full sections, Lean source, signatures and reviews.

## What the algorithm receives

The input consists of the integer matrix and right-hand side, followed by
the rational objective. Both dimensions can be zero. The machine from
Paper II charges polynomial time in the sum of the dimensions, polynomial
bit width in the input length, and zero oracle calls.
These are proofs of existence of a single deterministic program in that
model. No numerical value of the absolute constant R or practical execution
time estimate is claimed.

[Proposition 2.3](TrimodularIP/SingleCall/Reduction.lean) separates the
two programs that prepare and decode at most one short unit-box request.
Their composition uses a single stored reply. The same reduction works
at arbitrary rank. [Lemma 3.1](TrimodularIP/SearchCode/DisplaySeparation.lean)
also has an interface with explicit numerator and denominator arrays
for arbitrary presentations of rational inequalities. See the [shortness
qualification](notes/short-query.md) for the parameters of Lemma 3.3(a).
For fixed K, [`timedStrong`](TrimodularIP/BitCode/Strong.lean) bounds
arithmetic time in m+n for all admissible inputs. The size assumption
on the other data enters `timedStrongShort` when expressing the bit
bound in terms of m, n and the size of the query.

In positive dimension the trial at two initializes a
[counted loop](TrimodularIP/RecoveryCode/Doubling.lean).
It doubles the parameter only after failed verification. The row count
gives a [computable stopping criterion](notes/large-trial.md). One
[threshold program](TrimodularIP/SearchCode/Adaptive.lean) works at all trial
values T ≥ 2. [Lemma 3.5](TrimodularIP/SearchCode/Uniform.lean) also
gives one standalone program on the original input. It computes its own
enumeration budget. Only the polynomial exponents in its time and width
guarantees depend on the chosen trial bound. The absolute
weight bound controls the cost of the reached states. The empty-column
case is decided directly.

The [query counts](notes/recovery-code.md#counting-questions-for-the-papers-bracket)
for Theorem 3.6 use the original Cramer bracket. Each trial asks at most
1 + ⌈log₂(2B∗ + 1)⌉ + m threshold questions, including when B∗ = 0.
For each valid R ≥ 2, at most ⌈log₂ R⌉ trials run. These are mathematical
queries. The [timed caller](TrimodularIP/SingleCall/Allowance.lean)
computes a width allowance from the original dimensions, then the
solver prepares the interval for the short objective it received.
[Theorem timedCramer](TrimodularIP/RecoveryCode/CountedCode.lean)
proves agreement with the ordered query path in positive dimension
for every sufficient allowance. The machine inlines the tests. Its
execution cost records elapsed time and widths, with zero external calls.

A [standalone solver](TrimodularIP/RecoveryCode/Decision.lean) proves
the full binary-time claim on arbitrary admissible unit boxes without
a width field. It compresses a basis-coordinate objective internally
and recovers an optimizer for the input objective. Its bracket can differ
from the one used by the main composition.

## Checks on the challenge

The following results can be read independently of the algorithm.

* [Encoding](TrimodularIP/Contract/Encoding.lean) proves that the input
  determines the full instance, even with empty dimensions and unreduced
  fractions. The encoded answer determines its tag and witnesses.
* [Promise](TrimodularIP/Contract/Promise.lean) shows that Paper II's
  predicate is equivalent to bounding absolute determinants on distinct
  rows and columns of order the real rank. At rank zero the only
  determinant is one.
* [Outcomes](TrimodularIP/Contract/Outcomes.lean) characterizes the three
  possible tags of a correct answer by infeasibility, a bounded objective
  on a nonempty feasible set, and unboundedness. For the last case, a
  nonnegative integer step on the reported ray beats any rational bound.

[Determinism](TrimodularIP/Contract/Determinism.lean) proves that every
rational objective can be supplied. It also applies Paper II's
`IExec.deterministic` to Theorem 1.1. For the resulting program and each
promised input, exactly one cost and output pair occurs. Every execution
meets the bounds and its output decodes to a unique correct answer.
There can still be several optimal integer points.

## Additional claims in the introduction

These appear alongside the endpoints for Theorems 1.1–1.3. Their proofs
are separate from the dependency tree of the main theorem.

| Passage | Additional Lean check |
| --- | --- |
| [Unimodular systems](../manuscripts/trimodular-ip/sections/introduction.tex#L11) | [Unimodular](TrimodularIP/Introduction/Unimodular.lean) proves that every minimal face, and in fact every nonempty face, contains an integral point even with lineality. [Relaxation](TrimodularIP/Introduction/Relaxation.lean) uses [optimal faces](TrimodularIP/Introduction/OptimalFace.lean) and [LP certificates](TrimodularIP/Introduction/UnboundedLP.lean) to transfer infeasibility, the optimum value and unboundedness to the integer answer contract. |
| [Fractional LP vertices](../manuscripts/trimodular-ip/sections/introduction.tex#L27) | [FractionalVertex](TrimodularIP/Introduction/FractionalVertex.lean) gives a common least denominator of two or three, divisibility of every tight determinant, total unimodularity in every tight basis chart and one congruence testing integrality. Optimality is unnecessary. |
| [Slack inequality example](../manuscripts/trimodular-ip/sections/introduction.tex#L43) | [Example](TrimodularIP/Introduction/Example.lean) proves Δ = 3, the unique real optimum (2/3, 0), the two tight rows, the omitted slack 1/3, and the distinct integer optima (0, 0) and (0, −1). The full answer also satisfies the challenge's `Correct` predicate. |
| [Triangular matrix](../manuscripts/trimodular-ip/sections/introduction.tex#L103) | [Family](TrimodularIP/Introduction/Family.lean) proves the determinant is three for all N and a one-by-one minor can be arbitrarily large. |
| [Converse after Theorem 1.2](../manuscripts/trimodular-ip/sections/introduction.tex#L196) | [Converse](TrimodularIP/Introduction/Converse.lean) shows that an integral representative gives a fractional cover at equal cost. The two infima satisfy both inequalities, including at value zero. |
| [LP duality before Theorem 1.3](../manuscripts/trimodular-ip/sections/introduction.tex#L215) | [Duality](TrimodularIP/Introduction/Duality.lean) gives an attaining cover and an exact decomposition with equal charged weight. It proves the equivalence for every real budget, without any loss assumption. |

## Two proofs of the positive gain bound

The main theorem uses the [sampling proof](TrimodularIP/Positive/SamplingBound.lean)
of Theorem 10.1, following the manuscript's independent draws.
An alternative [finite selection proof](TrimodularIP/Positive/Theorem.lean)
has the same conclusion `PositiveGains`. The [sampling notes](notes/positive.md#independent-sampling)
link the probability limits, the choice of all ordered triples and the
integrality of doubled readings to the corresponding Lean checks.

## Following a proof

Start at the paper label in [STATEMENTS.md](STATEMENTS.md). The theorem
can use a stronger or more general lemma than the one advertised separately.
For example, `SingleCall.timed` and `SingleCall.composeCramer` both use
`SingleCall.reduction`. Only the composition is used directly by the
main proof. To trace this dependency from Theorem 1.1, run the following
in `trimodular/` with Python 3.10 or later.

```sh
python3 audit.py --check-report
python3 audit.py --trace SingleCall.composeCramer
python3 audit.py --trace SingleCall.reduction
python3 audit.py --start SingleCall.timed --trace SingleCall.reduction
```

These offline commands check for changes to the archived inputs and output
files. They do not invoke Lean. `--trace` prints a shortest path in the
reviewed declaration graph, including dependencies of types and proof
terms. It accepts full names or names without the common
`GroupOptimization.TrimodularIP.` prefix. `UsesRows` in the TSV lists
one-based line numbers in that same file. Each link goes to the first
reviewed local declaration on a path, skipping generated intermediate
constants. The full replay also checks the skipped declarations and
imported dependencies. A separate paper result may have no path from
Theorem 1.1. See `InMainProof` for the actual transitive relation.

For paths through imported proofs, use [dependencies.py](tools/dependencies.py)
after writing a replay report. This also works with the gzip copy of the
graph in the offline bundle. The tool checks the graph fingerprint, then
shows exact compiler names and modules. For example, the first command
finds all mapped results using Paper II's decomposition module and a shortest
path to it from Theorem 1.1. The second checks one path in the sampling proof.

```sh
python3 tools/dependencies.py --module GroupOptimization.Matroid.SeymourDecomp
python3 tools/dependencies.py --start Positive.by_sampling --to Positive.TriplePoint.cheapest_corner
```

## Offline explorer

Run `python3 tools/explore.py` from `trimodular/` and open the resulting
`.lake/explorer.html` locally. The generator checks the archived report
and embeds the paper's sections, Lean files and review records. Each
result shows the paper text, the Lean proposition and proof, and their
separate dependency counts. Search declarations by name, signature,
label or review text. Select any helper to see its compiled type, source,
axioms and links to other reviewed statements. Expand the full section
to read standing assumptions. A review of an unnumbered passage links
to that passage in the section. The page
works offline.

## Sources and dependencies

The [original inventory](../manuscripts/trimodular-ip) preserves the exact TeX files used for review.
The [public bootstrap](bootstrap/prepare.py) reconstructs the dependency from the Git objects of Papers I and II in this repository.
It applies [a documentation and packaging patch](bootstrap/papers.patch) in a temporary Git index.
No Lean sources change in this step. The resulting 2,758 files must match the tree pinned in [papers.py](papers.py).
The bootstrap checks the files in `.lake/papers` and refuses to overwrite a modified copy.
See [SOURCES.md](../SOURCES.md) for provenance, licenses and adaptations.

Lake pins Mathlib and the other Lean dependencies in [lake-manifest.json](lake-manifest.json).
The [reuse guide](notes/reuse.md) traces specific imported results,
including the path to Paper I through Paper II's TU algorithm.

## Checking

Use a Git clone and Python 3.10 or newer. From the repository root run

```sh
./verify-trimodular.sh
```

This verifies the archived evidence offline. For a fresh check, install Elan and Bubblewrap on Linux and run
`./verify-trimodular.sh --replay`. The script builds a separate working copy under `lean/trimodular/.lake/`,
replays the proofs, checks the default library and compares all 72 solutions with the independent statements.
It uses the low-memory partition described below. The [toolchain](lean-toolchain) and package revisions are pinned.

For a manual build with the original dependency, start at the repository root. The largest finite proofs can require substantial memory.

```sh
cd lean/trimodular
python3 bootstrap/prepare.py
lake exe cache get
lake build
lake env lean challenge-trimodular.lean
lake env lean challenge-results.lean
python3 audit.py --strict --replay
```

Run `python3 -B tools/test_audit.py` in the project for audit regression tests.

The offline command `python3 audit.py --strict` checks the imported
section order, numbering conventions, result titles, source locations and
hashes. It also checks for import cycles and keeps the solution modules
out of the public statement imports. Use `--refresh` to regenerate the
umbrella, the statement printer and the Markdown index after edits.

Strict mode requires a current review for every local source declaration,
including both entries in the main challenge. Each result needs a
`PROVED` assessment and a `MATCH` review under its own paper label for
both the proposition and theorem. It also checks the supporting names
and all three comparator configurations. The [reviews](reviews/README.md)
are independent AI comparisons. Readers still need to judge whether
the propositions capture the paper's intended claims.

`--verify` builds all imports together. It resolves the exact compiler
names and source locations and requires each located declaration to be
a reviewed header or part of a reviewed inductive type or structure.
It compiles the verbatim challenge separately, checks the named equality
against the two constants, and imports the compiled proposition into
a fresh file with the solution. It checks the application of the main
theorem to that proposition. It checks all 72 named propositions, their
module ownership and independence from the solution. The type of each
solution theorem must be the named proposition itself. It writes the
mapped signatures, source ranges and transitive axioms to
`.lake/trimodular-audit/Endpoints.json`. It also matches all reviewed
source headers with the signatures Lean prints for their compiler names. The only accepted axioms are
`propext`, `Quot.sound` and `Classical.choice`. `--replay` includes these
steps and rechecks the named equality, acceptance proof, all local
logical declarations and their dependencies in a fresh Lean kernel. It includes unused private helpers, verifies any
alternate theorem bodies, distinguishes runtime copies and records the
declaration inventory and dependency edges as JSON Lines in the same
directory. The replay tool is adapted from the earlier repository audit at
`3f6c55eeac03f0a49c4b288e351988e18798810f`.

To replace the evidence in the current checkout after a successful
replay, run `python3 audit.py --strict --replay --write-report`. This also
checks the Paper I and II tree, dependency revisions and tracked package
changes before and after verification. A recorded report is a reproducible
summary. Replaying the proof is the way to check it independently.

## Additional replay with the unmodified release

To check every module that can be built without the memory-intensive
`GroupOptimization.Matroid.SeymourDecomp`, run this in the original
`trimodular/` directory. It does not require a preceding full build.

```sh
python3 bootstrap/prepare.py
lake exe cache get
python3 original.py --write-report
```

[`original.py`](original.py) verifies the original release tree and the
package revisions. It selects the local modules whose transitive imports
avoid that file, checks the actual module list in Lean, then replays all
local logical declarations in those modules and their dependencies in a
fresh kernel. It checks the reviewed module of every included endpoint.
The [supplementary report](verification/Original.json) names the excluded
modules, endpoints and paper labels affected. This check **excludes
Theorem 1.1**. The full proof and the standalone challenge acceptance
are checked by `audit.py --strict --replay`.

Run `python3 original.py --check-report` for an offline comparison.
It checks the combined input fingerprint, scope and count consistency.
When the original release is installed it also recomputes the import
selection. Without it, only the internal consistency of the recorded
selection is checked. A fresh replay is needed to verify the proofs.

## Sandboxed comparison

On Linux with Bubblewrap available, run `python3 tools/compare.py` in
the same project used to build the proofs. Use real directories for
the project and its dependencies, so the sandbox can see them. The
[wrapper](tools/compare.py) invokes the toolchain's `lake comparator`
with [this configuration](challenge-trimodular.json). The configuration
alone needs the temporary module prepared by the wrapper.

The default target is Theorem 1.1. Use `--all-three` for Theorems 1.1–1.3
or `--all-results` for the [complete list of 72](challenge-results.json).
The latter includes all statement modules and the public challenge.

```sh
python3 tools/compare.py --all-results
```

As in Papers I and II, the expected export needs a theorem declaration
with the target type. The wrapper creates a disposable file under
`.lake/trimodular-comparator`, appending a proof hole for each expected
type. It removes that file on exit. The default build and the solution
never import it. The comparator checks the solution proofs against the
selected expectations. `--paranoid` also requests the bundled external
checkers. The [registry review](reviews/results.md) and [challenge
review](reviews/comparator.md) explain the differences between this
comparison and the full replay. Only the latter also checks the separate
application to the verbatim compiled challenge and every unused helper.

The sandboxed comparison passed for all 72 results on the low-memory build
with Lean's default kernel. The [comparison record](verification/README.md#sandboxed-comparison)
links both export lists and the kernel verdict. The [full replay report](verification/Replay.json)
records the separate check of all 72 results and their helpers. A sandboxed
[`lake check`](verification/README.md#default-library-check) also passed
for the entire default library on this build.

## Optional low-memory check

The largest finite-decision proofs in Paper II's `SeymourDecomp.lean`
exceeded the memory available in a 15 GiB WSL environment. The optional
[build helper](low_memory.py) creates a separate source snapshot that
uses smaller private lemmas for these checks. All public statements,
finite tables and certificates stay the same. The helper checks both
the original file and the generated file against SHA-256 digests. It
also selects single-threaded elaboration and a memory limit for the
Paper I and II library in this copy.

Run the following from the original `trimodular` directory. The snapshot
is independent, so source edits after creation do not enter that run.

```sh
python3 bootstrap/prepare.py
python3 low_memory.py
cd .lake/low-memory/trimodular
lake exe cache get
LEAN_NUM_THREADS=1 python3 audit.py --strict --replay --write-report
```

**Proof difference.** Five-coextension cases and basis certificates use
square grids of subcases. Eight other private theorems split by the finite
input value. Large terminal continuations split again by the next element.
Each case uses Lean's kernel decision procedure. The original theorem
follows by exhausting the finite index or decomposing it by division with
remainder. The generated proofs contain no native decisions or added
axioms. This build variant changes the proof terms of the imported private
lemmas and should be identified explicitly when reporting a replay.
The original pinned source in `.lake/papers` remains unchanged.
An [independent comparison](reviews/dependency.md) lists all ten changed
private proofs and traces their use through Paper II's TU algorithm.
