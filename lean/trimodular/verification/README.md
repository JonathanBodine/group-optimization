# Verification of the trimodular manuscript

The [challenge](../challenge-trimodular.lean) and the
[proof of Theorem 1.1](../TrimodularIP/Main.lean) are separate files.
The result concerns the existence of one program on the Paper II machine.
The [statement index](../STATEMENTS.md) starts with the main theorem and
covers every numbered result and lettered claim in the manuscript.

## Scope of the two replays

| Check | Project modules | Mapped declarations | Results with all mapped declarations | Logical declarations replayed with dependencies |
| --- | ---: | ---: | ---: | ---: |
| [Full replay](Replay.json), low-memory build | 980 | 727 | 72 | 139,060 |
| [Additional replay](Original.json), original release | 946 | 702 | 68 | 103,575 |

The module counts exclude the generated umbrella. A result can have several
mapped declarations, for instance a mathematical lemma and its running-time
bound. Each count in the final column includes the entire dependency closure
of the corresponding development. The two checks overlap.

**The full replay includes Theorem 1.1.** It also replays a separate
application of that theorem to the verbatim compiled challenge statement.
The [named equality](../challenge-trimodular.lean#L24) checks that this
expanded contract and the public proposition are definitionally equal.
The kernel replays the equality as well as the application.
There are 134,477 declarations in the main theorem's closure, 134,479
in that application, and 12,140 logical declarations local to this project
in the full inventory. The only axioms used by the main theorem are
`propext`, `Classical.choice` and `Quot.sound`. The replay checks theorem
bodies and their dependencies in a fresh Lean kernel. It compares the
foundational declarations against a fresh import of `Init`.

The [independent statement comparisons](../reviews/README.md) cover
6,214 local source declarations, including the public challenge. Their
verdicts describe the correspondence with the manuscript. The proof check
verifies the formal statements. The [differences log](../DIFFERENCES.md)
lists qualifications, counterexamples and alternate proofs for the authors.

### Where to check the proof route

The [main proof](../TrimodularIP/Main.lean) applies
[`SingleCall.composeCramer`](../TrimodularIP/SingleCall/Cramer.lean)
to the threshold tests and the charged-weight bound. Tracing the dependencies
confirms that this composition uses the Cramer interval and ordered trial
count from §3.6, the projected minimization in §4, the half-step and integral
count in §7, the batch expenses in §8, the probability argument in §9 and
the independent sampling proof in §10. The [reuse guide](../notes/reuse.md)
follows the imported TU optimization proof to Paper II and the table
computation to Paper I.

The public contract uses the rank-order minor bound and the original
arrays. There is no hypothesis supplying an algorithm, a value of R, or
a bound on the amount of charged weight. The [external weight reduction
note](../notes/compression.md) distinguishes the numerical bound in the
cited result from the bit bound used by the verified program.

## Why the scopes differ

The release is pinned to `b26a0a2c1f6b689299b1797341abae60898c7f29`.
Elaboration of Paper II's `GroupOptimization.Matroid.SeymourDecomp`
exceeded available memory here. The full proof uses the
[low-memory partition](../low_memory.py) of ten private proofs. It leaves the
public theorems, computational definitions and certificate tables unchanged.
The [source comparison](../reviews/dependency.md) identifies the private
lemmas and the path through Paper II's TU solver. The [partition review](../reviews/partition.md)
checks each of the 598 private helpers and ten revised proofs.
All [608 entries](Partition.tsv) occur in the main theorem's dependency graph.
A full build using the original ten proofs remains unverified here.

The additional replay uses the original release and omits all 34 project
modules that import that file, including indirect imports. Its scope omits
25 mapped declarations. Four rows of the statement index are affected.
They are Theorem 1.1, Lemmas 3.4 and 3.5 and Theorem 3.6.
[Original.json](Original.json) lists every affected name and module.

Module imports give a conservative count. In the full replay's actual
declaration graph, 19 of the 727 mapped declarations reach
`SeymourDecomp` by following types or proof terms. This includes Theorem 1.1.
One path runs through `Program.smallOrders`, `inequalitiesAndCoordinateBounds`,
`tuOptimization`, `signedDecomposition`, `Decomposition.main`,
`MinimalMixed.large_exception` and the private `terminal_table`.

## Sandboxed comparison

Lean's default kernel accepted all 72 solutions in a separate run of
`lake comparator` on Linux with Bubblewrap. The build used the same
low-memory partition, Lean version and 1,273 input hashes as
[Replay.json](Replay.json). The inputs matched before and after the run.
From that build's `trimodular/` directory, run

```sh
python3 tools/compare.py --all-results
```

[Comparator.txt](Comparator.txt) contains selected lines from the successful
run, including both complete export lists and the final verdict. The lists
agree in order. Both contain the 72 theorem names in
[challenge-results.json](../challenge-results.json) plus 33 names from Lean.
The [wrapper](../tools/compare.py) creates a disposable module of expected
types with proof holes. Only the solution export supplies the proofs under
test. The run did not use the optional `--paranoid` checkers.

This comparison checks the proofs against the expected Lean propositions.
The [statement reviews](../reviews/README.md) address how those propositions
correspond to the manuscript. The full replay also checks unused helpers and
the application to the separately compiled public challenge.

## Default library check

Running `lake check` separately in the same low-memory build succeeded
with exit code zero. Lake built and exported the default
[`TrimodularIP` library](../lakefile.toml) in a Linux sandbox.
The temporary comparison module was absent. All 1,273 input hashes
still matched after this run. The final output was

```text
Lean default kernel accepts the solution
Uses axioms: propext, Quot.sound, Classical.choice
```

This check covers the library export. The comparison above also checks
the 72 expected types. Use the separate challenge replay to verify the
application of Theorem 1.1 to the standalone contract.

## Checking the record

Use [these instructions](../README.md#checking) for a fresh proof check.
For an offline review run the following commands from the `trimodular`
directory with Python 3.10 or newer.

```sh
python3 audit.py --check-report
python3 original.py --check-report
python3 audit.py --trace SingleCall.composeCramer
python3 audit.py --start challengeTrimodular_eq --trace Trimodular
python3 tools/explore.py
```

The first command checks the recorded source and output hashes, package
pins, proof counts and local dependency index. The second checks the
supplementary scope, recomputing the module selection when the original
dependency is installed. No Lean check occurs in these offline commands.
The hashes identify inputs relative to these reports. They provide no
independent authentication.

* [Endpoints.json](Endpoints.json) records the full Lean type, position,
  axioms and membership in the main proof for every mapped declaration.
* [Declarations.tsv](Declarations.tsv) gives each reviewed declaration
  and its first reviewed dependencies, skipping compiler-generated nodes.
* [Signatures.jsonl](Signatures.jsonl) records the compiled signature,
  source range, compiler name and transitive axioms of **every** reviewed
  local header. Row numbers match [Declarations.tsv](Declarations.tsv).
  The transitive axioms are computed from the replay graph and checked
  against Lean's own collector at every mapped declaration.
* [Replay.json](Replay.json) identifies the exact Lean version, release,
  package commits, audit inputs and SHA-256 of the full dependency graph.

With the full graph from the replay or the offline bundle, the following
commands check the graph hash and trace dependencies through imported
projects. The last command follows the manuscript's independent draws
for Theorem 10.1. This is the route used in the main proof.

```sh
python3 tools/dependencies.py --module GroupOptimization.Matroid.SeymourDecomp
python3 tools/dependencies.py --to CongruencySubmodular.minimizationWithTables
python3 tools/dependencies.py --start Positive.by_sampling --to Positive.TriplePoint.cheapest_corner
```

The graph is written as `.lake/trimodular-audit/Dependencies.jsonl`.
The tool also accepts the same file with a `.gz` suffix. Each line of the
uncompressed file contains the compiler name, its module and the list of
declarations it uses. The full graph includes generated helpers, private
lemmas and imported dependencies. Use the graph to trace references.
A fresh replay checks the proof terms themselves.
