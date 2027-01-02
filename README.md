# Strongly polynomial algorithms for group-constrained submodular minimization and Δ-modular integer programming

Lean 4 formalizations of four papers by Jonathan Bodine and Phillip Kerger,
including the [proof for every fixed positive Δ](lean/Challenges/DeltaModularIP/STATEMENTS.md).

| Paper | PDF | Formal statements |
|---|---|---|
| Paper I: Submodular Minimization under Congruence Constraints for Every Fixed Modulus | [PDF](congruency-submodular/congruency-submodular.pdf) | [scope](congruency-submodular/SCOPE.md) |
| Paper II: Strongly Polynomial Algorithms for Integer Programming beyond Total Unimodularity | [PDF](group-constrained-ip/group-constrained-ip.pdf) | [scope](group-constrained-ip/SCOPE.md) |
| Paper III: A Strongly Polynomial Algorithm for Trimodular Integer Programming | [PDF](trimodular-ip/trimodular-ip.pdf) | [scope](trimodular-ip/SCOPE.md) |
| Paper IV: A Strongly Polynomial Algorithm for Δ-Modular Integer Programming | — | [scope](lean/Challenges/DeltaModularIP/SCOPE.md) · [result index](lean/Challenges/DeltaModularIP/STATEMENTS.md) |

The folders for Papers I–III include the PDF, LaTeX sources, abstract,
citation and scope of the Lean proofs. The formalizations of all four
papers are in `lean/`.

## Verifying the Lean proofs

### Paper IV · Integer programming for every fixed Δ

The [result index](lean/Challenges/DeltaModularIP/STATEMENTS.md) maps **490 Lean comparisons**
to the revised manuscript, including the 75 theorems, propositions and corollaries
listed in Appendix R. The remaining comparisons cover lemmas, claims and proof steps.
The [scope](lean/Challenges/DeltaModularIP/SCOPE.md) explains the input conventions
and the [module index](lean/GroupOptimization/DeltaModularIP/MODULES.md) lists the proofs.

**Theorem 1.1** covers arbitrary rank, integral right-hand sides, rational
objectives and a prescribed label in a finite abelian group. For fixed
positive bounds on rank-order minors and group order, a single deterministic
strongly polynomial program reports infeasibility, returns an optimum or
returns a feasible point with an integral improving direction of label zero.

See the [statement](lean/Challenges/DeltaModularIP/DeltaModularIntegerProgramming.lean),
[proof](lean/GroupOptimization/DeltaModularIP/DeltaModularIntegerProgramming.lean#L683)
and [comparator configuration](lean/Challenges/DeltaModularIP/DeltaModularIntegerProgramming.json).
The statement files contain placeholders for comparison. The proofs are under
[GroupOptimization/DeltaModularIP](lean/GroupOptimization/DeltaModularIP).

To check Paper IV in a Linux Docker container, run `./verify-delta-modular.sh`.
This builds the library, runs `lake check` and compares all 490 results together.
For instructions on checking one result, see the [Lean project](lean/README.md#building-and-checking).

The [January 1 formalization](lean/general-delta/PAPER.md) and its
[verification record](lean/general-delta/verification) remain available for the
earlier manuscript. Use `./verify-general-delta.sh` for that snapshot.
Use a full Git clone when checking archived versions, including Paper III.

### Paper III

The [trimodular project](lean/trimodular) uses the definitions and proofs from Papers I and II.
Start with the [main statement](lean/trimodular/challenge-trimodular.lean), its [proof](lean/trimodular/TrimodularIP/Main.lean), or the [index of all 72 results](trimodular-ip/SCOPE.md).

From the repository root, run `./verify-trimodular.sh` with Git and Python 3.10 or later to check the archived reports, the pinned inputs and the result index.
For a fresh proof check on Linux with Elan and Bubblewrap, run `./verify-trimodular.sh --replay`.
This uses the [low-memory build](lean/trimodular/README.md#optional-low-memory-check) described in Appendix D.
The [verification record](lean/trimodular/verification) gives the scope of each check.

### Papers I and II

`lean/` is the original Lake project for these two papers (Lean 4, Mathlib). [`lean/MODEL.md`](lean/MODEL.md) explains the model of computation
behind every "strongly polynomial" claim; its formal definition is `lean/Challenges/Model.lean`, which every
statement imports. `lean/Challenges/` holds, for each theorem, proposition and corollary, a statement-only file
and a comparator configuration; the lemmas and claims have theirs in the `Lemmas` folders. The `STATEMENTS.md` in
each paper's folder there maps every numbered statement of the paper to its Lean statement. `lake comparator` checks
that the library proves exactly the statement in a challenge file, using only the axioms
`propext`, `Quot.sound` and `Classical.choice`. On Linux, with bubblewrap installed:

```sh
cd lean
lake exe cache get
lake build
lake check
lake comparator --config Challenges/CongruencySubmodular/Minimization.json
```

The last command checks one statement, Theorem 1.1 of Paper I. For the full check (`lake build`, `lake check` and
all 627 configurations across Papers I, II and IV), run `./verify.sh` from the top folder; it uses a Docker container built from
`lean/Dockerfile`. The largest configurations need substantial memory.

## How this work was produced

The results and proofs in these papers were derived with the help of AI agents, which also assisted in drafting the manuscripts.
The authors directed the work and take full responsibility for its content and all statements therein.
The scope links above specify exactly which statements Lean verifies for each paper.

## Corrections

Corrections are released as new versions and listed in [history.md](history.md); earlier versions stay available.
To report an error, please open an issue; pull requests are closed automatically.

## License

Papers: CC BY 4.0. Lean code: Apache-2.0; files from other projects keep their licenses (see [`lean/NOTICE`](lean/NOTICE)). Details are in [LICENSE](LICENSE).
