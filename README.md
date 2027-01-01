# Strongly polynomial algorithms for group-constrained submodular minimization and Δ-modular integer programming

Lean 4 formalizations of four papers by Jonathan Bodine and Phillip Kerger,
including the [proof for every fixed positive Δ](lean/general-delta).

| Paper | PDF | Formal statements |
|---|---|---|
| Paper I: Submodular Minimization under Congruence Constraints for Every Fixed Modulus | [PDF](congruency-submodular/congruency-submodular.pdf) | [scope](congruency-submodular/SCOPE.md) |
| Paper II: Strongly Polynomial Algorithms for Integer Programming beyond Total Unimodularity | [PDF](group-constrained-ip/group-constrained-ip.pdf) | [scope](group-constrained-ip/SCOPE.md) |
| Paper III: A Strongly Polynomial Algorithm for Trimodular Integer Programming | [PDF](trimodular-ip/trimodular-ip.pdf) | [scope](trimodular-ip/SCOPE.md) |
| Paper IV: Strongly Polynomial Integer Linear Programming with Bounded Subdeterminants | — | [scope and numbered results](lean/general-delta/PAPER.md) |

The folders for Papers I–III include the PDF, LaTeX sources, abstract,
citation and scope of the Lean proofs. The formalizations of all four
papers are in `lean/`.

## Verifying the Lean proofs

### Paper IV · Integer programming for every fixed Δ

> **Replay in progress.** The paper-matched Lean build, statement comparisons
> and axiom checks passed. The archived reports at this commit still cover
> the [previous version](https://github.com/JonathanBodine/group-optimization/tree/b3bf2c5281747f322e1173fa5a8e8a55df6ce5d1/lean/general-delta).
> Until the reports are updated, check the new index with
> `python3 -B audit.py --require-paper` from `lean/general-delta`.
> `--check-record` will detect the different source hashes.

The [index of 72 numbered results](lean/general-delta/PAPER.md) links the
1 January 2027 manuscript to Lean statements and proofs. There are 70
direct or stronger matches. Theorem 5.8 and Lemma 6.8(3) have
[qualified statements and verified counterexamples](lean/general-delta/DIFFERENCES.md).
The main theorem, Theorem 1.3, is proved independently of both qualifications.

The [general-Δ project](lean/general-delta) builds on Papers I–III. For each fixed positive Δ,
it proves that one deterministic strongly polynomial program solves all promised dimensions.
See the [standalone challenge](lean/general-delta/challenge-general-delta.lean),
[main proof](lean/general-delta/GeneralDeltaIP/Solution/Results.lean#L22) and
[arbitrary-rank version with rational bounds and costs](lean/general-delta/GeneralDeltaChallenges/Fractional.lean).

Run `./verify-general-delta.sh` with Git and Python 3.10 or later to check the
[archived evidence](lean/general-delta/verification). For a fresh Lean kernel replay on Linux
with Elan installed, run `./verify-general-delta.sh --replay`.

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
all 137 configurations), run `./verify.sh` from the top folder; it uses a Docker container built from
`lean/Dockerfile`. The largest configurations need a
lot of memory; our runs used a virtual machine with 24 GB.

## How this work was produced

The results and proofs in these papers were derived with the help of AI agents, which also assisted in drafting the manuscripts.
The authors directed the work and take full responsibility for its content and all statements therein.
The scope links above specify exactly which statements Lean verifies for each paper.

## Corrections

Corrections are released as new versions and listed in [history.md](history.md); earlier versions stay available.
To report an error, please open an issue; pull requests are closed automatically.

## License

Papers: CC BY 4.0. Lean code: Apache-2.0; files from other projects keep their licenses (see [`lean/NOTICE`](lean/NOTICE)). Details are in [LICENSE](LICENSE).
