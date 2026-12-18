# Strongly polynomial algorithms for group-constrained submodular minimization and Δ-modular integer programming

Two papers by Jonathan Bodine and Phillip Kerger, with a Lean 4 formalization of their results.

| Paper | PDF | Formal statements |
|---|---|---|
| Paper I: Submodular Minimization under Congruence Constraints for Every Fixed Modulus | [PDF](congruency-submodular/congruency-submodular.pdf) | [scope](congruency-submodular/SCOPE.md) |
| Paper II: Strongly Polynomial Algorithms for Integer Programming beyond Total Unimodularity | [PDF](group-constrained-ip/group-constrained-ip.pdf) | [scope](group-constrained-ip/SCOPE.md) |

Each paper's folder holds its PDF, its LaTeX sources (`source/`), a README with its abstract and citation, and
`SCOPE.md`, which says what the Lean proves. `lean/` holds the formalization.

## Verifying the Lean proofs

`lean/` is one Lake project (Lean 4, Mathlib). [`lean/MODEL.md`](lean/MODEL.md) explains the model of computation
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
The authors directed the work and take full responsibility for its content and all statements therein. All numbered results are formally verified
in Lean 4, as described above.

## Corrections

Corrections are released as new versions and listed in [history.md](history.md); earlier versions stay available.
To report an error, please open an issue; pull requests are closed automatically.

## License

Papers: CC BY 4.0. Lean code: Apache-2.0; files from other projects keep their licenses (see [`lean/NOTICE`](lean/NOTICE)). Details are in [LICENSE](LICENSE).
