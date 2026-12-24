# Independent review of the three headline checks

PK-agent:astra_dependency. This is a source review of the verification
logic. I did not run Lean, the comparator or the replay.

| Theorem | Public proposition | Solution theorem |
| --- | --- | --- |
| 1.1 | [Trimodular](../TrimodularChallenges/Main.lean) | [trimodular](../TrimodularIP/Main.lean) |
| 1.2 | [RepresentingCongruence](../TrimodularChallenges/Representative.lean) | [representingCongruence](../TrimodularIP/Introduction/RepresentativeContract.lean) |
| 1.3 | [ChargedRayWeight](../TrimodularChallenges/Weight.lean) | [chargedRayWeight](../TrimodularIP/Introduction/WeightContract.lean) |

[Replay.lean](../tools/Replay.lean) checks the module owners, declaration
kinds and exact expression of each theorem type. It must be the named
proposition itself. Each proposition must have type Prop. The dependency
walk from each statement rejects references to the solution tree and the
temporary challenge modules. I found no solution imports in the public
statement trees. Theorem 1.1 also has a separately compiled expanded
[challenge](../challenge-trimodular.lean) and an acceptance proof. For
1.2 and 1.3 the public definitions themselves are the specifications.
Independence here concerns statements from solutions. The proofs can
share lemmas.

[audit.py](../audit.py) requests these three checks in both verification
modes. Only replay rechecks the logical declarations and their
dependencies in an empty kernel. The mode named `--challenge-only`
inside the Lean tool stops after inspection and the foundation check
for the acceptance proof. Invoking the Lean tool directly without
`TRIMODULAR_CHALLENGE_DIR` skips the headline checks.

The [comparator wrapper](../tools/compare.py) uses the
[default configuration](../challenge-trimodular.json) for 1.1 with
`TrimodularIP.Main`. With `--all-three` it uses the
[three-name configuration](../challenge-headlines.json) with
`TrimodularIP.All`. Both files agree with the table above for their
respective scopes. Only the temporary expected module contains the
theorem holes.

The shared [comparison_config](../evidence.py) validator checks the
complete parsed JSON object, including `TrimodularExpected`, the solution
module, the ordered theorem names and the permitted axioms
`propext`, `Quot.sound` and `Classical.choice`. The audit checks both
files. The wrapper validates the selected file before creating the
fixture and passes that filename to Lake from the same project root.
Omitting either structural theorem from the three-name configuration
now fails both the audit and the three-theorem wrapper invocation.
This assumes the configuration remains unchanged while Lake reads it.
Running Lake directly bypasses the Python guard. A replay report does
not certify a comparator run.

The [evidence script](../evidence.py) binds both configurations to the
recorded source hashes. At report generation it requires the three
proposition and theorem pairs among the endpoints and checks dependency
closures. Offline comparison checks hashes and summary consistency.
It does not reconstruct the full dependency graph or re-establish type
equality. The public specifications and their correspondence to the
manuscript remain subject to mathematical review.
