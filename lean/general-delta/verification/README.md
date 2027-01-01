# Reading the verification evidence

> **Replay in progress.** The paper-matched Lean build, statement comparisons
> and axiom checks passed. The archived reports at this commit still cover
> the [previous version](https://github.com/JonathanBodine/group-optimization/tree/b3bf2c5281747f322e1173fa5a8e8a55df6ce5d1/lean/general-delta).
> Until the reports are updated, check the new index with
> `python3 -B audit.py --require-paper` from `lean/general-delta`.
> `--check-record` will detect the different source hashes.

**Theorem 1.3 is proved.** Its [standalone challenge](../challenge-general-delta.lean)
and [proof](../GeneralDeltaIP/Solution/Results.lean) are both in the replay.
The [manuscript index](../PAPER.md) covers 72 numbered results. Of these,
70 have direct or stronger proofs. Theorem 5.8 and Lemma 6.8(3) each have
a qualified proof and a verified counterexample to the unrestricted reading.
The assumptions in those two statements do not enter the main proof.

The larger [registry](../STATEMENTS.md) includes intermediate results.
It contains 4,089 checked statement and proof pairs, of which 3,836 are
direct statements and 253 are implications. The checker compares every
proof with its exact public proposition.

## Checking the manuscript index

From this project's directory, run `python3 -B audit.py --require-paper`
to check the mapping against the pinned headings, registered theorem
pairs and independent reviews. The optional command below also checks
the PDF hash, all printed headings and the corresponding page destinations.
It requires pypdf and the 1 January 2027 manuscript.

```sh
python3 -B audit.py --require-paper --paper-pdf /path/to/delta-modular-IP.pdf
```

## Quick audit

Run these commands from the root of the public repository with Git and
Python 3.10 or newer. The [script](../../../verify-general-delta.sh) also
checks the earlier papers and prepares the build dependencies.

```sh
./verify-general-delta.sh
```

The command checks consistency of the saved inventory, signatures,
reviews, source and report hashes, dependency metadata and replay log.
It does not start Lean. These files are reproducibility evidence. A fresh
kernel replay remains the independent check of their mathematical content.

## Fresh verification

For the archived dependency variant, run `./verify-general-delta.sh --replay`
from the repository root. To check a build manually after
[preparing dependencies](../README.md#building), run the following
inside the selected build copy.

```sh
python3 -B audit.py --verify
python3 -B audit.py --replay
```

The first command builds the full umbrella with Lake, compiles the public
challenge as a separate module, checks that the statement dependencies
are independent of the local solutions, compares named proof types and
inspects the logical closure. The second repeats those checks and replays
that closure from an empty Lean kernel. It includes otherwise unused local
theorems, private declarations and helpers, and only the imported declarations
needed by the logical closure. Generated runtime implementations are listed
separately and forbidden as logical dependencies.

[Replay.lean](../tools/Replay.lean) compares used primitives and axioms
with a separate import of `Init`. The only allowed axioms are
`propext`, `Classical.choice` and `Quot.sound`. When an equation theorem
occurs in several modules, the checker also compares the occurrences and
checks alternative proof bodies, if any. The two standalone endpoints
are the challenge definition and its equality to the named claim.

To regenerate all saved data in the selected copy, use
`python3 -B audit.py --record`. This includes a normal build and a full
replay. The `--built` shortcut and development mode are disabled for
recording. The full transitive graph is retained locally in
`.lake/general-delta-audit/Dependencies.jsonl`.

## Files

| File | What to look for |
| --- | --- |
| [Replay.json](Replay.json) | Exact input and report hashes, dependency tree, review counts, status totals and closure size. |
| [Replay.log](Replay.log) | The successful checker's output, including every checked theorem pair. |
| [Endpoints.json](Endpoints.json) | Public signatures, source locations, declaration kinds and transitive axioms. |
| [Signatures.jsonl](Signatures.jsonl) | One compiler signature per reviewed source declaration, including private raw names, and the review batch. |
| [Local.jsonl](Local.jsonl) | Logical edges to other local constants, directly used external modules, and compiler runtime copies with their owners. |
| [Imports.json](Imports.json) | Direct local imports by module, excluding the generated umbrella. |

Start at a proof in [the index](../STATEMENTS.md). To follow its proof
dependencies, find its raw name in `Local.jsonl` and follow the names in
`local`. The `external_modules` list identifies imported results at module
granularity. An import edge can exist even if no constant from that module
occurs in the proof.

Statement reviews in [reviews](../reviews/) were performed by independent
Astra 6.3 medium agents. `MATCH` marks an intended statement or specified
part. `HELPER` marks support, an equivalent formulation or a variant with
its scope recorded. A pending or flagged item blocks strict verification.
The SHA column is the first 16 uppercase hexadecimal characters of the raw
source file's SHA-256. Changing any part of a reviewed file invalidates
that file's rows.
