# Reading the verification evidence

The [independent challenge](../challenge-general-delta.lean) expands
**Theorem 1.1**. Its [proof](../GeneralDeltaIP/AstraMain/Theorem.lean)
handles arbitrary rank, rational profit and a prescribed finite abelian
group label. The [paper index](../PAPER.md) covers **339 numbered results**
in the revised 507-page manuscript. Each row has a named statement,
a proof of that proposition and an independent statement review.

The [full registry](../STATEMENTS.md) also includes auxiliary statements,
alternative proofs and conditional reductions. The audit checks their
types separately. Conditional reductions cannot satisfy the direct
proof requirement for a numbered result.

## Checking the manuscript index

Run `python3 -B audit.py --require-paper` from `general-delta/`.
This checks the saved inventory, Lean references and reviews. The
[headings](../paper/headings.tsv) are pinned by hash in
[paper.py](../paper.py). Each numbered review identifies the exact
TeX statement by SHA-256 and records both Lean names.

To compare the inventory directly with the source edition, set
`MANUSCRIPT` to the `manuscripts/astra-delta` directory at the revision
given in [the index](../PAPER.md). The source checks compare all
statement hashes, labels, source locations, PDF destinations and page
numbers in order. Only the PDF check requires pypdf.

```sh
python3 -B audit.py --require-paper \
  --paper-tex "$MANUSCRIPT/paper" \
  --paper-pdf "$MANUSCRIPT/output/pdf/Astra-Delta-Modular-IP.pdf"
```

## Quick audit

From `general-delta/` with Python 3.10+ and the sibling trimodular project,
run `python3 -B audit.py --require-paper --check-record`. This checks
the saved inventory, signatures, reviews, source and report hashes,
dependency metadata and replay log. It includes the [two imported Lean
libraries](../vendor/README.md). It does not start Lean. A fresh replay
is the independent check of the proofs.

In a research checkout, `python3 -B audit.py --check-sources` also checks
the pinned Git records for the supporting library against
[sources.json](../sources.json). The public replay does not need access
to those Git objects.

## Fresh verification

After [preparing dependencies](../README.md#building), run the following
inside the selected build copy.

```sh
python3 -B audit.py --require-paper --verify
python3 -B audit.py --require-paper --replay
```

The first command builds the full umbrella with Lake, compiles the public
challenge as a separate module, checks that the statement dependencies
are independent of the local solutions, compares named proof types,
checks both indexes against Lean's declaration locations and inspects
the logical closure. The second repeats those checks and replays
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
`python3 -B audit.py --require-paper --record`. This includes a normal build and a full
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
