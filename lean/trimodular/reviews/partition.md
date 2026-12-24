# Independent review of the Paper II partition by declaration

PK-agent:dependency-review. [Partition.tsv](../verification/Partition.tsv)
records 598 new private helpers and ten revised private proofs in
`GroupOptimization/Matroid/SeymourDecomp.lean`. This supplements the
[earlier file comparison](dependency.md) with a separate source check
of each generated declaration. I read the unmodified pin and called
[partition](../low_memory.py) in memory. I did not run Lean, check the
unmodified proof terms or measure reachability in a new replay.

`Name` is the exact source identifier in `GroupOptimization.Decomposition`.
`Parent` names the original theorem, including for nested continuations.
The two line numbers locate the parent in the pin and this declaration
in the generated file, starting at one. `MATCH` means the original
statement is preserved. `HELPER` identifies a new component of its proof.
These assessments are separate from the manuscript result register.

## What I checked

I compared each complete generated declaration, ignoring whitespace,
with the expected header and proof for its case. The table gives the
actual header with whitespace collapsed. Each declaration digest covers
the original UTF-8 bytes from `private` through the last line of the
body, excluding the trailing newline. The partition digest also covers
the surrounding options, tables and all intervening text.

* For the two grids I extracted the local predicate at pin lines 310–312
  and the basis predicate at 2550. I checked each block substitution,
  all 64 and 1,024 index pairs, and the two reconstructions by quotient
  and remainder. The latter theorem moves the explicit universal
  binder into its parameter list. The former changes only the proof
  supplied for the local predicate.
* For the other eight theorems I specialized the original result type
  at each input, checked the remaining quantifiers, and matched the
  ordered references in each exhaustive proof. The 34 root cases use
  false before true, each with indices 0 through 16.
* I parsed the 64 words from the pinned `terminalRoots` array. The 47
  words at least 2³²⁰ use direct decisions. For the other 17, I checked
  the injectivity and chord steps and compared `terminalContinuation`
  with lines 7214–7218. For each of the 391 insertions I checked the
  root, index, modulus-four choice and use of the original
  `terminalRows0` implication. A conditional statement is checked
  even when its premise fails.

## Recheck the references

From `trimodular/` with the pinned sources installed, the following
Python checks the row inventory, locations, headers and hashes. The
mathematical comparison of scopes is a separate judgment.

```python
import csv, hashlib, re
from pathlib import Path
import low_memory as lm

def sha(b):
    return hashlib.sha256(b).hexdigest()

def index(b):
    lines = b.decode().splitlines()
    return {m[2]: (i, m[1]) for i, s in enumerate(lines, 1)
            if (m := re.match(r"private (def|abbrev|theorem) (\w+) ", s))}

pin = (lm.papers.PAPERS / lm.MODULE).read_bytes()
part = lm.partition(pin)
old, new = index(pin), index(part)
with Path("verification/Partition.tsv").open(encoding="utf-8", newline="") as f:
    rows = list(csv.DictReader(f, delimiter="\t"))
names = {r["Name"] for r in rows}
parents = {r["Parent"] for r in rows}
assert len(names) == len(rows) == 608 and len(parents) == 10
assert names == (new.keys() - old.keys()) | parents
lines = part.decode().splitlines(keepends=True)
for r in rows:
    n, p = r["Name"], r["Parent"]
    assert old[p] == (int(r["PinLine"]), "theorem")
    assert r["Verdict"] == ("MATCH" if n == p else "HELPER")
    i = int(r["GeneratedLine"])
    assert new[n] == (i, r["Kind"])
    block = "".join(lines[i-1:]).split("\n\n", 1)[0]
    sep = " := by\n" if r["Kind"] == "theorem" else " :=\n"
    assert r["Header"] == " ".join(block.split(sep, 1)[0].split())
    assert sha(block.encode()) == r["DeclarationSHA256"]
    assert sha(part) == r["PartitionSHA256"] == lm.RESULT
```
