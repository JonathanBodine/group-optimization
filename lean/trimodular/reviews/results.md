# Independent audit of the 72 statement and proof pairs

PK-agent:algorithm-review. I inspected the code and ran the read-only Python
registry, coverage and generation checks in memory. I did not run Lean, the
comparator or kernel replay for this review.

**Current register.** The TeX order and labels agree with the [register](../results.tsv).
I found no additional unlabelled theorem, lemma, proposition, corollary or
lettered claim in the section files. All 144 principal names are distinct.
Both members of every pair have a current file-bound MATCH for the label.
The generated [statements](../challenge-results.lean), aggregate imports and
Markdown index agreed with disk. Every supporting name had a review.

**Compiled checks.** [audit.py](../audit.py) builds the aggregate, separately
checks the statement imports and runs [Inspect](../tools/Inspect.lean).
It resolves the reviewed source names, locations and kinds against compiler
ranges. In both verification modes [Replay](../tools/Replay.lean) checks
all 72 rows before the early return for challenge-only inspection. It requires
distinct names, the expected owner modules, a definition of type `Prop` and a
theorem whose type is literally the corresponding constant. A theorem merely
mentioning the proposition or proving an equivalent formula fails this test.
The separate statement import check rejects solution modules even if unused.
The union of statement dependency closures is also checked for forbidden
owners, partial or unsafe dependencies and extra axioms. Only full replay
rechecks every proof in the fresh kernel. The separate acceptance theorem
applies the solution to the independently compiled expansion of Theorem 1.1.

**Comparison.** [compare.py](../tools/compare.py) generated 72 expectations
in memory for the all-results mode. The [configuration](../challenge-results.json)
matches the ordered theorem names, expected and solution modules and three
allowed axioms. The holes belong solely to the temporary expected module.
The two exports share the public proposition definitions. Thus comparison
checks agreement against those definitions. It cannot detect a coordinated
weakening of a definition and proof, or a relabelling in an independently
altered register and config. Strict review coverage is what ties the two names
to each manuscript label. The offline report checks fingerprints and graph
consistency. It cannot authenticate a replacement report or rerun the kernel.

**Metadata.** I checked the counter definitions in the
[preamble](../../manuscripts/trimodular-ip/shared/preamble.tex#L24) and
independently recounted the section inputs with TeX comments removed.
The shared numeric counter gives 9 theorems, 42 lemmas, 3 propositions
and 3 corollaries. The separate alphabetic counter gives 15 claims.
Both counters restart in each section. All 72 numbers, environment kinds,
titles, labels, section files and label lines agreed with the
[inventory](inventory.tsv). The audit also checks the section digests.
Its parser assumes this manuscript's direct inputs, literal environments
and counters. It does not execute TeX or interpret comments, macro
expansion or manual counter adjustments.

The strict coverage check passed for the register I inspected. Supporting
names require a unique reviewed file and an unambiguous source link.
They may refer to helpers reviewed under another label. For both members
of each public pair the audit requires a current MATCH for that exact label.
For `UnitBox.BinarySolver` it selects [decision-contract.tsv](decision-contract.tsv#L2)
and preserves the HELPER review in [timing.tsv](timing.tsv#L145) under `OtherReviews`.
Review provenance and the meaning of prose scopes still require human checks.
