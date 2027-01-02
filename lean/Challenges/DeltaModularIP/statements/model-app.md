## Appendix A. Model of computation

Appendix A (`model-app.tex`, `app:model`, pp. 138–140) has no numbered statements or
displays. It gives the full model of computation summarized in Section 2.3.

`Challenges/Model.lean` defines values, operations and charges.
In `Challenges/DeltaModularIP/Algorithms.lean`, `Program.Exec.loop` uses a computed
iteration count and `Program.Exec.whileLoop` charges each test, including the final
false test. Each run predicate bounds the word charge and register width of
the same oracle-free execution. Write s for the sum of the input dimensions
and w for the largest initial register width.

| Predicate | Word charge at most | Register width at most |
|---|---|---|
| `StrongRun` | (s + 2)^d | (s + w + 2)^e |
| `BitRun` | (s + w + 2)^d | (s + w + 2)^e |
| `OperationRun` in Theorem 1.3(i) | (s + W + B + 2)^d | (s + w + 2)^e |

In the `boxProblemsAlongTree` challenge, s = n + v + p counts n coordinates,
v tree vertices and p given equations or basis vectors. Only the word charge
uses the values of W and B. The register bound is (n + v + p + w + 2)^e.
`Value.width` counts registers only. An index i occupies i + 1 words, so the word
charge bounds the value of each computed index. W comes from the endpoints or
the supplied circuit bound, and Section 4.2 gives B ≤ (W + 1)^n. Thus the binary
length of each index is polynomial in the input length.

Appendix A supplies 0 and 1 as registers and as indices, even on empty inputs.
[`start x`](../Algorithms.lean) stores index 1 and register 1 alongside `x`.
Subtracting each unit from itself gives zero of the same type.

Lemma 4.2 encodes the data as `(1, [x])`. [`Interface.ListingRun`](../Shared/Preliminaries.lean)
charges for unpacking this one-entry vector into `start x` before row selection.
At connectivity zero there is one empty tuple, so the batch still costs one solve.

In `Challenges/DeltaModularIP/Optimization.lean`, `Box.problemInput` pairs
`Presentation.input` with `Box.boundMask` and `Box.input`. At each coordinate the
program can check the lower and upper mask bits before reading the finite
endpoints. An infinite bound carries no number.
