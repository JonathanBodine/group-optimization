module

public import Challenges.DeltaModularIP.Algorithms
public import Challenges.DeltaModularIP.Optimization

/-!
# Appendix A. Model of computation

`Program.Exec.whileLoop` charges each test, including the final false test, and each
execution of the body.

## Initial values

Appendix A supplies 0 and 1 as registers and as indices, even when all input arrays
are empty. `start x` stores index 1 and register 1 alongside `x`. Subtracting each
unit from itself gives zero of the same type.

Lemma 4.2 encodes the input as a register 1 paired with a one-entry vector `[x]`.
`Interface.ListingRun` charges `unpack` for reading the length, computing index zero,
retrieving `x` and forming `start x` before row selection. At connectivity zero
the batch contains the unique empty tuple, so the run charges one solve.

## Resource bounds

Let `s` be the sum of the input dimensions and `w` the largest initial register width.
Each predicate bounds the word charge and the maximum register length of one oracle-free
execution. The register bound is `(s + w + 2)^e` in all three cases. The word charge is
at most `(s + 2)^d` for `StrongRun` and `(s + w + 2)^d` for `BitRun`.

Theorem 1.3(i) uses `OperationRun` with a separate work parameter. It passes
`n + W + B + v + p` as the work parameter and `s = n + v + p` as the dimension sum.
Here n counts coordinates, v counts tree vertices and p counts equations or basis vectors.
The word charge is at most `(n + W + B + v + p + 2)^d`. Every register has encoding
length at most `(s + w + 2)^e`, even when W and B are exponential in the input length.
For these explicit inputs, `s + w` and the total encoding length bound each other polynomially.

`Value.width` counts registers only. An index i occupies i + 1 words, so the word charge
bounds the value of every computed index. Section 4.2 bounds B by `(W + 1)^n` by counting
integral points in a box. Since W comes from the endpoints or the supplied circuit bound,
the binary lengths of W, B and hence every index are polynomial in the input length.

## Box inputs

In `Optimization`, `Box.problemInput` pairs `Presentation.input` with `Box.boundMask` and
`Box.input`. At each coordinate the program can check the lower and upper mask bits
before reading the finite endpoints. An infinite bound carries no number.

Appendix A has no numbered results or displays.
-/
