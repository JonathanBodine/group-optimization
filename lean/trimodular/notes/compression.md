# Weight reduction in §2.1 and Proposition 2.3

The results distinguish the magnitude estimate from the cost of
finding a suitable vector. All preserve the sign of the scalar product
on integer tests of ℓ₁ norm strictly below the cutoff, including ties.

## Arbitrary rational weights and positive integer cutoff N

* [Short.rational_witness](../TrimodularIP/Compression/RationalWitness.lean)
  gives the exact bound ‖u‖∞ ≤ 2^(4n³) N^(n(n+2)) quoted in §2.1.
  [WeightCap](../TrimodularIP/Compression/WeightCap.lean) compares the
  finite-test estimate n·n!·(N+1)^n with this bound. The construction in
  [Compress](../TrimodularIP/Reduction/Compress.lean) can require
  exponentially many tests and carries no efficiency guarantee.
* [PriceReduction.timedBinaryCompression](../TrimodularIP/Compression/BinaryPrice.lean)
  gives one program for all dimensions, including zero. It accepts a
  numerator and positive denominator for each price and the binary digits
  of N. [BinaryCutoff](../TrimodularIP/Compression/BinaryCutoff.lean)
  uses the length of that word to compute the dialogue budget. Arithmetic
  time and the bit length of each output magnitude are polynomial in
  n + N.size. Intermediate widths may also depend polynomially on input
  width.
* [`PriceReduction.timedExplicitCompression`](../TrimodularIP/Compression/ExplicitMagnitude.lean)
  gives an explicit bound for this same program. Each magnitude is
  strictly below 2^(4n³ + 15n² + 15n) N^(n(n+2)). Expanding
  `radixWidth n N * n` yields 4n³ + 14n² + 13n + N.size · n(n+2)
  bits. Since 2^N.size ≤ 2N, this has the cited exponent of N with
  15n² + 15n extra bits in the dimension term. The smaller numerical
  bound above is proved only for the finite-test construction.

## Fixed cutoff in the reduction and standalone solver

[Timed](../TrimodularIP/Compression/Timed.lean) proves
`GroupOptimization.TrimodularIP.timedCompression`. The input price is
integral and n is positive. Both [the active reduction](../TrimodularIP/SingleCall/Active.lean)
and [unit-box recovery](../TrimodularIP/RecoveryCode/Decision.lean)
use this program at cutoff 12n², with n local to each call. Recovery
compresses the [prices in basis coordinates](../TrimodularIP/RecoveryCode/Weights.lean).
Arithmetic time and output magnitude
bit length are polynomial in n alone. In `Preserves` the comparison
is nonnegativity. Applying it also to the negated test gives both
strict signs and equality.

## Source and proof variation

The manuscript cites Frank and Tardos. This implementation imports
the sign-only comparison program from the OpenAI linear programming
library already pinned in Paper II. It uses its certified size estimate
`radixWidth n M * n` in bits at cutoff M. All timed versions use
this estimate and the same sign dialogue.

The library modules below are in the release's
`OAI/Optimization/LinearProgramming` tree. They enter through imports.
No new external program, oracle or run certificate is assumed.

| Role | Imported declaration |
| --- | --- |
| Sign preservation and number of queries | `Lattice/LLLRounding.lean`, `lllRoundingProgram_correct` |
| Verified finite dialogue | `Lattice/BitRoundSession.lean`, `Driver.rounding_session_on_history` |
| Physical transition code | `Compression/InnerRoundRows.lean`, `Round.dispatchP`, and `Lattice/BitRoundingMachine.lean`, `Driver.actualKernelCode` |
| Cost including all transferred bits | `OracleSpec/WordDialogueDeployment.lean`, `WordDialogue.machine_computes` |

## Running it on the Paper II machine

1. [Wire](../TrimodularIP/Compression/Wire.lean) attaches the library's
   row serializer to the driver. [Input](../TrimodularIP/Compression/Input.lean)
   constructs the framed unary dimension and binary cutoff.
   [Allowance](../TrimodularIP/Compression/Allowance.lean) evaluates the
   two fixed clock polynomials from indices. Only the dimension and
   cutoff affect the clock.
2. [Simulation](../TrimodularIP/Compression/Simulation.lean) simulates
   the finite bit program. Each stack is an explicit vector of bits.
   The transition table is finite, so a chain of branches can select
   an instruction. A halted machine is stationary. The charged bit
   time bounds the number of instructions and the space occupied by
   every stack. The externally visible transcript can be omitted
   because the comparison service is independent of the past.
3. [Decode](../TrimodularIP/Compression/Decode.lean) reads every field
   of a signed row, one bit at a time. The proof bounds register width
   even on incomplete packets. [Parse](../TrimodularIP/Compression/Parse.lean)
   proves the round trip for a correctly framed row.
4. [Service](../TrimodularIP/Compression/Service.lean) takes an exact
   scalar product with the original price and supplies the two bits
   encoding the sign. All reached packets have the specified format.
   [Dialogue](../TrimodularIP/Compression/Dialogue.lean) combines the
   trace, size and sign proofs. The caller supplies the two units
   already initialized in the reduction. The resulting code is an
   ordinary Paper II `ICode` program on the silent oracle.
