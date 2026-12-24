# Lemma 3.3(a) with separate time and width bounds

[nearbyBitAssignments](../TrimodularIP/BitCode/NearbyContract.lean)
proves both parts of [the public statement](../TrimodularChallenges/Nearby.lean).
Part (a) fixes K ≥ 1 and assumes a feasible LP query meeting the threshold.
The input consists of the box with objective, the integral threshold,
the rational query and a row mask. The program returns a qualifying
integer point or an integral margin-one cut. The modulus and dependence
are promises. Part (b) [constructs the mask](support-code.md) from a
representative. Its own time parameter includes input width.

## Arithmetic time for arbitrary data

[`Nearby.Reference.timedStrong`](../TrimodularIP/BitCode/Strong.lean)
proves that at each fixed budget K, one program satisfies the original
`Reference.ok` specification on every admissible input in at most
(m + n + 2)ᵃ arithmetic steps. This bound holds whatever the size of the
box, objective, threshold or rational query. The register bound is
(m + n + input.width + 2)ᵉ, with zero external oracle calls. Both degrees
are fixed before the data. The proof does not require a shortness promise.

* [Preparation](../TrimodularIP/BitCode/ReferenceAct.lean) bounds the
  word count in m and n. Starting from the unaugmented input it recovers
  the modulus, computes the slacks and builds the empty exception mask.
* [Tabulation](../TrimodularIP/BitCode/TabulateAct.lean) reuses Paper II's
  `Seed.Euclidean.Runs.tab` to charge all children using a common body,
  the original time parameter and an index bounded by the cost of the count.
  [Child selection](../TrimodularIP/BitCode/CollectAct.lean) reuses the
  original exception masks and the proof that failure of all children
  excludes every point reachable with the remaining budget.
* [At a leaf](../TrimodularIP/BitCode/LeafAct.lean) the program checks
  the mask, uses the bounded face LP and compares the exact integral value
  with t. None of these operations needs the binary length of t as a
  time parameter. A final failure gives the original margin-one cut.

[`timedStrongShort`](../TrimodularIP/BitCode/Strong.lean) keeps this
dimension-only time estimate and bounds the width by a polynomial in
m, n and L(u) under the section's short-data convention. A binary
simulation must still account for the width of the numbers it handles.

## Alternative bound using the binary input size

[`Nearby.Reference.timedShort`](../TrimodularIP/BitCode/ShortQuery.lean)
uses the program from [`Nearby.Reference.timed`](../TrimodularIP/BitCode/Reference.lean).
For each fixed natural neighborhood budget K, one integer program works
for all shortness degrees d. For each d there are uniform exponents e
and f for time and register width. With

    L(u) = ∑ⱼ (1 + bitlength(|num(uⱼ)|) + bitlength(den(uⱼ)))
    N = m + n + L(u)

the same execution has time at most (N+2)ᵉ, register width at most
(N+2)ᶠ and zero external oracle calls. The rational query coordinates
are supplied as ordinary rational registers, so L uses their normalized
sizes in Paper II's model.

The additional hypothesis `ShortData d` bounds the maximum of the
width of the box with its objective and the width of the integral
threshold by (m+n+2)ᵈ. The dense matrix, vectors and masks have
polynomial word counts by their dimensions. The row set J is a mask.
Neither d, the prime modulus nor a modular dependence witness is an
input. The guarantee is exactly `Reference.ok`, a qualifying integer
point or a cut with entries in {−1,0,1} and margin at least one against
every qualifying integer point.

The internal reference type requires an admissible unit box and the
existence of the close-row data. It also covers queries outside the LP
relaxation and budgets K = 0. The shortness condition is a separate
uniform assumption. For example, let Q = [2], a = 0, w = 0, u = 0,
and J consist of the unique row. This row is independent over the
reals and dependent modulo two, and its distance from the nearest
bit is zero. The thresholds −2ᵇ have unbounded width for these fixed
dimensions and query. This shows why the shortness promise is separate.
The dimension-only arithmetic bound remains valid throughout this family.
[`Issues.Threshold.counterexample`](../TrimodularIP/Issues/Threshold.lean)
checks this example for all budgets and shortness degrees.
