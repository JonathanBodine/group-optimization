# Lemma 3.3(b) — timed row selection

The second conjunct of [NearbyBitAssignments](../TrimodularChallenges/Nearby.lean)
is proved by [nearbyBitAssignments](../TrimodularIP/BitCode/NearbyContract.lean).
One program works for all budgets K. Its time parameter is the word
count plus the maximum register width of the input. The input comprises
the box with objective, the feasible query u in fraction arrays, the
rational vertex v, its basis B and the integral representative r padded
to the full row count. The program reconstructs the padded chart and
position costs. It returns the mask J. The proof supplies a modular
dependence on J, which need not be part of the output.

## Row selection inside the solver

The reusable subroutine in [Rows](../TrimodularIP/SupportCode/Rows.lean) is
`GroupOptimization.TrimodularIP.UnitBox.closeRowsCode`. Given a timed padded
chart, an integral representative and rational position costs, it supplies
a timed mask with the full `CloseRows` guarantee. The chart and character
must satisfy `Coordinates` and `ChartTest`. For a feasible query the costs
must agree with its chart readings on tight rows. Only those rows enter
the congruence and cost assumptions on r. Neither K, the modulus nor the
character is an input to row selection. [Composition](../TrimodularIP/BitCode/Composition.lean)
uses the mask directly in the enumeration.

## Algorithm and proof variation

We avoid a requirement that the LP oracle return vertices. Given padded
matrix A and representative r, maximize (rᵀA)y subject to |Aᵢy| ≤ xᵢ on
the allowed rows. The nonnegative rational vector x is obtained by taking
the maximum with zero. This leaves tight position costs unchanged, and the
zero rows make all other values irrelevant. The dual assigns signed row
weights a with aᵀA = rᵀA and cost ∑ᵢ |aᵢ| xᵢ. Masked-out rows are replaced
by zeros, keeping the same dimensions. The full LP has finite optimum
since r itself gives a representation. For any later mask a test succeeds
exactly when some real representation on it achieves at most that initial
optimum. This equivalence uses the Paper II primal and dual certificates,
including the unbounded case.

Scan rows once in order, deleting a row whenever the test still succeeds.
Feasibility is monotone in the set of allowed rows, so a rejected deletion
remains impossible. The last mask is inclusion-minimal among supports
attaining the optimum. On the tight rows its real representation defines
an integral functional on the TU image. The signed minimum theorem yields
an equivalent integral row with independent support, no larger cost and
support inside the last mask. Padding this row back proves equality of
the two masks by minimality. This also excludes loose indices even with
zero costs. The modular and distance claims now follow by
`CloseRows.of_independent`.

## Files and timing

- `Masked`, `Dual` and `Test` implement the LP and the certificate equivalence.
- `Minimal` and `Code` prove and implement the scan. Each row deletion test
  compares a masked LP with the same full-system optimum. The fold carries
  only a mask, so its time bound allows recomputing that optimum. The LP
  matrix has twice the original row count
  and the same column count, with coefficients in {0,1,−1} on the promised
  charts.
- `Tight` and `Transfer` transport evaluation and cost between the encodings.
- `Rows` handles the zero-row case without attempting to read a first row,
  and obtains the column count from that row otherwise.

The standalone program initializes the machine from a positive denominator
of u. The nonzero character test implies that the dimension is positive.
