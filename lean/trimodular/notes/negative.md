# Negative gains and reduction to one sign

Import `TrimodularIP.Negative.OneSign`. The entry points are in
`GroupOptimization.TrimodularIP`, with the exact goals of
[TrimodularChallenges/Gains.lean](../TrimodularChallenges/Gains.lean).

| Paper | Lean declaration | Remaining inputs |
| --- | --- | --- |
| Theorem 9.1, `thm:negative` | [negativeGains](../TrimodularIP/Negative/Theorem.lean) | Theorem 5.1 and the marked version of Proposition 4.7(a) |
| Lemma 9.2, `lem:onesign` | [reductionToNonnegativeGains](../TrimodularIP/Negative/OneSign.lean) | The same inputs and the existence conclusion of Proposition 4.1 |
| Theorem 1.3 after §10 | [weightOfChargedCircuits_of_positive](../TrimodularIP/Negative/OneSign.lean) | The inputs above and `PositiveGains` |

The earlier results enter as explicit hypotheses. `IntegralDecompositions`
supplies the common bound for the instances of `IntegralWeightBound` needed
by dyadic rounding. `Representatives.ColoringSwitchMarks` enters through
color selection and rainbow coloring. `Representatives.RepresentativeFromSplit`
uses the unit-space formulation of the signed split at p = 3. No time bound
for computing the representative is used here. Lemma 5.4 is supplied by
`Sites.Clique.noFourMarkClique`. The three entry points above report only
`propext`, `Classical.choice`, and `Quot.sound` under `#print axioms`.
The combined entry points in [Applied](../TrimodularIP/Negative/Applied.lean) discharge the two representative inputs via `coloringSwitchMarks` and `representativeFromSplit`. Thus `negativeGains_of_integral` and `oneSign_of_integral` require just Theorem 5.1, while `mass_of_integral_positive` also takes `PositiveGains`.

## Proof of Theorem 9.1

[Chart](../TrimodularIP/Negative/Chart.lean) uses identity positions to
extend both the gain and the loss, with the gain integral on all positions.
The signed bound uses `signed_circuit_row`. Work inside the position subspace
with unused coordinates fixed to zero. [Counts](../TrimodularIP/Negative/Counts.lean)
obtains the nonnegative integral marking row by Farkas and an integral
sign-constrained minimum. The mark indices are pairs of a coordinate and
a copy number.

[Select](../TrimodularIP/Negative/Select.lean) applies §8.8 and the
manuscript's inequality for the selected count u, with ε = 10⁻²⁴
and η = 10⁻²⁰. [Prune](../TrimodularIP/Negative/Prune.lean) proves the
needed instance of deletion directly by integral box duality. For the sum x
of selected entries and the test form φ = s − 2u, take an optimal point z
in the symmetric box and an integral minimizing row P − Q. Then
2Qx = φz − φx ≤ ψ(x − z) ≤ 2ψx, since φ + ψ and ψ are nonnegative on the
cone. Remove entries paying positive Q. Each costs at least one unit.
On every survivor φ and Q vanish, so P vanishes too. Both nonnegative
rows vanish on the entire support, giving even height. This retains at
least 2/5 of the selected entries. [Extraction](../TrimodularIP/Negative/Extraction.lean)
transfers finite subsets of indices back to submultisets, including
repeated rays. The extraction constant is (2/5)/48 = 1/120. The theorem
then applies §8.9 with height two.

## Proof of Lemma 9.2

[Pack](../TrimodularIP/Negative/Pack.lean) and [Dual](../TrimodularIP/Negative/Dual.lean)
use one variable for each nonnegative primitive circuit. This is finite by
binarity. Zero-budget coordinates may remain. [Pure](../TrimodularIP/Negative/Pure.lean)
lifts these packings into the original chart, bounding the zero-Q face
in either orientation by B = 2 + max(B₊, B₋). Residue two is discarded only
when proving this bound.

In Step 1, [Rep](../TrimodularIP/Negative/Rep.lean) treats the two
orientations symmetrically. [Colors](../TrimodularIP/Negative/Colors.lean)
prices the pure face and uses rainbow coloring to give three nonnegative
rows U. For each color the cone satisfies P ≤ 4Q + 3U + 3·10⁷ c.
Every circuit whose P count is nonzero modulo three satisfies 3U + 1 ≤ P
for some color. Summing that deficit eliminates the need to fix the gain
or the P count. At least one of P and Q is nonzero modulo three on a
charged circuit. [Induction](../TrimodularIP/Negative/Induction.lean)
therefore uses six classes. The box-optimal row changes both counts by
the same amount on each circuit. A drop from a smaller count at most k
forces the new smaller count below k. This gives C₀ = 2B and
Cₖ = 6(4k Cₖ₋₁ + 3·10⁷ B) for k ≥ 1.

In Step 2, [Auxiliary](../TrimodularIP/Negative/Auxiliary.lean) rewards
charged circuits by 30 and neutral circuits by the absolute gain. Assigning
neutral circuits to the two signs gives the signed split.
[`auxiliary_optima`](../TrimodularIP/Negative/ChargedOptimum.lean) gives
the full primal equality, equal primal and dual values, and price 30 on
each circuit with positive weight. For charged mass M the exterior cost
is at most 30M.

[`representative_law`](../TrimodularIP/Negative/RepresentativeLaw.lean)
uses separation to construct a finite distribution on integral rows.
[`RepresentativeLaw.vertex` and `decomposition`](../TrimodularIP/Negative/RepresentativeLawVertex.lean)
identify the rows as vertices of the signed polyhedron and recover the
recession vector d. Coordinatewise, E|r| = |a| − |d| ≤ b.
[`RepresentativeLaw.half`](../TrimodularIP/Negative/Averaging.lean)
uses Markov's inequality to select one row retaining weight at least M/2
on circuits with absolute price at most 60.

In [Cover](../TrimodularIP/Negative/Cover.lean), `split_weight_by_law`
writes that row as P − Q. On each retained circuit the smaller count is
at most 30, so Step 1 gives M ≤ 2C₃₀. The alternative `split_weight`
uses integral box duality at the charged displacement and a scalar
Markov bound. The active proof of `cover` uses `split_weight_by_law`
and Proposition 4.1 to obtain a congruent row of cost at most 2340C₃₀
on the original budget. Its absolute values pay at least one on every
charged circuit. `Packing.price_cover` applies this price to the original
arbitrary index type, allowing zero weights and repeated rays.
