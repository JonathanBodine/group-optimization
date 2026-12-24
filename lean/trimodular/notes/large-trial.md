# A stopping bound from the number of rows

Lemmas 3.4 and 3.5 admit a second sufficient condition for an exact trial.
It supplies a computable limit for the doubling schedule of Theorem 3.6.
Theorem 1.3 still matters for the polynomial running time.

## Price feasibility

Let D have d rows, and write x′ = Dz for the tight-position vector of the
query. Each entry of x′ lies in [0,1]. At T ≥ d, taking every price equal
to one gives a total cost of at most d. For each position ray r, the vector
Dr is nonzero, integral and nonnegative. Some entry is at least one, so
the unit prices cover r regardless of its charge. The same proof covers
d = 0, when there are no position rays.

[`prices_of_large_trial`](../TrimodularIP/Algorithm/PackingPrices.lean)
proves this directly from membership in the query region and the cardinality
inequality. It needs no weight bound or target exclusion. Consequently
the third answer of the inner search, which certifies infeasibility of the
price system, is impossible at T ≥ d. At T ≥ R the original argument still
applies. [`InnerAnswer`](../TrimodularChallenges/Prices.lean) records both
cases under the same universal quantifier over valid weight bounds.

## Transfer and recovery

There are at most m tight positions at *any* vertex of a box with m rows.
The injection forgets the proof of tightness and keeps the index, so repeated
rows and complemented orientations pose no problem.
[`trial_tight`](../TrimodularIP/Algorithm/OuterProbe.lean) transfers the
condition R ≤ T or m ≤ T to the corresponding tight-position condition.
This applies also after the denominator-two shift. The negative-answer
guarantee is unchanged at every trial.

Fixing and complementing use the same row index type throughout.
[`Fixing.exactTrial`](../TrimodularIP/Algorithm/FixAll.lean) thus preserves
the existence of a qualifying solution under the same disjunction.
[`trial_complete`](../TrimodularIP/Algorithm/Trial.lean) gives success of
the checked recovery trial, including an infeasibility answer when required.

## Two bounds for different purposes

For the mathematical schedule 2, 4, 8, …, the index
⌈log₂(max(2,m))⌉ suffices even if m is zero or one.
[`trial_at_row_bound` and `run_exists`](../TrimodularIP/Algorithm/Double.lean)
use this index. The existence of a weight bound instantiates the quantified
specification, but its numerical value does not enter that index. For any
valid R ≥ 2, `Runs.bounds` separately proves that the first success is by
⌈log₂ R⌉ and that every reached trial has T < 2R.

Using the row count as a fixed enumeration budget could give an exponent
depending on m. The time argument needs the actual reached values of T
to control the search, with unsuccessful trials followed by doubling and
successful trials followed by no further searches. The mathematical
stopping result alone supplies no machine time bound.
