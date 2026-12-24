# Lemma 3.1 with explicit rational LP input

The endpoint is [`Margin.Problem.displaySeparation`](../TrimodularIP/SearchCode/DisplaySeparation.lean)
in the namespace `GroupOptimization.TrimodularIP`. For every family
`F : Ω → Problem`, its only premise is `FractionOracle F`. One integer
program and two resource exponents work simultaneously for every member
of the family and every exact fraction presentation of its LP rows.

## Inputs and outputs

A [problem](../TrimodularIP/SearchCode/Problem.lean) specifies the
projection X of a rational LP Ax ≤ b onto the listed coordinates, X
contained in the unit cube, a subset S of X and a predicate for accepted
answers. There is no requirement that X or S be nonempty. The projection
list can repeat indices. Zero-dimensional projections and systems with
zero rows or zero columns are included.

The register tree for `displayInput` is

```text
((Seed.seed true, data), (n, (rows, coordinates)))
```

Here n is the LP variable count, given even with an empty row array.
The two array lengths are the number of inequalities and the projection
dimension. Each row represents (bᵢ, Aᵢ₁, …, Aᵢₙ) in Paper II's
`IP.Fractions` convention, with a signed integer numerator vector and a
positive integer denominator vector. The fractions may be unreduced.
[`Presentation.canonical`](../TrimodularIP/SearchCode/Display.lean)
shows that every rational LP has a presentation. The program reads
the supplied presentation directly. There is no need for a machine
instruction extracting denominators from arbitrary rational registers.

The [fraction oracle](../TrimodularIP/SearchCode/FractionSearch.lean)
receives the same units and enclosing data paired with the fraction
vectors of the rational query u. If it needs the original LP, the
enclosing data can include that LP. For every representation of every
rational u in X the oracle returns an accepted answer or a rational cut
a with entries in [−1,1] and aᵀ(w−u) ≥ 1/2 for all w in S. The search
returns a tagged accepted answer or the empty marker, permitted only
if S is empty. Neither S nor the acceptance predicate needs an encoding.

## Reduction and cost

[`Presentation.program`](../TrimodularIP/SearchCode/Display.lean)
uses `Certificates.clearProgram` on augmented rows. The identity
`Certificates.cleared` gives the same positive multiplier for every
coefficient and the right hand side of a row. Thus `row_iff` holds over
the reals and `points_eq` preserves X exactly. The original oracle is
valid unchanged, including its input, output and resource bounds.

[`fractionSeparation`](../TrimodularIP/SearchCode/FractionSeparation.lean)
first checks feasibility, then handles a zero-dimensional nonempty X
using its unique point. The remaining branch uses the fixed-margin walk.
`Binary.seq` charges this entire procedure on the computed integral display.
The final `Runs` bound uses the original fraction input's word count plus
maximum register width. Both running time and intermediate widths are
polynomial in that size.
