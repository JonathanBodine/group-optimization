# TU kernels and computation

The mathematical developments below live in the namespace
`GroupOptimization.TrimodularIP.Toolkit`. They extend the
[representatives](representatives.md) and [sites](sites.md) results
on the same subspaces and circuits.

## Lemma 2.1

* [`any_basis`](../TrimodularIP/Toolkit/Basis.lean) takes an arbitrary
  coordinate restriction bijective on the space. The inverse matrix is
  TU with identity rows and primitive circuit columns.
  [`circuit_column`](../TrimodularIP/Toolkit/Basis.lean) gives the converse
  up to sign. The minor argument in
  [`integral_inverse`](../TrimodularIP/Toolkit/Minor.lean) uses a separating
  family of positions. Any vector with integral readings there is integral,
  as follows by extracting a coordinate basis within the family. Applying
  this to each right-hand side of a nonsingular minor gives an integer
  inverse. The weighted and signed minimizations are in
  [`tuIntegralRepresentations`](../TrimodularIP/Representatives/Integral.lean).
* [`equations` and `subspaces`](../TrimodularIP/Toolkit/Minor.lean) supply
  actual TU equations for the restricted and projected spaces, using the
  transpose of a coordinate matrix of the dual. As in §4, coordinate
  deletion retains the ambient index type with zeros on discarded sites.
  [`section_preserves`](../TrimodularIP/Toolkit/Section.lean) provides a
  linear right inverse zeroing any given coordinate basis of the projection
  kernel, preserving both integral points and circuits. The characterization
  `coord_iff` supplies the basis predicate from bijective coordinate restriction.
* For (c) and (d) see [`integralDecomposition` and `positiveGenerators`](../TrimodularIP/Representatives/Lattice.lean),
  Paper II's `Circuits.decomposition` and
  [`signedLifts`](../TrimodularIP/Representatives/Projection.lean).
* [`fundamental_components`](../TrimodularIP/Toolkit/Graph.lean) starts
  with any independent spanning set of columns. The edges are the incidences
  of a nonbasis column with the basis columns of its fundamental circuit.
  Connectivity is the equivalence closure of these incidences. It agrees
  with membership in a common circuit. The same file proves the TU and
  direct sum properties via cutting vectors down to unions of components.
  [`bothForms`, `splitForm` and `generatesForm`](../TrimodularIP/Representatives/Components.lean)
  now apply on each such connected component.

## Lemma 2.2

[`Sites.tu_mark_rounding`](../TrimodularIP/Sites/MarkRounding.lean)
already supplies both mathematical statements on arbitrary TU kernels.

## Timed versions of 2.1(c) and 2.2(b)

The standalone results are `timedDecomposition` and `timedSplit`. Each
supplies one `ICode` and one pair of exponents in Paper II's `Runs`
judgment. The time parameter is the sum of the two dimensions of the
supplied matrix. The width bound also accounts for the input width.
These bounds give polynomial binary cost in the manuscript's arithmetic
model. No circuit, splitting or projection oracle is supplied to either
program. Both work for empty rows and columns.

* [Box](../TrimodularIP/Toolkit/Box.lean),
  [BoxSolve](../TrimodularIP/Toolkit/BoxSolve.lean) and
  [BoxCode](../TrimodularIP/Toolkit/BoxCode.lean) implement a common
  operation. Given integer data, TU activities and a feasible rational box,
  `boxProgram` computes a maximizing integer point. The feasibility
  hypothesis is a proof obligation at each call. The input contains no
  feasible point. Paper II's certified LP solver finds a vertex of the
  stacked system, which includes the coordinate bounds.
* [Circuit](../TrimodularIP/Toolkit/Circuit.lean) minimizes support inside
  a conforming unit box with one specified coordinate fixed. A strict
  support reduction would improve the signed objective. Each step
  subtracts as much as possible of this normalized circuit. The induction
  in [Residual](../TrimodularIP/Toolkit/Residual.lean) shows that every
  nonzero step removes a position. In
  [Decomposition](../TrimodularIP/Toolkit/Decomposition.lean) the stored
  residual has fixed length and absolute entries bounded by the original
  integer input. Prefixes can be recomputed to produce each row and its
  coefficient.
* [Timed](../TrimodularIP/Toolkit/Timed.lean) takes the integer matrix
  and an array of rational numerators and positive denominators.
  [Decodes](../TrimodularIP/Toolkit/Rational.lean) specifies the answer.
  Rows are circuits with positive rational weights, or zero rows with
  weight zero for padding. The sum is the original rational vector.
  Clearing denominators uses their product, which is also used when
  returning the weights. A nonempty denominator array supplies the unit
  register. In dimension zero the empty arrays already encode the answer.
* [SplitMatrix](../TrimodularIP/Toolkit/SplitMatrix.lean) uses
  [the greedy coordinate inverse](../TrimodularIP/RepresentativeCode/Equations.lean)
  on the image of the rational kernel projector. Testing a linear identity
  on that basis tests it on the entire real kernel. The existence proof
  chooses a reference part to define the integral target. The machine
  computes the target directly by applying the test matrix to the
  indicator of the given set and dividing by the number of classes.
* [SplitStep](../TrimodularIP/Toolkit/SplitStep.lean) takes a largest
  feasible next part. This choice ensures the last part uses every
  remaining position, including any whose coordinate vanishes identically.
  The induction in [Split](../TrimodularIP/Toolkit/Split.lean) and
  the subprograms `splitProgram` and `splitAct` in
  [SplitMachine](../TrimodularIP/Toolkit/SplitMachine.lean) work for
  any positive class count supplied as a machine index. The stored state
  is a single residual bit mask.
* [SplitTimed](../TrimodularIP/Toolkit/SplitTimed.lean) specializes to
  two or three classes. The standalone input is the equation matrix,
  a bit mask for the marked set and a vector of rational ones of length
  equal to the class count. Its length gives the index and the positive
  denominator supplies the unit. The output is a vector of disjoint bit
  masks covering the original set, and each has exactly the required
  coordinate sum on all real kernel vectors.

## Application to Lemma 4.3(a)

[Initial](../TrimodularIP/Toolkit/Initial.lean) uses the internal projected
equations and the neutrality premise of `ColoringSetup` to construct the
input to `splitProgram`. Each nonnegative internal circuit has exactly p
positions, so the equal split gives exactly one position of each color.
`initialCodeFor` implements this using only the matrix, its column count,
the internal mask and p. `initialCode` is the specialization used by the
recorded-switch [program](representative-code.md).
