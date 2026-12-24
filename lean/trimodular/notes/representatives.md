# Representatives and TU kernels

Unqualified names in this note are under `GroupOptimization.TrimodularIP.Representatives`,
except for `GroupOptimization.TrimodularIP.finiteLPDuality`. The source is
[`representatives.tex`](../../manuscripts/trimodular-ip/sections/representatives.tex)
and [Appendices A and B](../../manuscripts/trimodular-ip/sections/appendix.tex).
An existence proof over a field does not establish the running time of an algorithm.

## Proved interfaces

| Paper | Lean | Scope |
| --- | --- | --- |
| §4, box duality | [`boxDuality`](../TrimodularIP/Representatives/Box.lean) | Attainment of both extrema and equality of the extremal values, including zero weights. |
| §4.1, primal and dual split | [`signedSplitLP`](../TrimodularIP/Representatives/Split.lean) | Both support signs, the lower bound on prices and the exterior budget. |
| Lemma 2.1(a), row representations | [`tuIntegralRepresentations`, `integralBoxDuality`](../TrimodularIP/Representatives/Integral.lean) | Independent integral minimizers with and without prescribed signs. The first theorem uses an actual TU equation matrix. |
| Lemma 2.1(b), projection and restriction | [`unit_project`, `unit_inside`, `latticeLift`](../TrimodularIP/Representatives/Projection.lean) | Closure of the rationality and ternary-circuit conditions, and individual lattice lifts. |
| Lemma 2.1(c), existence and the lattice | [`integralDecomposition`, `positiveGenerators`](../TrimodularIP/Representatives/Lattice.lean) | Positive integral coefficients in the companion decomposition and equality of the generated subgroup with the supported lattice. |
| Lemma 2.1(d) | [`signedLifts`](../TrimodularIP/Representatives/Projection.lean) | Both sign choices for every circuit of the projection away from a nonnegative support, for an actual TU equation matrix. |
| Lemma 2.1(e), common-circuit components | [`connectedPiece`, `hide_components`, `bothForms`, `splitForm`, `generatesForm`](../TrimodularIP/Representatives/Components.lean) | Transitivity, the direct sum property, and the splitting and generation claims for a connected kernel. [`Toolkit.fundamental_components`](../TrimodularIP/Toolkit/Graph.lean) identifies these components with the fundamental graph for a chosen column basis. |
| Theorem 1.2, zero price | [`zeroPriceRepresentative`](../TrimodularIP/Representatives/Descent.lean) | A representative of cost zero valid on all lattice points. |
| Lemma 4.2 | [`descendingToExteriorProjection`](../TrimodularIP/Representatives/Exterior.lean) | Vanishing on the integral kernel of the projection, a descended character represented by an integral row, and cover threshold 18. |
| Lemma 4.4, Appendix B.1 | [`squareRestrictionByMinor`](../TrimodularIP/Representatives/K4Complete.lean) | The three-dimensional restriction, linear parametrization and six row types, via an opposite-edge minor and the rank-three Heller bound. |
| Lemma 4.5, Appendix B.2 | [`unambiguousSignRatio`](../TrimodularIP/Representatives/Cancellation.lean) | Equality of the products on every pair of signed circuits seeing both forms in a balanced set. Uses the numerical conclusions of Lemma 4.3 on a working component. |
| Lemma 4.3(a,b) | [`ColoringSetup.exists_valid`](../TrimodularIP/Representatives/Coloring.lean), [`colorForms`](../TrimodularIP/Representatives/ColorForms.lean) | Existence of a valid coloring, integral descent, congruence, total and circuit bounds. |
| Lemma 4.3(c) | [`Labels.descend`](../TrimodularIP/Representatives/Exchanges.lean), [`Labels.graphUnit`](../TrimodularIP/Representatives/ExchangeLift.lean), [`Labels.marks_two`, `Labels.marks_three`, `Labels.control`](../TrimodularIP/Representatives/Numerical.lean), [`Labels.switch`, `ExchangeForms.switch`](../TrimodularIP/Representatives/Switch.lean) | Integral exchange rows, unit graph and mark bounds for every appended circuit, consistency inputs on ordinary restrictions, and effects of simultaneous component switches. |
| Lemma 4.6 | [`consistentSigns`](../TrimodularIP/Representatives/Consistency.lean) | Simultaneous sign assignment for all cheap two-mark circuits over all working components. |
| Proposition 4.7 | [`ColoringProblem.finish`, `ColoringProblem.switches`](../TrimodularIP/Representatives/RankSwitch.lean), [`ColoringProblem.box`](../TrimodularIP/Representatives/SwitchBound.lean) | Existence, dimension bound on the number of simultaneous recolorings, and price bound on the symmetric box for every resulting color. |
| Proposition 4.1, intermediate reductions | [`ColoringSetup.reduce`](../TrimodularIP/Representatives/Trivial.lean), [`Expansion.setup`](../TrimodularIP/Representatives/Expansion.lean) | Dropping trivial components and verifying (C1)–(C2) from signed copies, an exterior row, and a positive internal witness. |
| Proposition 4.7, repeated marked positions | [`coloringSwitchMarks`](../TrimodularIP/Representatives/Marked.lean) | Simultaneous rainbow coloring for all cheap nonnegative integral vectors, with repeated occurrences allowed. |
| Proposition 4.1, pulling back | [`Expansion.projectedBox`, `Expansion.boundBox`](../TrimodularIP/Representatives/Pull.lean) | A congruent integral row with a bound on the entire projected box and its consequence for the original box. |
| Theorem 1.2 from Proposition 4.1 | [`congruenceRepresentative`](../TrimodularIP/Representatives/FromSplit.lean) | All lattice points and the cost bound, assuming `RepresentativeFromSplit`. |
| Proposition 4.1 and Theorem 1.2 | [`representativeFromSplit`, `representingCongruence`](../TrimodularIP/Representatives/Representative.lean) | Full existence, congruence on every integral point of the kernel and the bound with constant 1170, including the zero-price case. |

The space `project V S` deletes the coordinates in `S` by padding them with zero.
The space `inside V S` consists of vectors of `V` supported on `S`. Both retain
the original finite index type. `UnitSpace` combines rationality in the sense of
Paper II (`Circuits.Stable`) and the bound `|q i| ≤ 1` on primitive circuits.
[`Sites.UnitSpace.of_null`](../TrimodularIP/Sites/Matrix.lean) proves these
conditions for a TU equation matrix.

## Proof differences

* [`finiteLPDuality`](../TrimodularIP/Representatives/Duality.lean) derives
  strong duality and complementary slackness from the version of Fourier–Motzkin
  projection in the companion release. The elimination proof supplies the
  mathematical certificates. It makes no efficiency claim.
* The LP split works for all prices, including the zero-price case treated
  separately before the LP in the manuscript. Its proof uses no division by the
  total price.
* For Lemma 2.1(a), [`reduceSupport`](../TrimodularIP/Representatives/Independent.lean)
  moves to a boundary within the prescribed orthant using Paper II's
  `Circuits.boundary`. Cost does not increase. Each independent support
  admits at most one representing row, so a minimum exists among finitely
  many such rows. The paper selects a vertex of a signed LP directly.
* For Lemma 2.1(d), adding a large multiple of the support witness makes a
  lift nonnegative on the deleted positions. We take a conforming circuit
  summand visible in the projection, using Paper II's `Circuits.decomposition`.
  Projected support minimality and primitivity give precisely the original
  projected circuit. The paper instead uses induction through coordinate sections.
* For character descent, `characterDescent` divides the charge row by the
  modulus on the hidden lattice, uses an integral representative there, and
  subtracts its multiple from the original row. The remaining row vanishes
  on the real kernel and can be supported on visible positions by box duality.
  This avoids choosing an integral section explicitly.
* Lemma 4.2 uses the paper's two successive projections with a common
  price lemma. The gain on projected circuits stays bounded by three after
  the first projection, because the two signs of a lift bracket its value.
  The first projection loses at most six units, leaving a cover of price 24.
  The second projection uses the opposite row and loses at most six again.
* Lemma 4.4 constructs the required \(K_4\) minor by coordinate pivots,
  avoiding the general inseparability theorem of Keijsper, Pendavingh
  and Schrijver. The proof then follows Appendix B.1 through Heller's bound.
  Choose a pair with a minimal union of supports, oriented to have values
  \((1,1)\) and \((1,-1)\) at \(a,b\). Restrict to their union. Complete
  \(a\) to a coordinate basis with zero positions of the first circuit \(q\).
  Every other inverse column meets a position present only in \(q\). Orient
  it to agree with \(q\) at such a position. Pivoting there shows that its
  \(b\)-entry is one, since a zero would give a smaller pair. The same
  pivot and the unit circuit bound force its entries on the support of
  \(q\) to be zero or the entry of \(q\).

  No position exclusive to \(q\) meets all those columns, since otherwise
  it would be a signed copy of \(b\) on the whole restriction. Take an
  exclusive position meeting a largest set of columns, a column it misses,
  and an exclusive position met by that column. The two sets are
  incomparable. Take columns \(u,v\) distinguishing the two positions.
  The double pivot \(q-u-v\) has sign pair \((1,-1)\) and vanishes at
  the two chosen positions. Any other basis position would be absent
  from both \(q\) and \(q-u-v\), contradicting minimality. Thus three
  columns span the restriction. The parametrization
  \(a q+(c+b)u-(c+a)v\) gives the four required corner rows.

  [`ReducedPair.Cross.corners`, `oppositeEdgeMinorOfUnit`](../TrimodularIP/Representatives/K4Minor.lean)
  use just these corners and the two distinguished rows. After deleting
  outside the restriction, the unselected positions are independent
  because a vector supported there has all three parameters zero.
  Contract them to obtain the six-edge kernel with \(a,b\) opposite
  (`k4_incidence`). [`k4Lift`](../TrimodularIP/Representatives/K4Lift.lean)
  inverts the signed projection linearly. [`signedK4_tu`, `signedK4_corners`](../TrimodularIP/Representatives/K4Coordinates.lean)
  separately verify the alternate sign conventions of Appendix B.1.

  [`squareOfMinor`](../TrimodularIP/Representatives/K4Complete.lean)
  separates the six rows up to sign by evaluating at \((1,2,4)\).
  [`six_complete`](../TrimodularIP/Representatives/SixRows.lean) passes to
  TU coordinates and applies [`heller_three`](../TrimodularIP/Representatives/Heller.lean).
  Equal nonempty supports force agreement up to sign by the two-row
  minors. All three two-element supports together with the full support
  would force a determinant of absolute value two. This leaves at most
  six nonzero types up to sign, so every remaining row is zero or a
  signed copy. Both `oppositeSignRestriction` and `ordinaryRestriction`
  use this proof. The alternate [`oppositeSignRatios`](../TrimodularIP/Representatives/K4.lean)
  excludes further types directly by the unit bound on the double pivot.
* For Lemma 2.1(e), [`splitMeeting`](../TrimodularIP/Representatives/Splitting.lean)
  projects away a circuit in an additive subgroup, takes a circuit outside
  the projected subgroup, and lifts it. The construction applies both to
  kernels of linear forms and to congruences. Applied to a coordinate
  kernel, it proves transitivity of the common-circuit relation directly.
* For Lemma 4.5, [`squareValue`](../TrimodularIP/Representatives/SquareValues.lean)
  uses the three base circuits and the vertical appended circuit of the
  manuscript. [`chargedProjection`](../TrimodularIP/Representatives/Splitting.lean)
  replaces the section and generation argument in Step 2. A charged
  projected circuit meets a projected circuit having no zero extension,
  obtained by following an original circuit into a hidden coordinate.
  If the second is neutral, split it into two charged circuits. One
  still has no zero extension. This directly yields the one charged
  circuit required for the contradiction.

  In [`Fiber.affine`](../TrimodularIP/Representatives/CornerShifts.lean),
  the shifts are measured from an arbitrary integer lift. The four
  triples of corner equations give the same affine identity without
  first translating the two exchange values to zero. The last two axis
  systems use the sharper bound of two for the absolute third-color
  value on charged circuits. Their difference is a multiple of six,
  forcing equal heights and hence a zero extension.

* For Lemma 4.3(b), subtract positive internal circuits to clear the
  chosen color before taking a conformal lift. For (c), component names
  are positions, with unused names giving zero forms on the space.
  A path in the bipartite graph gives an integer transfer between its
  endpoints, with unrestricted third-color coordinates. After clearing
  all but one chosen position per component, a conformal circuit through
  a visible position cannot introduce a new mark. Primitivity fixes its
  scale. This proves both the unit graph and the two extremal lifts.
* For Lemma 4.6, a positive circuit on the union of the blocks is bounded
  by their sum. Positive generation proves balance without doubling the
  price. On a shortest contradictory walk in a balanced union, ordinary
  witnesses belong to distinct components.
  [`balancedSignsByMinor`](../TrimodularIP/Representatives/CycleWalk.lean)
  uses [`Apart.inverseColumns`, `apartColumns`](../TrimodularIP/Representatives/ApartColumns.lean)
  to realize them simultaneously as inverse columns and bound the
  exchange minor by one in absolute value.
  [`SignedCycle.columnProducts`, `SignedCycle.determinantTwo`](../TrimodularIP/Representatives/SignedCycle.lean)
  clarify the [column sign convention](../../manuscripts/trimodular-ip/sections/representatives.tex#L446).
  An edge sign is the negative of the product of its two nonzero entries.
  On a negative cycle of length \(s\), the column products multiply to
  \((-1)^{s+1}\), and at least one column product is \(+1\).
  The diagonal and cyclic shift are the only contributing permutations.
  Their determinant terms agree, giving absolute value two even for
  parallel edges. The alternate [`balancedSigns`](../TrimodularIP/Representatives/BalancedSigns.lean)
  uses [`evenGraph`](../TrimodularIP/Representatives/EvenGraph.lean) to
  round a half row on the appended graph restricted to those witnesses.

  [`distant_indices`](../TrimodularIP/Representatives/Distant.lean) chooses
  a least remaining occurrence and excludes its next three indices plus
  the final four to handle wrap-around. Each selection excludes at most
  32 blocks. For the four separated blocks, [`manyMarks`](../TrimodularIP/Representatives/BlockPivot.lean)
  projects away their union and changes a charged lift one block at a
  time. Keeping one zero per block certifies a circuit at each step.
* For Proposition 4.7 the proof keeps all currently corrected cheap
  circuits, whose span increases strictly. It obtains the box bound on
  every color by applying two cone inequalities to the sum and difference
  of the center and the test vector. This argument does not implement
  an efficient search for an uncorrected circuit.
* For repeated marks, original coordinates and extra copies coexist.
  A nonnegative row representing the price vanishes on the positive
  internal support. The circuit lift and positive generation then
  suffice for the full cheap-vector statement.
* The box estimate holds for every point of the projected space that
  lies in the retained box. Its lift may exceed the original box bounds
  on deleted coordinates. [`Expansion.projectedRepresentative`](../TrimodularIP/Representatives/Representative.lean)
  applies integral box duality on that projection and extends the
  resulting row by zero on the omitted coordinates. Hiding those same
  coordinates in a point of the original box also gives the earlier
  corollary `Expansion.boundBox`.

## Machine programs

The separate [representative program proofs](representative-code.md)
give the computed coloring, its switch count and box guarantee, and
the timed integral representatives with or without a supplied split.
The algorithmic proof searches for an offending circuit in two
computed conformal decompositions at a box optimum.
