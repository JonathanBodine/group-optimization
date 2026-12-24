# Lift geometry and linkage

The Lean files use the namespace `GroupOptimization.TrimodularIP.Linkage` and the §5 definitions
in `GroupOptimization.TrimodularIP.Sites.Projection`. In particular, `LocalData` is (H1),
`Excludes` supplies (H2), and `IsLift`, `Marked`, `NoMulti` and `Universal` retain the
same site set as in §5. The paper source is [§6](../../manuscripts/trimodular-ip/sections/linkage.tex)
and [Appendix C](../../manuscripts/trimodular-ip/sections/appendix.tex).

| Paper | Lean | Scope |
| --- | --- | --- |
| Joint columns | [`Joint.basis`, `Joint.inverse`, `Joint.minor`](../TrimodularIP/Linkage/Joint.lean) | Extension of separating position rows to a basis, simultaneous inverse columns and every square minor on the columns. Columns have been oriented with positive pivots. |
| Lemma 6.1 and Appendix C.1 | [`borderedMinors`](../TrimodularIP/Linkage/Border.lean) | Integral direction, all subset bounds, exclusive positions, both joint-column cases, and the dimension-one claim in the nonvertex case. |
| Lemma 6.2 | [`markedTriple`](../TrimodularIP/Linkage/Multi.lean) | Every ray meeting at least two sites contains a marked triple. |
| Lemma 6.3(a) | [`disjoint_on_face`, `disjoint_lift`](../TrimodularIP/Linkage/Avoid.lean) | Disjointness on minimizing unit faces and on the whole unit fiber. |
| Lemma 6.3(b) | [`Prism.edge`, `Prism.twoFace`](../TrimodularIP/Linkage/Faces.lean) | A slice can include additional equations defining a minimizing face. The split hypothesis asks for each point to be an avoiding point plus a recession vector. A cost exposing the initial vertex or segment is strictly positive on nonzero recession vectors. The enlarged face has an explicit exposing function and independent directions. |
| Claim 6.A | [`freeValue`](../TrimodularIP/Linkage/Dominant.lean) | Both extrema over arbitrary nonnegative site vectors and equality of their values. |
| Claim 6.B | [`fiveUniversalHits`](../TrimodularIP/Linkage/PublicFree.lean) | Among sites universally hit by one centered row, five cannot have all triples marked. On four, three marked triples force the fourth. |
| Lemma 6.4 | [`masks`, `masks_min`](../TrimodularIP/Linkage/Masks.lean) | Coincidence of masks, exact unit minimum and decreasing incident directions for any two positive sites. Reorder the summands to test each occurrence. |
| Claim 6.C | [`gap`, `gap_three`](../TrimodularIP/Linkage/Gap.lean), [`gap_selection`](../TrimodularIP/Linkage/MarkedCost.lean) | A single ray beats every lift sum by at least one. Selection restrictions and the equal-unit-minimum specialization are separate conclusions. |
| Lemma 6.5 | [`triple_forward`, `triple_converse`](../TrimodularIP/Linkage/Triple.lean), [`spans_single`, `spans_diff`](../TrimodularIP/Linkage/Three.lean) | A common universal hit covers every completion of the pair, with the specified row in the single and difference cases. The converse permits position certificates. |
| Lemma 6.6 and Appendix C.2 | [`adjacent_a`](../TrimodularIP/Linkage/AdjacentA.lean), [`adjacent_b`](../TrimodularIP/Linkage/AdjacentB.lean) | Exclusion of all certificates when the three summands are free. The simultaneous selection on three sites yields an incident recession ray and two opposite hit patterns. [`Crossing.edge`](../TrimodularIP/Linkage/Crossing.lean) supplies its exposing cost and primitive ray. |
| Lemma 6.7 | [`match_ray`, `match_crossing`](../TrimodularIP/Linkage/Match.lean), [`Crossing.forced`](../TrimodularIP/Linkage/Forced.lean) | An unlinked pair certified by a difference gives a matching recession ray. Opposite unit signs produce a crossing and every crossing rules out single-row certificates and forces matches. |
| Lemma 6.8 and Appendix C.3 | [`same_difference`](../TrimodularIP/Linkage/Same.lean) | Unit minima on and off the set and no marked triple containing a pair in it. The ambient set may be any subset of sites in which no further site can be added to the cover. |
| Lemma 6.9 | [`two_covers`, `crossing_bound`](../TrimodularIP/Linkage/Two.lean) | Both cases on arbitrary subsets, with an unlinked pair in each cover. On the full set under (H3) either type of crossing implies weight at most two. |
| Lemma 6.10 | [`large`](../TrimodularIP/Linkage/LargeCover.lean) | Any unit cover containing a distinct unlinked pair, when the global weight exceeds two. The cardinal bound is `largeBound`, the natural ceiling of `thinBound 702 (1/4)`. |

## Paths and linkage

[CostEndpoint](../TrimodularIP/Linkage/CostEndpoint.lean) refines a prescribed
simultaneous selection to a generic cost that breaks every lift tie, remains
positive on nonzero recession vectors and preserves strict comparisons of
the original cost. [`orderedPath`](../TrimodularIP/Linkage/ComparisonCone.lean)
keeps these comparisons along both segments. [LiftPath](../TrimodularIP/Linkage/LiftPath.lean)
partitions each segment into finitely many intervals of constant selections.
At a simple tie, [`SimpleTies.edge` and `same_step`](../TrimodularIP/Linkage/TieCrossing.lean)
identify the entire minimizing segment and the common oriented displacement
of all changing lifts. Binarity gives the unit step.

Lemma 6.5 uses [`Synchronized.constantByPath`](../TrimodularIP/Linkage/SyncPath.lean)
in [Sync](../TrimodularIP/Linkage/Sync.lean). If the common reading changed,
every selected lift would move. They would all gain the same position,
contradicting the absence of a shared position in the next selection.
[`Synchronized.constant`](../TrimodularIP/Linkage/Lex.lean) gives a separate
proof by successive position refinements.

[Claim 6.D](../TrimodularIP/Linkage/ShiftContract.lean) transports physical
slacks, the target lattice, the projection and hit sets via an origin map.
It preserves the specified fiber images and minima. Individual lifts may
change, as the [chart example](../TrimodularIP/Issues/Chart.lean) illustrates.
[Lemma 6.11](../TrimodularIP/Linkage/FiniteContract.lean) uses
`Obstruction.finite` under (H1) and (H2) alone. In contrast,
[`Obstruction.linked`](../TrimodularIP/Obstruction/Linked.lean) uses global
minimality and weight above `linkageBound`. This uniform threshold implies
[Theorem 6.12](../TrimodularIP/Obstruction/LinkageContract.lean).

## Proof details

* Lemma 6.1 uses only deletion optimality. Genericity means the objective cannot
  vanish identically on a nonzero subspace defined by a set of zero positions.
  [`makeGeneric`](../TrimodularIP/Linkage/Generic.lean) proves the needed finite perturbation.
  [`Edge.exchange`](../TrimodularIP/Linkage/Frame.lean) uses exclusive rows as pivots.
  Thus each bordered expression is an evaluation on one normalized column.
  [`positiveBasis`](../TrimodularIP/Linkage/PositiveBasis.lean) applies LP duality
  and independent support reduction on the deletion cone.
* In Lemma 6.3(a), a negative displacement coordinate makes the next point on
  the unit fiber itself a pivot column. This would give another minimizing lift.
  A shared positive coordinate instead makes the difference a pivot column,
  contradicting the centered bound.
* For the free fiber minimum, the proof uses nonnegativity of the centered
  row on the recession cone. The sentence in the manuscript asserting that
  the adjusted row vanishes there is unnecessary. The two possible site
  coefficients follow by isolating one site outside an independent dual
  support and using the signed circuit row bound.
* [`continuation`](../TrimodularIP/Linkage/Continuation.lean) takes the infimum
  of successful generic perturbation parameters. Nearby selections still
  minimize at the limit parameter, and the slope bound gives a strict
  improvement there. Integrality on the kernel upgrades a strict ray gap
  to a unit gap.
* [`Turn.neighbor`](../TrimodularIP/Linkage/Neighbor.lean) projects along the
  first direction, takes a descending ray, then adjusts it to the first
  binding position. For Lemma 6.6(a), minimizing the second cost on the
  first minimizing face does not directly give unit minima on the full
  fibers. [`Jump.block`](../TrimodularIP/Linkage/Block.lean) first proves
  these minima with the two-column bound, then uses Lemma 6.4.

* [`Crossing.of_minimum_edge`](../TrimodularIP/Linkage/EdgeTurn.lean)
  starts from the geometrically exposed edge in Lemmas 6.7 and 6.9.
  [`crossing_iff`](../TrimodularIP/Linkage/PublicCross.lean) also recovers
  the geometric description from the internal crossing conditions.
* [`match_exclusion`](../TrimodularIP/Linkage/NoMatch.lean) adjoins the
  contracted ray to each projected pivot and applies the two-row minor
  bound. At a marked triple the exposing descent and exchanged pivot then
  contradict this bound.
* [`shifted_no`](../TrimodularIP/Linkage/ShiftNo.lean) transfers the lower
  bound of three on the triple fiber instead of transporting a decomposition
  into lifts. A marked ray in the second chart would have value at most two.
  [`shifted_lift`](../TrimodularIP/Linkage/ShiftLift.lean) uses the incident
  direction at a universal hit to prove extremality at the new vertex.

* [`Catalog.free`](../TrimodularIP/Linkage/Aggregate.lean) adds a penalty
  on positions unused by lifts. This vanishes on every relevant lift and
  makes the objective nonnegative on the recession cone.
  [`Catalog.minimize`](../TrimodularIP/Linkage/Trace.lean) tests improving
  directions on a single unit fiber. These directions preserve the
  penalty because they conform on the active positions to a change
  between lifts. [`Catalog.joint_trace`](../TrimodularIP/Linkage/JointTrace.lean)
  gives the simultaneous readings and the joint determinant bound.
* [`vertex_budget_bound`](../TrimodularIP/Linkage/Occurrence.lean) transports
  an individual slack and the remaining nonnegative slack sum separately.
  [`LargeCover.triple_free`](../TrimodularIP/Linkage/Upper.lean) removes
  three occurrences one at a time. Each is free, or a shift by one or
  two thirds gives a slack of at least two thirds at another vertex.
  A free summand universally hitting a positive site is ruled out by
  `Obstruction.weak` from Lemma 6.4.
