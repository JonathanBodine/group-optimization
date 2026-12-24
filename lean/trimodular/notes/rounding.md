# Rounding and batching

References use the source labels in `manuscripts/trimodular-ip/sections/rounding.tex`.
All declarations below are in `GroupOptimization.TrimodularIP`.

| Paper | Lean declaration | File |
| --- | --- | --- |
| Lemma 8.1, `lem:random-round` | `sixfoldRandomRounding` | [Sixfold.lean](../TrimodularIP/Rounding/Sixfold.lean) |
| Lemma 8.2, `lem:round` | `realPackingBound` | [RealPacking.lean](../TrimodularIP/Rounding/RealPacking.lean) |
| Lemma 8.3, `lem:delete` | `finiteFormPositionDeletion` | [Deletion.lean](../TrimodularIP/Rounding/Deletion.lean) |
| Lemma 8.4, `lem:rainbow` | `rainbowColoring` | [Rainbow.lean](../TrimodularIP/Rounding/Rainbow.lean) |
| Lemma 8.5, `lem:neighbors` | `noTripleOfNeighbors` | [Neighbors.lean](../TrimodularIP/Rounding/Neighbors.lean) |
| Corollary 8.6, `cor:neighbors` | `bipartiteNeighborhoods` | [Bipartite.lean](../TrimodularIP/Rounding/Bipartite.lean) |
| Lemma 8.7, `lem:count` | `independentSetViaDegree` | [ByDegree.lean](../TrimodularIP/Rounding/ByDegree.lean) |
| Lemma 8.8, `lem:color-select` | `colorClassSelection` | [Selection.lean](../TrimodularIP/Rounding/Selection.lean) |
| Lemma 8.9, `lem:dyadic` | `dyadicBatchedRounding` | [Dyadic.lean](../TrimodularIP/Rounding/Dyadic.lean) |

## Dependencies across sections

The table lists intermediate results. The statements under the manuscript
hypotheses are in [Public.lean](../TrimodularIP/Rounding/Public.lean)
for 8.1–8.3, [MarksContract.lean](../TrimodularIP/Rounding/MarksContract.lean)
for 8.4–8.8 and [BatchContract.lean](../TrimodularIP/Rounding/BatchContract.lean)
for 8.9. Three earlier results enter as follows.

* `IntegralWeightBound D F γ R` is the instance of Theorem 5.1 required
  in 8.2 and 8.9. `formOnPacking` obtains R from
  [`Caps.integral`](../TrimodularIP/Caps/Integral.lean). `batchedRounding`
  retains the explicit hypothesis for an arbitrary admissible R.
* `Representatives.ColoringSwitchMarks` is the marked-coordinate consequence
  of Proposition 4.7(a), including the absorption of components with trivial
  character and the projection of unmarked positions.
  [ColorConsequences.lean](../TrimodularIP/Structure/ColorConsequences.lean)
  supplies `coloringSwitchMarks` in 8.4, 8.6 and 8.8.
* `NoFourMarkClique` is the four-mark case of Lemma 5.4 with a primitive
  pair witness for every edge. [`fourMarkObstruction`](../TrimodularIP/Rounding/CliqueBound.lean)
  proves it for use in 8.5, 8.6 and 8.8.

The markers in [Marks.lean](../TrimodularIP/Rounding/Marks.lean) are a
function from an arbitrary finite index type to the coordinates. Multiple
indices may read the same coordinate. `Marked.sum_eq_card` relates the
sum of marks on a positive circuit to its number of marked indices.
The unit space condition for a TU kernel follows from `Sites.UnitSpace.of_null`.

## Proof differences

* **8.1.** Paper II's `Polyhedra.bounded_hull` and
  `Polyhedra.facesAndVertices` give the convex combination and the active
  basis of the floor/ceiling box. [ThirdLattice.lean](../TrimodularIP/Rounding/ThirdLattice.lean)
  reuses the congruence basis from §3. Its determinant is three for a
  nonzero character mod 3. For the zero character the identity works.
  In this basis all rows are integral and the maximal minors have
  magnitude at most three. [LatticeSix.lean](../TrimodularIP/Rounding/LatticeSix.lean)
  clears the vertex denominators and maps back. `Sixfold.cramerSix`
  is a second proof by clearing thirds directly in Cramer's rule.
  The distribution consists of finitely many outcomes with
  nonnegative weights summing to one and the prescribed expectation.
  `roundingSmallLoss` selects an outcome of loss at most the expectation.
* **8.2.** `realPackingBound` follows the two-rounding proof, with the
  manuscript's exact constants. It takes `IntegralWeightBound D F γ R`,
  the instance of Theorem 5.1, as a named premise. The auxiliary
  [Rays.lean](../TrimodularIP/Rounding/Rays.lean) unfolds multiplicities
  in an integral conformal decomposition into a multiset. Monotonicity
  follows by applying the price directly to the difference of two vectors.
  The proof only needs an upper bound on the charged rays and vanishing
  on the neutral ones, so it omits the nonnegativity hypothesis on the
  represented form. It also allows a zero upper bound.
* **8.3.** The [signed matrix](../TrimodularIP/Rounding/SignedMultipliers.lean)
  has the two column blocks of the paper, with negative columns indexed
  by old positions. [StandardOptimum.lean](../TrimodularIP/Rounding/StandardOptimum.lean)
  gives an optimal vertex via duality and support reduction. A vertex
  is characterized by the absence of a nonzero kernel direction
  supported on its positive coordinates. [IntegralOptimum.lean](../TrimodularIP/Rounding/IntegralOptimum.lean)
  rounds in the coordinatewise floor/ceiling box. The difference from
  the original vertex is such a direction and must vanish. Thus the
  minimum is attained by integer multipliers. The proof allows D to
  have a kernel. Nonnegative evaluations of the old rows suffice.
* **8.4.** [MinimizePrices.lean](../TrimodularIP/Rounding/MinimizePrices.lean)
  minimizes the sum of the multipliers on the compact feasible part of
  the unit box, keeping one variable per copy. The [perturbation](../TrimodularIP/Rounding/MultiplierStep.lean)
  gives a tight positive circuit through any used mark with positive
  multiplier. [TightMarks.lean](../TrimodularIP/Rounding/TightMarks.lean)
  also shows that a mark unused by every positive circuit has multiplier
  zero. [MultiplierFace.lean](../TrimodularIP/Rounding/MultiplierFace.lean)
  builds a point with the full support of the zero-price face. Any
  circuit using an outside mark costs at least 10⁻⁶. The adjusted
  price is at least 1 − 3/10⁶ on charged positive circuits, so the
  marked switch applies. A separate proof of the zero-price witness
  for cheap marks uses [successive price decreases](../TrimodularIP/Rounding/PriceReduction.lean).
* **8.5, [Appendix A.4](../../manuscripts/trimodular-ip/sections/appendix.tex#L314).**
  `Neighbors.clique_of_triangle` uses [`Neighbors.all_pairs_by_projection`](../TrimodularIP/Rounding/ByProjection.lean).
  On the four-mark face, [`shade_exists`](../TrimodularIP/Sites/Shade.lean)
  represents H = s − 2Xᵢ by a nonnegative integral row before projection.
  Its coefficients vanish on the support U of the zero face.
  [`graph_unit`](../TrimodularIP/Rounding/ProjectedCoordinate.lean)
  clears the three leaf coordinates using the incident pairs. There H
  equals the negative center coordinate, so appending H after projecting
  away U preserves the unit-space property.
  [`positiveHeight`, `siteLift`](../TrimodularIP/Rounding/ProjectedSites.lean)
  lift positive projected circuits and prove that each has H = 1.
  Every used site thus has coefficient one and admits a lift reading
  one there and zero on the other sites.

  [`triangleSites`](../TrimodularIP/Rounding/TriangleSites.lean)
  finds three sites on the triangle v. For each pair, the sum of its
  two lifts is feasible for the prescribed site readings.
  [`pair_minimum_dual`](../TrimodularIP/Rounding/PairMinDual.lean)
  minimizes the center coordinate over integral feasible points by
  well-ordering. TU rounding gives optimality over real points as well.
  `site_lower_bound` constructs a tight lower bound with ternary site
  coefficients using `site_dual_row` and `site_dual_circuit`.
  Adding the third site lowers the minimum by at most one
  (`site_minimum_drop`). Since v has center zero, the pair minimum is
  at most one. The alternate primal proof [`pair_minimum_real`](../TrimodularIP/Rounding/PairMinimum.lean)
  subtracts from v a circuit conforming to its difference from the
  feasible pair lift, chosen through the third site.

  [`zeroPair`](../TrimodularIP/Rounding/ZeroPair.lean) rules out a minimum
  of one. The optimizer would have mark weight four, so removing a
  center pair of height zero lowers the center while preserving every
  site. [`primitivePair`](../TrimodularIP/Rounding/PrimitivePair.lean)
  extracts a positive circuit with the same site readings from the
  center-zero optimizer of weight two. [`markedPairs`](../TrimodularIP/Rounding/MarkedPairs.lean)
  splits the three circuits' sum into two integral halves. Each reads
  one at each of the three sites and has mark weight three. With no
  singleton, both are binary on the marks. Thus every leaf appears
  twice in the sum and all three leaf pairs occur. Together with the
  incident pairs this contradicts Lemma 5.4.

  **Alternate proof of 8.5.** [`Neighbors.all_pairs`](../TrimodularIP/Rounding/FourMarks.lean)
  gives a shorter argument on the same four-mark face. Let v be the
  triangle and A the sum of the three incident pairs. Split 2v + A into
  three nonnegative integral vectors, each reading one at all four marks.
  Each splits into a pair through the center and a complementary point of
  weight two. Write S and P for the respective sums, so 2v + A = S + P.
  Split P into two integral halves y and z, preserving exact halves on
  every even coordinate. Where A and S both vanish, the halves equal v.
  Elsewhere A + S dominates v by binarity. Thus y + A + S − v and
  z + A + S − v are nonnegative. The paper's form H is nonnegative on
  both vectors and vanishes on A and S. Each half therefore has weight
  at least three and their total weight is six. With no singleton, each
  half is binary on the marks. Each leaf occurs at most twice across
  the three complementary pairs, forcing every leaf pair. This yields
  the same clique contradiction without projecting to sites or solving
  auxiliary minimization problems.
* **8.6.** The union-of-supports argument and all three price thresholds
  follow the manuscript. `Marked.rainbow_on_subset` keeps zero coordinates
  in the ambient vectors, with arbitrary colors on the excluded marks.
* **8.7.** [ByDegree.lean](../TrimodularIP/Rounding/ByDegree.lean) follows
  the proof with the average degree t and independence number α. Both
  color classes of every open neighborhood have size at most α.
  [Turán's estimate](../TrimodularIP/Rounding/Turan.lean) follows from
  Mathlib's bound on the edges of the complement. For t > 1,
  [the needed case of Alon's bound](../TrimodularIP/Rounding/Alon.lean)
  gives m log t ≤ 28tα. The induced graph on vertices of degree at most
  2t retains at least half of the vertices. On it,
  [boundedDegreeCount](../TrimodularIP/Rounding/IndependentSet.lean)
  gives the estimate with factor 14. The [split at t³ = m](../TrimodularIP/Rounding/DegreeBound.lean)
  gives the final factor 1/16. The result includes the empty graph and
  gives a nonempty set whenever the graph has a vertex.

  **Counting argument.** For the estimate used in Alon's bound, average
  over independent sets with a uniform degree bound. Fix the part
  outside a closed neighborhood. The possible extensions consist of the
  central vertex alone or one of Z independent sets of free neighbors. One
  color class has at least half the free neighbors. Counting its subsets
  bounds the sum of the weights `8^(-|S|)` over the Z choices by `√Z`.
  Applying `log t ≤ t - 1` and summing gives
  `Z log Z ≤ 2 log(8) ∑ |S|`. Summing the resulting extension inequality
  over vertices gives the bounded-degree estimate. Substituting 2α for
  the degree bound and choosing the free parameter √(2m) instead gives
  a second proof, `independentSetOfLocallyBipartite`.
* **8.8.** Repeated entries are indexed separately by a nonempty finite
  type. The result takes J to be exactly the image of the selected
  entries. The proof follows the manuscript with explicit constant 1/48.
* **8.9.** `Batching.Extracts` is the manuscript's extraction hypothesis
  for every eligible nonempty multiset. As in 8.2 the proof takes the
  corresponding instance of Theorem 5.1 explicitly. The sign and the
  heights are exactly those of the paper. The argument uses only the
  heights on the list and the support faces of extracted batches. The
  upper bound of one on the loss threshold is also unnecessary.
  [CheapStart.lean](../TrimodularIP/Rounding/CheapStart.lean) bounds the
  initial discard by 2/ε, normalizes the cheap packing to T = 2^a and
  rounds down at a dyadic scale strictly below 1/T. Its list weighs
  between T − 1 and T. [BatchStep.lean](../TrimodularIP/Rounding/BatchStep.lean)
  rounds each batch at half scale. [Truncate.lean](../TrimodularIP/Rounding/Truncate.lean)
  moves any excess into the reserve, leaving the total unchanged.
  Each stage records list weight times ε minus list loss. Removing
  expensive rays can only increase this quantity.

  [LogBatchStep.lean](../TrimodularIP/Rounding/LogBatchStep.lean) counts
  each extraction and records its input and rounded output. The two terms
  of the [potential](../TrimodularIP/Rounding/LogBatchCount.lean) bound
  the phases above and below T. The cost at scale d, multiplied by d,
  is at most 6√(Td)/(c√log(2T)). Doubling d increases the allowance
  18√(Td)/(c√log(2T)) by at least this amount.
  [ReserveLedger.lean](../TrimodularIP/Rounding/ReserveLedger.lean)
  records the unfiltered decompositions, grouped by scale. Charging
  each new expensive entry to the increase in reserve loss bounds their
  aggregate weight by 2/ε separately from the initial discard.

  At d = 1/T, [LogFinal.lean](../TrimodularIP/Rounding/LogFinal.lean)
  gives row magnitudes at most 1 + 216/(c√log(2T)) and remaining weight
  at least T − 1 − 2/ε − 648/(c√log(2T)). [HeightForm.lean](../TrimodularIP/Rounding/HeightForm.lean)
  proves the last display with b = q₀ in Lemma 8.2. The uniform choice
  of the threshold uses q₀ ≤ 2. The older estimate with a fixed
  threshold and untruncated lists remains in [BatchCount.lean](../TrimodularIP/Rounding/BatchCount.lean)
  and [Doubling.lean](../TrimodularIP/Rounding/Doubling.lean).
