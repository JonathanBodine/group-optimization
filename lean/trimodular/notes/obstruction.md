# Five sites, the local finite obstruction and complete linkage

All names below are in `GroupOptimization.TrimodularIP.Obstruction`.
The hypotheses use the `Sites.Projection` charts of §5. In particular,
`LocalData` and `Excludes` supply H1 and H2, and `Global` is the minimizing
condition at the common point. Only the final large-cover argument needs
global minimality.

## Claim 6.B

[`five`](../TrimodularIP/Obstruction/Five.lean) applies to every subset of
the sites universally hit by a centered row. It supplies an unmarked triple
on every five sites. On every four sites it forces the last triple to be
marked if the other three are marked.

* [`choose_contract`](../TrimodularIP/Obstruction/Contract.lean) selects
  coordinates for projection along one negative recession ray. The matrix
  `A` projects and `B` gives a section. Discarded position labels are filled
  with copies of a retained site so that all old site indices can be reused.
  Neither the new cone nor its site fibers change under these copies.
  [`Contract.data`](../TrimodularIP/Obstruction/ContractData.lean) supplies
  H1 in one lower chart. [`Transport`](../TrimodularIP/Obstruction/Transport.lean)
  also gives real fiber and lift transport used in Lemma 6.8.
* [`free_system`](../TrimodularIP/Obstruction/FreeSystem.lean) iterates
  contractions. Universal hits, marked triples on the specified set,
  and exclusion of ray footprints of size two and five suffice throughout.
  The proof never assumes H2 for a contracted system.
* [`Rate.select`](../TrimodularIP/Obstruction/RayPrice.lean) uses the
  dominant price of Claim 6.A. The lower bound is summed over a real
  decomposition of the optimizing fiber point, so no additional integer
  optimizer theorem is required. The two applications use retention factors
  one half and two thirds. In the four-site argument the common site of
  the three given marked triples has weight two and the rest weight one.

## Lemma 6.11

[`finite`](../TrimodularIP/Obstruction/Finite.lean) proves
`Positive.FiniteObstruction` as used in §10. The explicit bound for
`Isolated.bound` is `ramseyBound 5`, independent of the matrix dimensions.
An isolated family here consists of hit sites with no linked pair and no
unit cover containing any three of them.

1. [`Isolated.midpoint`](../TrimodularIP/Obstruction/Midpoint.lean) proves
   feasibility over the vector with value one at the anchor and one half
   at each of two leaves.
2. [`Isolated.marked`](../TrimodularIP/Obstruction/Marked.lean) rules out
   five isolated sites with all triples marked. Lemma 6.5 and Claim 6.B
   leave only position certificates for the pairs. A nonnegative real
   position price exposes the required face, cutting down to the positions
   with coefficient zero. Position signs according to the anchor lift
   give an inward TU matrix. The midpoint directions and the one-leaf
   and four-leaf exclusions contradict the four-mark lemma.
3. [`Isolated.crossed`](../TrimodularIP/Obstruction/Crossed.lean) forces
   a crossing among three isolated sites inside a family without marked
   triples. A difference certificate uses Lemma 6.7 directly. Otherwise
   the omitted-site bounds and midpoint equality give simultaneous unit
   minima for the two triple sums. A generic refinement of their sum
   provides the selection for Lemma 6.6(b).
4. [`homogeneous`](../TrimodularIP/Obstruction/Ramsey.lean) iterates the
   finite pair-color bound in §7 to obtain a homogeneous family for triples.
   In the remaining unmarked case, Lemma 6.9(i) covers five isolated sites
   by two unit covers, each meeting at most two sites.

## Theorem 6.12

[`CoverBound.complete`](../TrimodularIP/Obstruction/Threshold.lean) gives
the explicit cardinality threshold for any bound `B` on unit covers
containing an unlinked pair. Each endpoint of an unlinked pair has at
most `6 * B` linked partners by Claim 5.C and Lemma 5.8(d). There are at
most `(90 * B + 1)^3` unhit sites by Claim 5.B. The remaining hit sites
unlinked to a fixed endpoint again have at most `6 * B` partners each.
Bounded-degree selection and Ramsey on jointly covered triples now reduce
to Lemma 5.9(a) or Lemma 6.11.

[`linked`](../TrimodularIP/Obstruction/Linked.lean) applies this
estimate with Lemma 6.10 and converts the mass bound to a cardinality
bound using `Caps.massLeCard`. Its assumptions are `Global h μ` and
`linkageBound < wt D I μ`. The theorem `eventually_linked` states the
sequence conclusion with variable dimensions and row types.
