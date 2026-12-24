# Caps and the integral bound

The [§7 proof](../../manuscripts/trimodular-ip/sections/caps.tex) uses
the projection and linkage results of §§5–6. Names below are in
`GroupOptimization.TrimodularIP.Caps` unless otherwise indicated.

## Theorem 7.1 and its ingredients

* Claim 7.A. [`capBound`](../TrimodularIP/Caps/Bound.lean) applies the six-set cover at an arbitrary cap site. Each set covers at most one other cap site. This replaces the repeated tangent-ray count. [`threeHalf`](../TrimodularIP/Caps/Bound.lean) proves feasibility with the center and all three leaves at 1/2. A [first blocking row](../TrimodularIP/Caps/HalfGrid.lean) before that step would give a projected vertex by the three persistent equalities. Its half-integral grid excludes all such earlier blockers. `fourSite` now rules out a hit on the three leaves. It takes the three incident links as hypotheses.
* Claim 7.B. `Tie`, `Expose`, `Common`, and `Simultaneous` handle intersecting families, including a prescribed lift. Exposure uses costs in the annihilator of the tied edge, and a pivot subtracts a multiple of the edge direction before invoking the minor bound. This gives the same two-column determinant.
* Claim 7.C. `Spokes` proves the spoke determinant obstruction for joint lifts and its triple-free selection consequence. `Private` supplies the absence of the other three marks in the four-site configuration.
* Claim 7.D. `Det`, `Traces`, and `Stars` give the trace obstructions and graph conclusions for four vertices and for at least five vertices. The trace supplies exact pairs, and the large case uses absence of isolates.
* Lemma 7.2. `Round`, `Quota`, `ThreeRay`, and `Three` prove the three-row overlap bound for arbitrary ordered rows, allowing repetitions. The bound rounds up the thin estimate with parameters `9 * B` and `1/4`. Local site data and exclusion of a target ray suffice. No upper bound on the old rows of the translated vector is used.
* Claim 7.E. `Removal` uses the deletion-test witness from the proof of the bordered-minors lemma. `SupportMinor` and `Support` establish the disjointness determinants and the positive direction. The first two minor estimates retain the real cutoff 3/2 until the position case split. The persistence step follows the generic path described below. `Summand`, `Translated`, `NewPair`, and `Remove` construct the new chart with unchanged weight, site equivalence, full hit correspondence, retention of the actual forms for the surviving rows, and a separating witness for the removed triple. The dual calculation uses integral nonnegative multipliers for the pair score. Only the multiplier on the changing support is required to equal one. Existence of a new unit-fiber vector for a missed hit suffices, without claiming this translated vector is a circuit.
* Claim 7.F. `Graph`, `Mandatory`, `Leaves`, `LeafGraph`, `Endpoint`, `Crossing`, `Loss`, and `Ordinary` prove the unmarked case including the stronger conclusion on every lift at a site of an ordinary cap. To transfer from hits to edges, minimization at a fixed leaf detects all incident edges. The exposed crossing uses the nonempty graph class with a minimal number of zero positions outside the zero positions of the other endpoint.
  `Transfer`, `Spread`, `Fewer`, and `FourLeaves` include the marked case and the two-shift bound. The private leaves form a cap even before shifting. One preservation argument thus works for both private leaves and maximum caps.
* Claim 7.G. `Pattern`, `Failure`, `Cover`, `AtMost`, `Sparse`, `Ramsey`, `Centers`, `Equal`, `Mixed`, and `Five` give `fiveOfFourLeaves` with an explicit finite threshold and Claim 7.F as an input. `existsFive` supplies that input. A shorter Step 1 shows that for any two rows of a smallest cover one can choose a private pair lacking a triple hit with the center. Otherwise `oneThrough` merges those two rows. Two disjoint such pairs contradict the full star conclusion. In the equal-index case a site missed by its main row suffices.
* Maximum ordinary cap. `Core`, `UniqueStar`, `Double`, `Tag`, `Swap`, `ClassCover`, and `Marking` derive the classification of outside sites and the exchange argument. A singleton label is specified by the absence of all hits on pairs away from the center, which also includes a core site at its own label.
* Claim 7.H. `Heavy`, `Score`, `NoMark`, `PairLabels` derive absence of all marks and hence hit sets for label pairs from the classification and joint pair witness conditions. The [integral corner](../TrimodularIP/Linkage/IntegralCorner.lean) decomposes into integral rays. [`heavyCounts`](../TrimodularIP/Caps/Heavy.lean) counts four uses of the extra site and at most three rays using the triple. Thus one ray is the required lift. An alternative real conic proof remains in `heavyLift`. A generic perturbation of the score preserves optimality under restriction to any zero positions.
* Final averaging. `TripleVertex` proves the exact projected inequalities for arbitrary subsets of hit sets by adding lower slacks. It constructs the projected triple vertex and lifts it with a denominator-three chart. `Labels` proves the physical slack identity with the correction for multiplicities zero and three. `Average` counts triples by inserting one chosen label into all pairs of the remaining cap and deduces the numerical bound `wt D I μ ≤ 7/2` from `Global h μ` and `Labels h C L`. The label hypotheses are proved for every maximum ordinary cap of size at least five by `Core.pairLabels` and `PairLabels.labels`.

## Claim 7.E, persistence along a path

[`tracePath`](../TrimodularIP/Caps/TracePath.lean) applies the §6 path construction
to the zero objective so the initial and final generic selections can both
be prescribed. At a single tie each changing lift loses a position. Equal
displacements and disjoint initial supports then allow at most one change.
[`PrivateAt.retained`](../TrimodularIP/Caps/Persist.lean) propagates the
private misses of every spoke and every common hit. Two fixed hits force
the third by the gap claim. The renewed private pattern gives disjointness
again before the next move. This is the path argument of Appendix C.5.

[`PrivateAt.universal`](../TrimodularIP/Caps/RemovalRay.lean) passes from
these selections to arbitrary lifts. A universal hit fixes the reading
on every lift. The reading can increase elsewhere on the same unit fiber
under the local hypotheses, as in the [counterexample](../TrimodularIP/Issues/UnitFiber.lean).
The proof needs attainment of the minimum by all lifts.
[`removingMarkedTriple`](../TrimodularIP/Caps/PublicRemoval.lean) gives the
distinct new vertex on the zero face, unmarking and preservation of hit
sets and unrelated free rows under a single origin map.

## Assembly

[`maximumBound`](../TrimodularIP/Caps/Complete.lean) uses well-founded
recursion on the number of marked triples. Each change of chart transports
a maximum cap and preserves size, maximality and weight. `completeBound`
gives a uniform threshold and `cap` gives the sequence version of Theorem 7.1.
[`uniformGlobal` and `integral`](../TrimodularIP/Caps/Integral.lean) combine
that threshold with Theorem 6.12 and apply the global-to-initial comparison
of §5 to prove Theorem 5.1 for every decomposition.
