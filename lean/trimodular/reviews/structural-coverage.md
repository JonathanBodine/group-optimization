# Structural coverage of Sections 5–10

This is a source-level comparison of the numbered manuscript statements against
`results.tsv` and its Lean endpoints. It is an LLM review, separate from kernel
checking and the per-declaration SHA reviews. I contributed proofs in
`Sites` and `Obstruction`. The dependency checks below include those files
for continuity. The independent reviews of their declarations are by other
agents. Numbers and labels follow `reviews/inventory.tsv`.

## How to read the hypotheses

The ambient position matrix is D, with identity rows. F consists of the
loose rows. A centered row in the paper reads as the negative of an F row.
`MassRows` includes the stacked minor bound, thirds, a nonzero character
and existence of loose rows. Its consequences include TU of D and
`RoundingRows`. Signed primitive support circuits of a TU space are
ternary. A nonnegative one is binary. Thus counting marked positions
by summing entries counts each exactly once. `PositionRay` expresses a
nonnegative circuit in the column image, equivalent to a primitive
integral extreme ray by `positionRay_iff` and the identity rows.

In the projection results H1 is `LocalData`, giving the rows, a lift for
each site and the character identity on integer arguments. Separate lifts
already imply independence. H2 adds `Excludes`, which forbids a target
point in the slab. `Global` records H3 with the inherited slack bounds
1/78 and grid 1/234, and compares the sum with every `Candidate` at an
eligible vertex. The target coset in that definition is the physical
integer lattice written in local coordinates. These bounds use the
initial constant 13. They enter through the choice of common point,
not through the statements under H1 or H2 alone.

## Section 5 — sites and projections

| Result | Check and discharge |
| --- | --- |
| 5.1 `thm:integral` | `Caps.integral` instantiates `integral_of_global` with `Caps.uniformGlobal`. The latter takes the maximum of the linkage and cap thresholds from 6.12 and 7.1. A multiset is the positive-integer decomposition with repetitions. Its sum supplies v, its entries give cone membership and the filter counts every charged occurrence. The existential bound precedes all dimensions and matrices. |
| 5.2 `lem:support` | `support_restriction` supplies a chart and inverse on the support, inherited minors, positive integral tight readings at most 13, the loose bound and exclusion. It branches to no charges or new `MassRows`, exactly where a restricted character could vanish. `support_face` also excludes target rays in the original coordinates. |
| 5.3 `lem:sites` | `minimizing_display` proves attainment and all five conclusions for every minimizer. The site sum uses a finite set of indices. Lifts isolate every site and independence rules out coincident readings. The inequality on charged occurrences is at most B times the site count, giving the divergence claim for fixed B. The nontrivial branch of 5.2 supplies the standing matrix assumptions. |
| 5.4 `lem:clique` | `four_mutually_adjacent` takes any unit space, supplied for TU kernels by 2.1. It rules out injections of four marks with the exact pair supports witnessed by real cone vectors. The forbidden circuit sums express the two forbidden cardinalities. |
| 5.5 `lem:tu-select` | `tu_select` uses integrality of (g−h)/3 on the lattice for congruence. Its two upgrades and final selection retain the factor 90 and the floor of the real cube root. The input and output inequalities quantify over the full real nonnegative cone. |
| 5.6 `lem:thin` | `thin` and `thin_sites` use the no-target-ray condition and the nonzero restricted setting after 5.2. The former only needs the lower bound on DY. The site version uses H ≤ 4f on the relevant rays. `thin_lifts` specializes with M = 3B for any position. All bounds are independent of dimension. |
| 5.7 `lem:projection` | Under H1, `projection` and `normalize` treat all minimal cancellations including singleton rows. `thirds` and `common_fraction` give magnitude, common thirds, RHS congruence and the zero-RHS sign. Under H2, `indicator_excluded` handles every cardinality 2 mod 3, and `pair` gives the two alternatives. |
| 5.A `clm:fibers` | `unit_fiber_vertices` uses H1 alone. `small_fibers` gives both inclusions of the Minkowski identity, with the empty-site fiber for E. A pair cannot be marked under the no-two hypothesis. Unmarked triples are explicit. |
| 5.8 `lem:anchor` | `Anchors` includes coincident indices for the single unhit anchor. `projected` proves extremality in the projection and `vertex` also supplies an ambient vertex. `Failure.omitted`, `maximal_signs` and `extend` prove the omitted coefficient, absence of zero entries and hit extension respectively under H1–H2. |
| 5.B `clm:unhit` | `select_unhit` works on all tangent directions. `unhit_select` turns this into a cover and `unhit_cover` takes all other unhit sites, giving the stated floor and hence unbounded covered subsets. |
| 5.9 `lem:partners` | `Projection.partners` uses `Misses` and the triple cover premise under H1–H2. It applies to all subsets, including the vacuous pair cases. `cover_weight` uses H3's comparison to give (W + 1)/3 for the positive set of any such unit cover. |
| 5.10 `lem:local` | The three allowed types are bundled as `UnitForm`. The premises `Free` and both `Lower` tests give the certificate. `local_cover` uses H1, no multisite ray on the subset and no single certificate. Its cancellation belongs to the original projection and dominates every designated minimum. |
| 5.C `clm:six` | `six` uses only H1 and a hit at p. It returns at most six actual cancellations, all with RHS 1/3 and hitting p. Every distinct linked partner belongs to one of their hit sets. |

## Section 6 — linkage

| Result | Check and discharge |
| --- | --- |
| 6.1 `lem:border` | `Tests` keeps the entire lift list and a separate subset of tested indices. Genericity and optimality of every tested deletion, together with one of the three alternatives, feed `borderedMinors`. It gives an integral direction, all subset tests and exclusive rows. `Joint` uses positively oriented pivots, so the first case lists −d. The other case identifies the pinned subspace as the line spanned by d and permits every tested omission. `Joint.basis` gives the basis interpretation. |
| 6.2 `lem:multi` | `markedTriple` takes H1–H2 and a footprint of size at least two. Its triple is contained in that footprint. Consequently an H2 triple-free set has no multisite ray supported on it, as used in 6.9. |
| 6.3 `lem:avoid` | `disjoint_on_face` tests all lifts attaining the optimum and the zero-cost recession direction. `disjoint_lift` covers the whole fiber. For part (b), `Prism` records a slice, a primitive pivot, a split into avoiding point plus recession vector, and a cost exposing the input point or segment. The Minkowski hypothesis gives the split by convexity of coordinate vanishing. A nonzero recession direction has strictly positive cost since the exposed face is bounded. The primitive pivot is supplied by a binary extreme ray. `edge` and `twoFace` expose the required sets, with independent directions in the second case. |
| 6.A `clm:freevalue` | `freeValue` attains both optima for every nonnegative real site vector and equates them, using H1–H2. The proof uses nonnegativity on the recession cone. The paper's assertion that the adjusted row vanishes there is unnecessary and does not follow from freeness alone. |
| 6.B `clm:five` | `Obstruction.five` only requires H1–H2, a subset and a common universal hit. It gives a missing triple on every five sites and forces any remaining triple on four. No global premise or freeness of the row is required. |
| 6.4 `lem:masks` | `Linkage.Obstruction` packages no-two, freeness and the obstructed pair. `Pair` records minimizing lifts, corner and joint minimum, as obtained for a generic lift selection on a pair by the small-fiber identity. `masks` applies at any two positive sites. Permuting the three summands gives each membership comparison and each possible turn. Value one means exactly two hits, counting repeated terms. `masks_min` gives the unit minimum. |
| 6.C `clm:gap` | `gap` finds a single marked ray cheaper by at least one than every lift sum. `gap_three` specializes to three unit minima. The further prohibition on two centered hits or three position hits is `Linkage.gap_selection` in `MarkedCost.lean`, the supporting endpoint for the selection clause. Its generic cost is part of the paper's definition of lift selection. |
| 6.5 `lem:triple` | `triple_forward` produces one row for every completion of a certified pair, via `Spans`. `spans_single` and `spans_diff` keep the prescribed row. `triple_converse` accepts a certificate of any type. All use H1 and no-two only. |
| 6.6 `lem:adjacent` | H2 gives no-two for the obstruction. Part (a) rules out every certificate under three freeness assumptions. In part (b) the indices 0, 1, 2 encode p, y, z. The simultaneous selection and the positive and empty minima give a `Crossing` on indices 1 and 2, including the opposite hit patterns and incident direction. |
| 6.7 `lem:cross` | `match_ray` gives a common negative recession ray. `match_crossing` works for each such ray and every appropriate lift with negative value. `Crossing.forced` excludes single certificates and requires any other certificate to be a match on that direction. H2 supplies no-two where needed. |
| 6.D `clm:shift` | `shift` produces the vertex, zero site weight and fresh H1–H2 with a `SitesMap`, and preserves H3 and W when given. `shift_position` and `shift_centered` implement every sign case. `SitesMap.projection` and `preserve` transport feasibility and hit data. `realize` and `reverse_realize` identify the cones modulo d. `shift_minimum` and `free` transport the stated minima and freeness. |
| 6.8 `lem:same` | Take J = I and S the positive set in `same_difference`. Maximality rules out a cover of S with one more site. A match supplies the two negative readings and the lower bounds. The positive reading supplies the second chart. Both exact minima and the full marked-triple exclusion follow. |
| 6.9 `lem:two` | `two_covers` retains the original site set and selects a subset J. `CrossingCase` is no multisite ray on J (from 6.2) or a positive centered reading. Each cover has an unlinked pair. `crossing_bound` uses H3 and gives W ≤ 2 for J = I. |
| 6.10 `lem:large` | `large` has an absolute bound for any covered subset containing an unlinked pair whenever W > 2. This threshold holds eventually along the stipulated sequence. Any finite initial segment also has bounded cardinality. |
| 6.11 `lem:finite` | `Isolated` states hit, pairwise nonlinkage and absence of a common cover for three. `Isolated.bound` gives an absolute Ramsey bound under H2. `Obstruction.finite` instantiates the precise local obstruction required in Section 10. |
| 6.12 `thm:linked` | `linked` uses the bound from 6.10 and an explicit weight threshold. `eventually_linked` applies this to diverging sequences, allowing every dimension and index type to vary. |

## Section 7 — caps

The section assumes complete linkage at a global minimum. This gives H2
and the pair links even when a numbered claim leaves them implicit.

| Result | Check and discharge |
| --- | --- |
| 7.1 `thm:cap` | `existsFive` and finite maximization supply a maximum cap of size at least five above the threshold. `maximumBound` removes marked triples recursively with strictly decreasing count, carrying maximality and weight to the next vertex. An ordinary core gives pair labels and W ≤ 7/2. `completeBound` takes the maximum with the threshold for five, and `cap` rules out divergence with varying data. |
| 7.A `clm:capbound` | `capBound` gives at most seven. For `fourSite`, take p common to the three missing triples. Complete linkage supplies the three required incident links. |
| 7.B `clm:simultaneous` | `simultaneous` works on any injective family of site indices, including all sites by subtype inclusion. `simultaneousPrescribed` permits a lift at the common site to be specified. Both produce a single cost and selection for the entire family of rows. |
| 7.C `clm:spokes` | `privateSpokes` takes the four-site selection, private spokes and absence of a mark. It supplies the joint columns and trace tests used by `spokeMinor` and `spokeExclusion`. The bound 3/2 ranges over all stacked rows and the exclusion over every centered row. |
| 7.D `clm:stars` | `starsFour` allows any cardinality at least four with the extra spoke traces. `starsLarge` uses at least five and no isolate. The alternatives are full stars or double stars as appropriate, with the empty graph allowed in the first case. |
| 7.E `clm:remove` | `removeAt` takes the generic selection with the private traces. `remove` obtains such a selection from the spokes. `Removed` includes the new vertex on the zero-weight face, exclusion, equality of global weights, hit equivalence, unmarking and preservation of surviving free rows with their entire universal sets. |
| 7.F `clm:fourleaves` | `FourLeaves` returns a five-site cap or a full star. A cap forces the graph empty, and a full star is nonempty. `Ordinary.exact` takes arbitrary lifts on an ordinary cap of size at least five. Its auxiliary lift can be any of the selected lifts. |
| 7.2 `lem:three` | `three` uses the local display from 5.3, the minimizing comparison, lower tight bound and loose bound B. The three rows are indexed by Fin 3, allowing repetitions. The overlap constant depends only on B. `noTwoCover` and `privateSites` apply past twice that constant. |
| 7.G `clm:existcap` | `existsFive` gives an exact five-site cap once W exceeds the threshold built from the overlap bound at B = 234. This B comes from the scaled common point in H3. The eventual sequence statement follows from divergence. |
| 7.H `clm:nomarks` | `Core` records ordinariness, size at least five and maximum cardinality. Complete linkage and H2 give `Core.pairLabels`. Then `PairLabels.noMarks` excludes marks on the entire site set, including sites outside the cap. |

## Section 8 — rounding

| Result | Check and discharge |
| --- | --- |
| 8.1 `lem:random-round` | `sixfoldRandomRounding` takes the weaker `RoundingRows` consequence of the matrix hypotheses. A finite index type, nonnegative weights summing to one, weighted vector sum 6u and pointwise support-face and discrepancy bounds give the stated random vector. The bounds hold even on zero-probability indices. |
| 8.2 `lem:round` | `integralBound` fixes the same witness from 5.1 for all instances. `uniformRealPacking` supplies it and TU to `realPackingBound` and retains the coefficient 100/6. The query only needs stacked magnitude at most two and cost at most two. Its membership in K follows from Ds ≥ 0 and Ds ≤ Dz. |
| 8.3 `lem:delete` | `finiteFormPositionDeletion` uses only TU, integrality and the stated nonnegativity tests. V is tested on distinguished rows only. The output subset and its deletion cost are stated directly. Identity rows are unnecessary. |
| 8.4 `lem:rainbow` | `rainbow` supplies the marked switching theorem. `RainbowLemma` uses the absolute signed circuit bound, a linear price nonnegative on the cone and unit payment outside residue zero for p = 2 or 3. Every circuit with p marks and price below 10⁻⁷ sees every color. |
| 8.5 `lem:neighbors` | `noTripleOfNeighborsOfMark` supplies the four-mark obstruction from 5.4 and tests exact pairs. It rules out any positive three-mark circuit whose three indices are neighbors of a common mark. |
| 8.6 `cor:neighbors` | `cheapNeighborhoods` supplies both the four-mark obstruction and marked switching. The one-mark threshold is inclusive at 10³⁰ and the edge threshold strict at 10¹⁷. The conclusion is local bipartiteness at every vertex. |
| 8.7 `lem:count` | `independentSetOfLocallyBipartite` gives the natural-log bound with factor 1/16 for any finite simple graph, and nonemptiness when the graph is nonempty. |
| 8.8 `lem:color-select` | `selectColorClass` indexes separate occurrences by a nonempty finite type. The designated mark map can repeat, and J is precisely the image of the nonempty selected subset. The size factor is 1/48. The two payment lower bounds are 10⁻¹³ and 10⁻²⁰ with the respective required supports. |
| 8.9 `lem:dyadic` | `uniformDyadic` supplies the integral constant to `dyadicBatchedRounding`. `Extracts` quantifies over all nonempty multisets satisfying eligibility and returns a nonempty submultiset of the required size with heights 0 or q on its support face. Gain and negative gain use q = 1 and 2 respectively. The uniform bound precedes the system, face and packing. The extraction premise is intentional here and is supplied separately for the applications. |

## Sections 9–10 — closing the charged packing bound

`Packing` uses a finite family of real nonnegative weights and compares
displacement with z in D coordinates. Zero-weight entries have no ray or
gain obligation. Repeated rays can be different indices. For
`SignedGainBound g` the weak sign on the whole support face is expressed
as g times the gain being nonnegative, with any designated loose row.

| Result | Check and discharge |
| --- | --- |
| 9.1 `thm:negative` | `negativeGainBound` takes g = −2. It supplies `Caps.integral` and the marked switch through `negativeGains_of_integral`. Residue-two rays on the support face are allowed. The weight bound is uniform over all systems. |
| 9.2 `lem:onesign` | `oneSignReduction` takes only the positive-gain bound as its remaining hypothesis. The negative result, marked switch and representative construction are supplied in the reduction. `ChargedPackingBound` controls any charged packing below z, without a restriction to one gain or residue. |
| 10.1 `thm:positive` | `positiveGainBound` takes g = 1. `positive_of_integral` uses the integral result, `Obstruction.finite` from 6.11 and `Positive.siteFacts`, whose three components supply the local six-hit, mask and gap consequences. Thus the local steps require no global-minimizer assumption on the packing. |
| 10.2 `lem:tangent` | `tangent` is stated for tight coordinates in any unit space. In the chart, old zeros are tight, leaf and old-zero loss forms have nonnegative coefficients there, and integral leaf rays read zero or at least one on those rows with leaf sum one. Their old-zero cost is at most two by the packing and Lz bound. The retained weight is at least ε times the original weight minus C times the cost bound. `tangent_diverges` and `tangent_dominates` allow varying index types and prove the divergence and t−s specialization. |
| 10.3 `lem:heightone` | `positiveHeightOne` proves an absolute weight bound. `HeightData` carries the gain display on the face, leaf zeros, vertex of gain one, strict cost below 1/12, at most two anchors and nonpositive anchor-sum variation on the tangent cone. These are the displayed hypotheses before the lemma. A listed leaf has gain one and lies on the face with anchors set to zero. `Positive.heightOne` applies 8.9 with the extraction proved from the site facts and marked switch. |

Finally, `Structural.lean` applies 9.2 to 10.1 and then
`weightOfChargedCircuits_of_onesign` to give `chargedWeight`. This is
the structural input to the threshold search. This audit does not assess
the implementation or running time of that search.

