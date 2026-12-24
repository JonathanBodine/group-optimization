# Independent statement audit of §§5–7

I compared the 39 numbered and lettered statements in
[sites.tex](../../manuscripts/trimodular-ip/sections/sites.tex),
[linkage.tex](../../manuscripts/trimodular-ip/sections/linkage.tex) and
[caps.tex](../../manuscripts/trimodular-ip/sections/caps.tex) with the Lean
declarations and their predicates. The relevant [appendix](../../manuscripts/trimodular-ip/sections/appendix.tex)
sections defer proofs of 5.4, 6.1, 6.6, 6.8, 7.D and 7.E. They introduce no
additional numbered statements in this range. This is an LLM-verified semantic
comparison only. It does not certify the build or verify proofs line by line.

**Finding.** All 39 results have corresponding declarations. I found one false
sentence in the paper's proof of 6.A. The Lean conclusion avoids it.
The geometric conversions in 6.3(b), 6.7(b) and 6.9 are now formalized.
I independently reviewed the 6.3(b) additions in [prism.tsv](prism.tsv).
I authored EdgeTurn.lean after the first comparison. Its independent
statement review is in [edge-timing.tsv](edge-timing.tsv). The follow-up
also resolved the public distinctness guarantee in 7.E and the missing
register reference for 6.D.

Names below refer to [TrimodularIP](../TrimodularIP), mainly the directories
Sites (including namespace Projection), Linkage, Obstruction and Caps.
I used the original section hypotheses, including [Theorem 1.3](../../manuscripts/trimodular-ip/sections/introduction.tex#L221).

## Standing hypotheses

* [MassRows](../TrimodularChallenges/Mass.lean) requires identity rows in integral
  D, at least one loose row, all square minors bounded by one, and a common
  nonzero residue of 3F. Repeated row or column selectors only add zero
  determinants. The identity rows make the map to position coordinates
  injective with an integral left inverse. Consequently a nonnegative primitive
  circuit of the column space in `PositionRay` describes a primitive extreme
  ray of K, with no distortion of lattice multiplicity.
* H1 is `LocalData` in Sites/Free.lean. Applying a relation of site rows to
  each isolating lift proves independence. The congruence is on every integral
  vector. H2 adds `Excludes` for the entire slab, with no loss constraint.
  `NoTwo` only excludes footprints of cardinality two. `NoMulti D I S` tests
  rays supported inside S, including the condition of vanishing outside S.
* `centered` is −F. `Free` tests nonnegativity on the zero fiber E.
  `Lower` quantifies over the whole unit fiber. `UnitMin` adds attainment by
  a lift, supplied by `minimum` for a free form. `Universal` tests all lifts.
  `Hit` and `Covered` mean containment in a single cancellation's hit or
  positive set. Their existential quantifier precedes the site tests.
* H3 is `Global` in Sites/Global.lean. The grid denominator 234 and lower
  slack bound 1/78 come from 18 and 6 times 13. The chart has positive
  readings on the retained positions. The comparison ranges over nonnegative
  integer slack sums tight at denominator-three candidates, taking residue
  two on the target coset. The current sum qualifies by H1 at the origin.
  `Global.scaled` supplies the new integral Y, both row bounds and minimality.

## §5

| Result | Comparison |
| --- | --- |
| 5.1 | `Caps.integral` has type `IntegralDecompositions`. The natural bound precedes all dimensions and systems. `IntegralWeightBound` takes v to be the multiset sum, checks the full stacked bound 13 and excludes residue two only on its support face. Repetitions count separately, and the empty sum is allowed. `uniformGlobal` supplies the premise of `integral_of_global`. |
| 5.2 | `support_restriction` supplies an integral chart with inverse readings on the support, Y mapping to v, inherited minors, active readings from 1 through 13, loose absolute bound 13, slab exclusion and ray exclusion. Its last disjunction allows the trivial character, including a zero-dimensional restriction. `support_face` alone would leave the chart unspecified. |
| 5.3 | `minimizing_display` gives attainment and quantifies again over every minimizer. Parts (a)–(d) give a finite set of positions, isolating primitive lifts, real independence and heights modulo three in {0,1}. For (e) the charged multiset count is at most B times the site count. Integral B can be obtained by rounding up. |
| 5.4 | `four_mutually_adjacent` excludes an injective four-mark clique. Each edge is witnessed by a real nonnegative vector with exactly those two nonzero marks among **all** marks. The exclusions concern positive circuits only. Their binary entries identify the mark sum with cardinality. `UnitSpace.of_null` admits every TU kernel. |
| 5.5 | `tu_select` assumes integrality of g and of (g−h)/3 on the lattice, the signed bound 3, the positive-circuit residue test, and the exception to value one on circuits meeting J. Both upgrades hold on the full cone. Multiplying the size bounds by 90 gives respectively the size of T, its floored cube root, and the floored cube root of ε times the size of J divided by 90. The last division is inside the root. Empty sets and ε = 1 are allowed. |
| 5.6 | `thin` gives the strict upper bound 90(30M+1)³/min(η,1). `thin_sites` uses H ≤ 4f on the relevant rays and retains the exclusion of value one. `thin_lifts` uses M = 3B and η = 1/4 for every site whose **every** lift uses the chosen position. |
| 5.7 | (a) `projection` is an equivalence. `normalize` converts arbitrary minimal nonnegative cancellations to positive multiples of binary circuits, including single rows. `thirds` and `common_fraction` give the bound one, congruence of β to twice each coefficient, identical fractional parts, and the nonpositive sign at zero budget. (b) `indicator_excluded` tests every size congruent to two. `pair` gives the common hit or unit cover with both exact coefficients. Only (b) needs H2. |
| 5.A | `unit_fiber_vertices` is equality of sets under H1. `small_fibers` is a two-way membership test with a zero-fiber vector plus one convex-hull point per site, under NoTwo and cardinality at most three with the set unmarked. This includes all pairs. |
| 5.8 | In `Anchors`, equal indices encode the unhit singleton and unequal indices require a hit first site and an unlinked pair. (a) `Anchors.projected` gives the projected vertex, with weights 2/3 and 1/3 combining to one for equal indices. (b) `Failure.omitted` tests every deletion cover of an inclusion-minimal failure and gives −1. (c) `maximal_signs` tests maximality by positive-set inclusion and yields ±1 everywhere on I. (d) `Anchors.extend` adds the other anchor to the entire chosen hit set. |
| 5.B | `unhit_cover` excludes the anchor from P, restores it in the covered set, and bounds 90 times the size of P below by the floored cube root of the unhit count minus one, with subtraction before the root. A single unhit site permits empty P. The bound diverges with the unhit count. |
| 5.9 | (a) `partners` assumes coverage with p for distinct pairs only. Empty and singleton S are included. `Misses` excludes p from S since p is hit. (b) `cover_weight` gives μ(A) ≤ (W+1)/3 for the actual positive set, without a maximality requirement, under H3. |
| 5.10 | `local_cover` takes H1, NoMulti on U and exclusion of the single certificate. `UnitForm` includes positions, differences and triple sums with repetition. The resulting cancellation is over I with β = 1. Its coefficients dominate the unit minima on U in the required direction. |
| 5.C | `six` bounds the number of cancellations by six, requires all chosen hit sets to contain p, and covers every distinct linked partner. With no partners the coverage condition is vacuous. H1 suffices. |

## §6

| Result | Comparison |
| --- | --- |
| 6.1 | `borderedMinors` uses a full finite lift family and a tested subset of size at least three. `Tests` requires genericity and deletion optimality, without needing separate uniqueness. All three alternatives, including the disjunction in the shared-position test, occur. The one integral d has positive cost, zero site readings, feasible subtraction, every subset bound including the empty subset, and an exclusive position for each test. The vertex branch uses −d, allowed up to sign. The other branch identifies the kernel with the line through d and gives jointness after replacement for **every** tested omission. `Joint.basis` supplies inverse columns. |
| 6.2 | `markedTriple` uses H1 and H2 and returns a marked subset of the footprint of each ray of height at least two. |
| 6.3 | (a) `disjoint_lift` and `disjoint_on_face` cover all lifts or just optimum lifts, with cost zero on the recession ray in the latter case. (b) `HullSum.vertex_extension` and `HullSum.edge_extension` expose the entire enlarged sets starting from an extreme point or nondegenerate segment face. The second proves independence of the two directions. |
| 6.A | `freeValue` supplies feasible y and an admissible W attaining equal values, with y minimizing against every feasible z and W maximizing against every admissible subset. The score subtracts one third of the sum over all I. Nonnegative input includes zero and admissibility permits empty W. |
| 6.B | `Obstruction.five` needs universal hits by the same centered row, without assuming it free. Every five-subset has an unmarked triple. On a four-subset each candidate fourth triple is forced by the other three. |
| 6.4 | `Obstruction` requires one uncertified-by-a-single-row positive pair, freeness of the sum and NoTwo. `masks` applies to any positive pair at a minimizing corner. `Simultaneous.pair` supplies that corner. Values one mean exactly two hits counted by summand index. Permuting the summands puts either hit first, giving mask agreement and a decreasing `Turn` at each endpoint with sum derivative zero. `masks_min` gives the exact minimum. No distinct-row condition is imposed. |
| 6.C | `certified_single`, `certified_diff`, `certified_sum` feed `gap`. One marked ray beats every lift sum by at least one, sufficient for the difference of minima. `gap_selection` gives `NoSplit` at any generic selection also minimizing the certificate. It excludes exactly two centered hits and all three position hits. Only NoTwo is needed beyond H1. |
| 6.5 | (a) `triple_forward` returns one row spanning both endpoints and **every** completing site. `spans_single` and `spans_diff` preserve the specified row and first difference row. (b) `triple_converse` allows all four kinds including positions and keeps P, without requiring P to be free. |
| 6.6 | `adjacent_a` excludes all four certificate types for a positive and an empty site if all three summands are free. `adjacent_b` takes the ordered p,y,z signs, absence of a single certificate on p,z, an unmarked triple and a shared selection. It returns a crossing on the given y,z lifts, with both opposite traces and derivative −1 on the same incident recession ray. H2 implies the NoTwo used here. |
| 6.7 | `match_ray` finds a common negative ray. `match_crossing` works for every such ray, every negative-lift premise and every positive site. It need not keep the supplied negative lift. `Crossing.forced` excludes singles and forces each unit certificate **as a form** to be a match. `Crossing.position_forbidden`, `not_sum` and `common` also give the representation-level exclusions in the proof. |
| 6.D | `shift` gives the vertex at d/3 on H = 0, the new local data, exclusion, and conditional preservation of H3 and its weight. `SitesMap.e` identifies sites. `shift_position` sends derivatives 0,1 to b,−b in the respective classes. `shift_centered` sends +1,−1,0 to tight −R, centered −R, centered R, with freeness preserved at zero. `projection` is bidirectional. Apply `preserve` also to `inverse` for equality of exact hit sets. `Correspond.hit` in Sites/ShiftSets.lean directly gives two-way containment in a hit set. `realize` and `reverse_realize` give both cone images modulo the line, and `shift_minimum` transports attained unit minima. |
| 6.8 | `same_difference` with J = I uses maximality through the impossibility of adding even one site. It takes the matching derivatives, a +1 row, freeness and unit lower bounds on A supplied by the cover. The minima are exactly +1 inside and −1 outside, with no marked triple containing two sites of A. |
| 6.9 | `two_covers` permits arbitrary J inside I. The first `CrossingCase` uses NoMulti on J, implied by triple-freeness via 6.2. The second requires a +1 row. Both covered subsets contain unlinked pairs and their union covers J. No distinctness of the two covers is required. `crossing_bound` gives W ≤ 2 on the full set under H3. |
| 6.10 | `large` bounds even a covered subset containing an unlinked pair by the ceiling of thinBound(702,1/4) for W > 2. For W ≤ 2, `Global.card_le` bounds all sites by 156. Thus finite initial terms need no sequence-dependent allowance. |
| 6.11 | `Obstruction.finite` instantiates `Positive.FiniteObstruction` with `ramseyBound 5`. Inputs are H1, H2, individually hit sites, pairwise nonlinkage and failure of joint coverage for distinct triples. The bound precedes all instance parameters. |
| 6.12 | `linked` uses the absolute threshold max(2, linkageThreshold largeBound). `eventually_linked` quantifies over varying dimensions and index types and gives eventual linkage of all distinct pairs at once. |

### Geometric translations and a manuscript correction

* **6.3(b) resolved.** [FiberSlices.lean](../TrimodularIP/Linkage/FiberSlices.lean)
  identifies the whole indicator fiber, the cost level through a minimizer,
  and the corresponding recession cone. The general affine slice also
  accommodates arbitrary prescribed site readings. The Minkowski equality
  is a paper hypothesis. Only the optional `HullSum.of_noMulti` construction
  needs absence of multisite rays. [HullPrism.lean](../TrimodularIP/Linkage/HullPrism.lean)
  derives the avoiding split from pointwise avoidance and constructs a cost
  exposing an extreme chord, strictly positive along nonzero recession
  directions. [RayExtension.lean](../TrimodularIP/Linkage/RayExtension.lean)
  uses a singleton chord for a vertex and midpoint coordinates for a bounded
  edge. The resulting exposure is on the original slice in each case.
  [The prism notes](../notes/prism.md) accurately describe those assumptions.
* **6.7(b) and 6.9 resolved.** `Crossing.edge` yields the exposed edge and
  primitive ray. [EdgeTurn.lean](../TrimodularIP/Linkage/EdgeTurn.lean)
  now formalizes the reverse direction. `ExposedOnMinimum.move` preserves
  both minimizing objectives for a short feasible move in both signs.
  `Turn.of_minimum_edge` applies this at the endpoint and one unit along
  the ray to obtain an active unit reading and collinearity. `Turn.of_exposed`
  specializes to the full fiber. `Crossing.of_minimum_edge` packages the
  selected lifts and opposite traces for `Crossing.forced` and `two_covers`.
  Fixing external coordinates to zero preserves the pair fiber.
* **6.A.** The [proof](../../manuscripts/trimodular-ip/sections/linkage.tex#L189)
  asserts that k = P + H/3 vanishes on E. Only nonnegativity follows.
  Take D = I₂, F = (1/3,−1), γ = (1,0), and site 1. All minors have magnitude
  at most one and the first coordinate of every integral slab point is zero
  or one, so H1 and H2 hold. P = −F is free on E = ℝ₊e₂, yet k(e₂) = 1.
  The correct statement k ≥ 0 on E suffices. The Lean result assumes freeness.

## §7

Complete linkage is a standing hypothesis in this section. Several endpoints
use only part of it. Lemma 7.2 has its own, weaker hypotheses.

| Result | Comparison |
| --- | --- |
| 7.1 | `completeBound` bounds W by max(fiveThreshold(overlapBound 234), 7/2). `maximumBound` handles changes of vertex before the ordinary-cap argument. `cap` rules out divergence under complete linkage for varying system types. The bound 7/2 by itself is used only after a cap of size at least five exists. |
| 7.A | `capBound` gives at most seven using just the cap assumptions. `fourSite` needs the three links incident to the common site of the three excluded triples. Complete linkage supplies them for every ordering. |
| 7.B | `Intersecting` tests distinct row indices only. `simultaneous` applied to the site subtype gives one generic selection for all sites. Empty and singleton families are allowed. `simultaneousPrescribed` fixes any supplied lift at a common universally hit site. Identical repeated constraints can be discarded. |
| 7.C | `privateSpokes` uses the private-leaf conditions, a simultaneous selection on the four sites and only the unmarked leaf triple. The other three marks are excluded via `Spoke.noMark`. The absolute bound 3/2 uses the entire stacked matrix and the centered all-hit exclusion is explicit. |
| 7.D | `PairTrace` fixes the two hits and all other misses, including the additional column's reading according to the symmetric edge relation. `starsFour` allows at least four with extra spoke traces and returns empty or a full star. `starsLarge` uses at least five and no isolates and returns a full star or exactly all edges meeting two distinct centers. Only distinct pairs count. For nonnegative lifts, a signed inverse column must have positive orientation at its basis pivot. |
| 7.E | `removeAt` uses the simultaneous private traces and generic selection. `remove` can obtain the selection from `Leaves`. `Removed` records a distinct zero-face vertex, H2, conditional global transfer, two-way hit containment, unmarking, and preservation of each qualifying free row as a form with exactly its old universal coverage. |
| 7.F | `fourLeaves` returns a cap on all five sites or a full star on the leaves. A cap forces the graph empty, while the star has three edges. Thus emptiness implies the cap. `Ordinary.miss` and `Ordinary.exact` give all witnesses and arbitrary lifts for size at least five. The extra lift in the latter can be one of the chosen lifts. |
| 7.2 | `three` uses local site data, ray exclusion, minimality, lower position readings and the loose bound B. It needs neither H2 nor the upper position bound. The integer overlap bound is the ceiling of thinBound(9B,1/4). `ThreeCover` uses a function on three indices. `doubleSites` tests distinct indices, allowing equal rows. Above twice the bound, `NoTwoCover` excludes even repeated choices and `PrivateSite` gives each index its own private site. |
| 7.G | `existsFive` uses H3, complete linkage and W strictly above fiveThreshold(overlapBound 234). `HasFive` asks for cardinality exactly five. This gives the eventual claim without selecting a subsequence. |
| 7.H | `Core` requires ordinariness, size at least five and maximum cardinality among **all** caps. `Core.pairLabels` constructs nonempty one- or two-site labels, singleton self-labels and a free witness for each pair with an iff for coverage. `PairLabels.noMarks` excludes marked triples across all I. |

## Follow-up on the revised statements

* **7.E resolved.** I rechecked [Caps/Remove.lean](../TrimodularIP/Caps/Remove.lean#L32)
  (SHA-256 prefix `57F41D47A7F18168`). The new `Removed.distinct` states
  `thirdStep q ≠ 0` for the same q used by the vertex, face and chart.
  [RemovalRay.one](../TrimodularIP/Caps/RemovalRay.lean#L41) gives a centered
  reading of one on q, so this row reads 1/3 at the [new displacement](../TrimodularIP/Sites/Shift.lean#L75)
  and zero at the former origin. The proof in `removeAt` uses exactly this
  argument. Both `removeAt` and `remove` return the stronger `Removable`
  without adding a distinctness premise or changing the preservation clauses.
* **6.D resolved.** The register now includes [Correspond.hit](../TrimodularIP/Sites/ShiftSets.lean#L75)
  for both directions. For the exact sets of each projected inequality, the
  coefficient identity in [preserve](../TrimodularIP/Sites/ShiftProjection.lean#L85)
  also applies to the inverse chart.
* **Still applicable.** The manuscript proof of 6.A still says k vanishes
  on E. The counterexample above applies to that sentence only.
  I found no additional missing clause or strengthened hypothesis.

## Reading the partial reviews

The earlier TSV entries marked PARTIAL usually describe a single declaration.
In particular the support chart, display transport, unconditional global bound,
three certificate cases, two crossing cases, shift transport, four-leaf
dichotomy and construction of labels each require the companion declarations
identified above. I found no missing numbered result by cross-checking those
entries. Results about binary running time
in the TU toolkit concern §2 and are outside this comparison.
