# Proof differences and manuscript issues

[STATEMENTS.md](STATEMENTS.md) gives the per-result correspondence.
This note separates issues with the text from deliberate choices in the proofs.
These notes concern the [original snapshot](../manuscripts/trimodular-ip). See the [release index](../../trimodular-ip/SCOPE.md) for the revised paper. The differences for [§§4–10 and the
appendices](notes/changes-4-to-10.md) are part of this log.

The [proposed wording patch](notes/trimodular-wording.patch) is separate
from the manuscript. It covers the findings and clarifications below.
From the repository root, inspect it with
`git apply --check --directory=lean lean/trimodular/notes/trimodular-wording.patch`.
It was tested on a temporary copy of the audited TeX. Compiling before
and after the change gives the same numbers for all 72 results. Applying
the patch changes line references and manuscript hashes, so regenerate
the inventory and evidence if adopting it.

The table gives twelve places where a hypothesis, an inequality or a
choice matters. Some examples concern a local assertion with hypotheses
weaker than those of the final application. The qualifications below
the table identify further places where making an inherited assumption
or a proof step explicit would help.

## Items for the authors

| Location | Finding | Resolution in Lean |
| --- | --- | --- |
| [§2.1, LP subroutine](../manuscripts/trimodular-ip/sections/reduction.tex#L41) | A finite attained optimum need not have a vertex. The line defined by the zero constraint has optimum zero for the zero objective and no vertex. | [`Issues.finite_optimum_without_vertex`](TrimodularIP/Issues/Background.lean) checks the example. The applications prove the rank or boundedness hypotheses needed to request a vertex. Other LP calls use optimal solutions and dual certificates without that requirement. |
| [§2.1, TU congruence subroutine](../manuscripts/trimodular-ip/sections/reduction.tex#L57) | If the cost is arbitrary on y, bounds on Dy need not bound the objective. One zero row, zero labels, zero target and cost −1 suffice for either modulus. | [`Issues.feasible_TU_without_minimizer`](TrimodularIP/Issues/Background.lean) and `zeroLabel_unbounded` check this. [`Label.timedDirectAll`](TrimodularIP/Timing/Standalone.lean) allows a third outcome. Costs on bounded positions in `Label.timedLabelAll` need only two. Both work in empty dimensions. |
| [Lemma 3.3(a), size parameters](../manuscripts/trimodular-ip/sections/algorithm.tex#L212) | The binary size estimate in m, n and the size of u uses a uniform bound on the other data in those dimensions. Even fixing the box and u permits arbitrarily large negative thresholds. | [`Issues.Threshold.counterexample`](TrimodularIP/Issues/Threshold.lean) verifies this for Q = [2] and t = −2ᵇ. [`timedStrong`](TrimodularIP/BitCode/Strong.lean) bounds arithmetic time by a polynomial in m+n without a size promise. `timedStrongShort` also bounds width by the displayed parameters under the section's short-data convention. |
| [Lemma 3.5, Case 1](../manuscripts/trimodular-ip/sections/algorithm.tex#L459) | Several loose rows can become tight at once. Every row changing by ±3/2 reaches an endpoint. Only those changing by ±1/2 land in {1/3, 2/3}. | [ThirdVertex](TrimodularIP/Issues/ThirdVertex.lean) checks Q = (2, 3, 3)ᵀ with offsets −1, objective −x and threshold −2. The initial optimum is 1/2. The selected odd step has loss 1/2 and gap 3/2. At 2/3 the two loose rows both reach one. [ThirdEdge](TrimodularIP/Algorithm/ThirdEdge.lean) proves the four cases and identifies the exact edge. One newly tight row suffices. |
| [Lemma 4.6, negative cycle](../manuscripts/trimodular-ip/sections/representatives.tex#L445) | The two nonzero entries aᵥ, bᵥ of a column need not multiply to −1. The edge sign is −aᵥbᵥ and the product of the edge signs is −1. | [SignedCycle](TrimodularIP/Representatives/SignedCycle.lean) proves that the two determinant terms have the same sign and the determinant has magnitude two. [CycleWalk](TrimodularIP/Representatives/CycleWalk.lean) uses the actual joint inverse columns. The argument includes cycles of length two. |
| [§5, choosing a global minimum](../manuscripts/trimodular-ip/sections/sites.tex#L515) | The individual lifts at a fixed site can change with the chart. Even their number can change. | [`Issues.Chart.counterexample`](TrimodularIP/Issues/Chart.lean) gives a singleton and a set containing two distinct lifts in two charts of the same globally minimizing system. [`lift_classes`](TrimodularIP/Sites/FiberImage.lean) keeps existence and the site readings. |
| [Claim 6.A, first proof sentence](../manuscripts/trimodular-ip/sections/linkage.tex#L189) | Freeness gives k = P + H/3 ≥ 0 on E. The asserted equality k = 0 can fail. | [`Issues.FreeValue.counterexample`](TrimodularIP/Issues/FreeValue.lean) uses D = I₂, F = (1/3, −1), γ = (1, 0) and the first site. It proves H1, H2, freeness, e₂ ∈ E and k(e₂) = 1. [Claim 6.A](notes/linkage.md) holds with the inequality. |
| [§7, marked triple](../manuscripts/trimodular-ip/sections/caps.tex#L37) and [Claim 7.B](../manuscripts/trimodular-ip/sections/caps.tex#L98) | A free universal hit is constant on lifts. Under the local hypotheses it can increase elsewhere on the full unit fiber. | [`Issues.UnitFiber.counterexample`](TrimodularIP/Issues/UnitFiber.lean) checks this for all three sites of a marked triple under H1 and H2. [`unit_range`](TrimodularIP/Sites/UnitRange.lean) identifies both possible ranges. Tie-breaking needs only that every lift attains the minimum. |
| [§7, private leaves before Claim 7.C](../manuscripts/trimodular-ip/sections/caps.tex#L102) | Choose one leaf other than the center for each distinct spoke that has a private leaf. Merely having a unique row hitting each leaf can allow the same row to supply several leaves. | [PrivateLeaves](TrimodularIP/Issues/PrivateLeaves.lean) checks a local example with D = I₅, one loose row with all entries −2/3, H1, H2 and complete linkage. Reusing the single row gives a three-leaf reading of magnitude two and the complete graph on four leaves. The public [spoke condition](TrimodularChallenges/CapsSpokes.lean) excludes this. The example does not address global minimality or diverging weight. |
| [Theorem 10.1, discarding expensive leaves](../manuscripts/trimodular-ip/sections/positive.tex#L32) | The stated expression for the retained mass is a lower bound. The amount actually discarded may be smaller. | The [discard argument](notes/positive.md) uses an upper bound of 2/δ on the weight removed. |
| [§10, localized patches](../manuscripts/trimodular-ip/sections/positive.tex#L76) | Price below one excludes the target on every patch. A patch with no retained site has zero restricted character modulo three, contrary to H1. The zero vector by itself gives this degenerate support. | [`Local.price_restriction`](TrimodularIP/Positive/LocalPrice.lean) obtains H1 and H2 with a retained site. `Local.empty_character` proves the obstruction with no sites. The applications use anchors. |
| [§10, pair slope](../manuscripts/trimodular-ip/sections/positive.tex#L383) | The immediate numerical inequalities alone do not imply s(d) ≥ 1. Step 1 ensures a hit through p. Its inequality gives t(d) ≥ 0 by summing over the leaves in the hit set, **excluding p**. | [`Trial.pair_slope`](TrimodularIP/Positive/PairSlope.lean) first uses the upper bound on s(d), obtains the hit and then derives strict positivity. See the [independent check](reviews/independent-gains.md). |

These issues concern the background descriptions and intermediate arguments.
The [main theorem](TrimodularIP/Main.lean) uses only the rank-order-minor
promise on the input. No correction is assumed as an extra axiom.

## Assumptions and intermediate steps to make explicit

* **Lemma 3.4.** [Truncating the prices](../manuscripts/trimodular-ip/sections/algorithm.tex#L369)
  preserves coverage of every charged ray. For a neutral ray the original
  price need not even reach one. [`cover_min_one`](TrimodularIP/Algorithm/PackingPrices.lean)
  takes this lower bound as an explicit premise and
  `WeightBoundAt.prices` supplies it for charged rays.
  [NeutralPrice](TrimodularIP/Issues/NeutralPrice.lean) exhibits a box
  with slacks (3x₁ − 1, x₂, x₁). At the vertex (1/3, 0), price (1, 0)
  on the tight positions covers charged rays and pays zero on the
  neutral second ray.
* **Theorem 3.6.** The [call estimate](../manuscripts/trimodular-ip/sections/algorithm.tex#L567)
  should allow B★ = 0. Each trial has [at most](TrimodularIP/RecoveryCode/FixMatch.lean)
  1 + ⌈log₂(2B★ + 1)⌉ + m threshold questions. In the
  [figure](../manuscripts/trimodular-ip/sections/algorithm.tex#L597), the
  test at the chosen threshold must use the [tentative zero fixing](TrimodularIP/Algorithm/FixPlan.lean)
  together with earlier decisions in that trial, as in the detailed proof.
* **Propositions 4.1 and 4.7.** The polynomial binary-time statements
  at [4.1](../manuscripts/trimodular-ip/sections/representatives.tex#L57)
  and [4.7](../manuscripts/trimodular-ip/sections/representatives.tex#L535)
  use rational presentations of the numerical data. In particular b and
  δ₀ in the algorithmic color switch need encodings too. The mathematical
  existence arguments work over the reals.
* **Appendix C, proof of Lemma 6.6(a) and (b).** [Moving one lift](../manuscripts/trimodular-ip/sections/appendix.tex#L670)
  gives descent at the sum, but extremality need not transfer directly.
  [`Down.up`, `Down.at_turn`, `Turn.rise`](TrimodularIP/Linkage/Drop.lean)
  pass to an extreme direction of descent there. The 4/3-minor test and
  optimality force the derivative triple and preservation of Φ.
  [`find_pattern`](TrimodularIP/Linkage/Find.lean) obtains the adjacent pair.
* **Appendix C, proof of Lemma 6.6(a).** [Refining Φ by Ψ](../manuscripts/trimodular-ip/sections/appendix.tex#L733)
  gives nonnegative Ψ-derivatives on the Φ-minimizing face. To apply
  Lemma 6.4 on the full fibers, first take a shared hit and a direction
  decreasing it. A compensating increase must come from a row missing both
  lifts by the two-column minor test. Thus both lifts have value one and
  the derivative is zero. [Turn.one and Jump.block](TrimodularIP/Linkage/Block.lean)
  establish the required minimality before invoking the mask argument.
  Also, [the preceding single-row argument](../manuscripts/trimodular-ip/sections/appendix.tex#L705)
  only needs nondecrease at lifts of p and z in part (a). Part (b)
  assumes the absence of a single-row certificate.
* **Corollary 10.2.** The [special case](../manuscripts/trimodular-ip/sections/positive.tex#L104)
  inherits the integrality premise on φ, here t − s, on the tight lattice.
  [TangentIntegrality](TrimodularIP/Issues/TangentIntegrality.lean) tests the
  local hypotheses with t = s/2. Without the premise the relaxed inequality
  can hold at equality while enforcing t ≥ s removes every listed ray in
  a family of diverging mass. The applications prove the integrality.
* **Lemma 10.3.** At [the three-way split](../manuscripts/trimodular-ip/sections/positive.tex#L257)
  nonnegativity on the kernel of H follows for whichever expression
  dominates H. In the last case that expression is the sum of the three
  centered rows. The [classification](TrimodularIP/Positive/Classification.lean)
  does not assert that each of those rows is nonnegative separately.
* **Lemma 10.3, Step 3.** At the [six-set step](../manuscripts/trimodular-ip/sections/positive.tex#L278),
  the pair hypothesis is vacuous when only one site survives. It cannot
  by itself show that the chosen site is hit, a premise of
  [the cover claim](../manuscripts/trimodular-ip/sections/sites.tex#L1009).
  [`SiteFacts.group`](TrimodularIP/Positive/Group.lean) keeps the entire
  batch if there is no height-three ray. Otherwise a height-three ray
  meets three distinct sites and [`SiteFacts.cover`](TrimodularIP/Positive/Cover.lean)
  can use the pair certificates to get a hit. The local
  [singleton example](TrimodularIP/Issues/SingletonCover.lean) meets
  the triple domination and no-height-two conditions with no hit. It
  tests this local inference alone.
* **Theorem 10.1, Step 4.** Choose the [sample size](../manuscripts/trimodular-ip/sections/positive.tex#L474)
  to exceed the finite obstruction bound and be at least three. For a
  bound m, [`by_sampling`](TrimodularIP/Positive/SamplingBound.lean) uses
  m + 3. This supplies a third site when [ruling out a linked pair](TrimodularIP/Positive/TripleConflict.lean).

## Theorem 1.1 and §2

* **Machine and input.** The formalization uses Paper II's integer machine.
  A single program with fixed degrees precedes the quantifier on the input.
  Signed numerators and positive denominators encode c, including unreduced
  fractions. Their array lengths retain n when the matrix has no rows.
  Each unbounded answer includes both a feasible integer point and an
  integral improving direction. The external oracle-call count is zero.
  Program existence is a theorem in this model. The result does not give
  a practical running-time estimate or evaluate the structural constant R.
* **Lemmas 2.1 and 2.2.** The [TU toolkit](notes/toolkit.md) works with
  zeroed coordinates on the original index set. It proves integral inverse
  minors by extracting a basis from a separating set, realizes components
  by the fundamental incidence graph, and uses bounded LPs to find
  conformal circuits and equal splits. The decomposition pads by zero
  terms. [Integral coefficients](notes/integral-output.md) follow by
  tracking divisibility through all steps of the rational program. In
  the split, maximizing the next part also assigns positions that vanish
  identically on the kernel.
* **Proposition 2.3, lineality and coordinates.** The [reduction](notes/algorithm.md)
  invokes both machines of Paper II, Lemma H.1, with the trivial group.
  Negating the objective numerators handles the minimization convention.
  A modular pivot stays in its original position. Factoring B = WC and
  comparing determinants proves unimodularity without a separate rank
  computation over the residue field. The strip proof adds one private
  variable at a time. [Extending each basis](TrimodularIP/Reduction/ExtendBasis.lean)
  by the private unit rows in order preserves its signed determinant. The timed code uses separate divisions for the two
  rounded bounds and an ordered grid for the new columns.
* **Weight reduction.** For arbitrary rational prices and N ≥ 1,
  [Short.rational_witness](TrimodularIP/Compression/RationalWitness.lean)
  gives the quoted magnitude bound 2^(4k³) N^(k(k+2)) by a finite family
  of potentially exponentially many comparisons. Separately,
  [timedBinaryCompression](TrimodularIP/Compression/BinaryPrice.lean)
  uses the OpenAI LP library pinned with Paper II. This single program
  preserves all signs, including ties, in arithmetic time polynomial
  in k and the binary length of N. [`timedExplicitCompression`](TrimodularIP/Compression/ExplicitMagnitude.lean)
  bounds each output magnitude strictly below 2^(4k³ + 15k² + 15k) N^(k(k+2)).
  Intermediate widths may depend polynomially on input length. The
  cited, smaller numerical cap remains unproved for this program. The
  [reduction](notes/compression.md) only uses the polynomial bit guarantee
  at cutoff 12k². Neither the cited external running time nor the cited
  magnitude estimate is an axiom of the main proof.
* **One call.** [`SingleCall.timed`](TrimodularIP/SingleCall/Reduction.lean)
  separates preparation and decoding, so the at-most-one condition is
  visible in the statement. The [contract](TrimodularIP/SingleCall/Contract.lean)
  bounds both query dimensions by 7mn and the width by a polynomial in
  m+n. The decoder may reconstruct intermediate data from the original
  input. [Composition](TrimodularIP/SingleCall/Measured.lean) stores the
  reply once, including on the branch with a saved recession direction.
  See the [timing notes](notes/timing.md).

## The algorithm in §3

* **Lemma 3.1.** The search uses the paper's grid, distance LP, clipping,
  margins and decrease estimate. [Rational registers](notes/search-code.md)
  and [explicit fraction arrays](notes/fraction-separation.md) are both
  supported. The latter interface clears denominators one augmented row
  at a time. Uniform `ICode` procedures express the polynomial-time
  hypothesis, with word count plus maximum register width as size.
  The enclosing data include the two machine units at this interface.
  The main solver obtains its own units. Equivalence to every possible
  encoding or model of computation is outside the formal claim.
* **Lemma 3.2.** The prime-index argument also applies to the chart.
  [Circuit decomposition](notes/algorithm.md) and extremality identify
  the two kinds of rays. Identity rows preserve the primitive lattice
  normalization. The timed program pads loose positions with zero rows
  to retain physical indices.
* **Lemma 3.3.** The [time bound](../manuscripts/trimodular-ip/sections/algorithm.tex#L201)
  lists m, n and the bit size of the query. The strengthened fixed-K
  procedure bounds arithmetic time by a polynomial in m+n alone. The
  register-width estimate includes the input width. Its restriction to
  the listed parameters follows from [explicit shortness](notes/short-query.md)
  of the other inputs in the displayed dimensions. The machine can recover
  the dependence and the prime
  from the promised rows. [Row selection](notes/support-code.md) deletes
  rows while retaining the optimal weighted representation, then invokes
  TU integrality to identify the independent support. [Enumeration](TrimodularIP/BitCode/Batch.lean)
  permits repeats and empty choices in a list of K flips. Exhausting the
  base-(m+1) digits covers every required pattern. Each candidate is checked.
  [PatternCount](TrimodularIP/Algorithm/PatternCount.lean) proves the
  literal (m+1)^K bound. For part (b), [NearbyContract](TrimodularIP/BitCode/NearbyContract.lean)
  includes the program computing the needed positions and costs from
  the input arrays.
* **Lemmas 3.4 and 3.5.** The [inner and outer searches](notes/search-code.md)
  retain original slacks, so they can pass the query between stages without
  reconstructing a physical point. Point recovery is proved separately.
  The dual LP for the packing can include uncharged rays at reward zero.
  The program returns a tagged infeasibility answer justified by a proof.
  A separate Farkas multiplier is not part of the output.
  The denominator-two shift uses the circuit line and the newly tight row
  to prove extremality. At a sufficiently large trial T the price system
  is feasible even without the weight theorem, since all prices can be one
  once T covers the row count. The [additional stopping argument](notes/large-trial.md)
  leaves the unconditional negative-answer guarantee unchanged.
  [`uniformTests`](TrimodularIP/SearchCode/Uniform.lean) takes T directly
  and computes the quota (m+1)^(2340T) by a counted loop. It fixes the
  program before any upper bound on T. The degrees can depend on the
  bound as allowed in Lemma 3.5.
* **Theorem 3.6.** The [main composition](TrimodularIP/SingleCall/Cramer.lean)
  uses the original threshold objective and Cramer interval after
  Proposition 2.3. Since the machine has no instruction to read register
  width, the [caller](TrimodularIP/SingleCall/Allowance.lean) computes a
  sufficient width allowance from the original dimensions. The [timed
  solver](TrimodularIP/RecoveryCode/CountedCode.lean) works for every
  sufficient allowance. Its answer and count of active questions in
  positive dimension are independent of that choice. They agree with the
  [ordered tree](TrimodularIP/RecoveryCode/OrderedHistory.lean), including
  restarts. The count refers to mathematical threshold subproblems. The
  code inlines their implementation and the machine's external-call
  counter stays at zero.
* **Standalone interface for 3.6.** The [standalone solver](TrimodularIP/RecoveryCode/Decision.lean)
  accepts arbitrary admissible unit boxes without a width field. It uses
  a second sign compression on a basis of slacks to get a bisection budget
  from the dimension alone. It checks the fixed system and transformed
  threshold. Order preservation gives optimality for the input objective.
  Both programs start at T = 2. A failed trial doubles T and squares the
  charged enumeration size. At most m+1 loop iterations suffice since
  T ≥ m also guarantees a decision. The halted state is unchanged. The
  proof uses Theorem 1.3 to bound every active T strictly below 2R.
  Neither program reads R. See the [recovery notes](notes/recovery-code.md).

## Imported proofs and reproduction

The [source bootstrap](papers.py) verifies the original Paper I and II
release. For low-memory builds [a separate snapshot](low_memory.py) splits
finite decisions in the private proofs of one Paper II file. The inputs,
tables and public theorems stay fixed. The [build instructions](README.md#optional-low-memory-check)
describe the precise partition. A [replay report](verification/Replay.json)
records the dependency tree and build variant it actually checked.
