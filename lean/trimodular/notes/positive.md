# Positive gains

[Theorem 10.1](../../manuscripts/trimodular-ip/sections/positive.tex)
is proved by [`Positive.by_sampling`](../TrimodularIP/Positive/SamplingBound.lean).
In [Structural](../TrimodularIP/Structural.lean), `positiveGainBound` uses
this proof. Combined with the one-sign reduction it gives `chargedWeight`
for Theorem 1.3 and the optimizer of Theorem 1.1.

The inputs are the integral bound [`Caps.integral`](../TrimodularIP/Caps/Integral.lean),
the local obstruction [`Obstruction.finite`](../TrimodularIP/Obstruction/Finite.lean)
of Lemma 6.11, and the height-one estimate. [`Positive.heightOne`](../TrimodularIP/Positive/HeightOne.lean)
uses the integral bound, the mark-switching result and `Positive.SiteFacts`.
Its constant is uniform over dimensions and packings.

[Geometry](../TrimodularIP/Geometry.lean) discharges `Positive.SiteFacts`.
[ChangeBasis](../TrimodularIP/Positive/ChangeBasis.lean) and
[Transfer](../TrimodularIP/Positive/Transfer.lean) carry the data back
and forth through the chart on the support, retaining the original row
identifiers. [SixCover](../TrimodularIP/Positive/SixCover.lean) recovers
a single physical row for each cancellation of height one third and pads
the nonempty cover to six entries. [TripleRead](../TrimodularIP/Positive/TripleRead.lean)
decomposes the integer multiplicities into three occurrences, then applies
the mask and strict-gap results of Section 6. These proofs do not assume
global exclusion on the restricted face. The endpoint
`heightOne_of_integral` now needs only the integral bound.

## Geometry and rounding

* [Tangent](../TrimodularIP/Positive/Tangent.lean) proves Corollary 10.2 by
  integer sign rounding, including the weighted deletion estimate. The
  ambient vector retains every old position, even those fixed to zero.
  [Divergence](../TrimodularIP/Positive/Divergence.lean) gives the
  limiting statement with varying spaces and the specialization to t − s.
* [Slab](../TrimodularIP/Positive/Slab.lean) and
  [Physical](../TrimodularIP/Positive/Physical.lean) transport the original
  slab to an integer unit box on the target coset. Inactive physical
  readings contribute zero to the new tangent map. [Chart](../TrimodularIP/Positive/Chart.lean)
  proves the prime denominator, lattice step, common fractional part,
  mixed row bound, and loose row test by a new tight basis at the vertex.
* [Singleton](../TrimodularIP/Positive/Singleton.lean) uses gain one at the
  vertex and on a tangent circuit to put the entire step in the target
  coset. Its integer readings, the inward signs and the derivative bound
  put the endpoint in the slab. Its loss is bounded above by the old-zero
  cost plus three times the vertex loss. This proves the cost hypothesis
  on the tangent zero-anchor face.
* [Bridge](../TrimodularIP/Positive/Bridge.lean) derives the anchor
  functional as leaf sum minus the lifted gain, avoiding a separate case
  split for one and two anchors. [Leaf](../TrimodularIP/Positive/Leaf.lean)
  and [Batch](../TrimodularIP/Positive/Batch.lean) give the color selection
  and deletion of Lemma 10.3, Steps 1–2. The arbitrary labels of the list
  permit repetitions.

## Step 3 of Lemma 10.3

[Certificate](../TrimodularIP/Positive/Certificate.lean) obtains the
nonnegative integral representation on the tangent space after deletion.
[`Certificate.classify`](../TrimodularIP/Positive/Classification.lean)
evaluates it at the origin in thirds. A total of three is one old upper
position, one loose upper and one loose lower, or three loose lowers
counted with multiplicity. The corresponding dominating form is a
position, a difference or a triple sum. Domination implies nonnegativity
of that form on the zero-height cone. No separate sign condition on the
individual summands is needed.

[ClassifiedRays](../TrimodularIP/Positive/ClassifiedRays.lean) rules out
height two in all cases by the common residue and slab bounds. A height-three
ray eliminates the first two alternatives, forcing a triple sum.
[Group](../TrimodularIP/Positive/Group.lean) uses both conclusions.
[Triple](../TrimodularIP/Positive/Triple.lean) also gives a direct proof
of triple domination from a height-three ray.

[Local](../TrimodularIP/Positive/Local.lean) records the exact specializations
of the earlier inputs needed on coordinate faces. In `Local`, the identity
of the site sum with a designated gain gives the congruence, and the unit
lifts imply site independence.

| Field of `SiteFacts` | Source and specialization |
| --- | --- |
| `six` | §5 after Claim 5.A and Claim 5.C, assuming every distinct pair has a single-row certificate. Six hit sets cover the sites with repetitions allowed, retaining the centered-row domination. |
| `masks` | Lemma 6.4 on masks, `lem:masks` part (c), retaining the consequence of unit minimum one for a positive pair. |
| `gap` | Claim `clm:gap` with a triple sum whose unit minima are all one. The minimum on a marked triple is then at most two. |

[Cover](../TrimodularIP/Positive/Cover.lean) and
[Group](../TrimodularIP/Positive/Group.lean) prove the dichotomy and
pigeonhole step. [Localize](../TrimodularIP/Positive/Localize.lean)
passes to the union of actual supports, so unused sites drop out and
each remaining site has a listed unit lift. The final extraction
constant is 1/1728. The dyadic theorem applies with gain 1.

## Local estimates for Theorem 10.1

[Family](../TrimodularIP/Positive/Family.lean) restricts to the support of
cheap active rays. TU duality gives a nonnegative integer representation of
the gain. Every supported position occurs in a gain-one ray, so every
coefficient on the support is at most one. Each active ray meets a unique
site and each site receives total weight at most one. [Fiber.corner](../TrimodularIP/Positive/Fiber.lean#L71)
and [Corner.vertex](../TrimodularIP/Positive/Fiber.lean#L110) lift a projected extreme
point to an ambient vertex by choosing an extreme point of the minimum
loss face of the fiber. Thus [PriceOne](../TrimodularIP/Positive/PriceOne.lean)
uses Lemma 10.3 to show that, above its bound plus one, every feasible
singleton costs at least 1/12.

[Cost](../TrimodularIP/Positive/Cost.lean) tracks the sum of position
prices on a support. This pays for every slab point supported there.
A binary ray costs exactly that sum on its support. To enlarge the
support of a vertex by a tangent step, only the new positions need to
be paid for, and each new position contributes an integral positive
old-zero reading. These bounds bypass denominator estimates on the
intermediate fibers. Adding one lift per desired site costs at most
the number of sites times the cheap-ray threshold. A total below 1/12
excludes both target points and feasible singletons.

[Restriction](../TrimodularIP/Positive/Restriction.lean) applies the
§5 face chart, retaining zero rows so that site labels do not change.
[Correspondence](../TrimodularIP/Positive/Correspondence.lean) identifies
the projected values. [ProjectedBounds](../TrimodularIP/Positive/ProjectedBounds.lean)
proves scalar necessary inequalities for a common hit or a common unit
cover. Failure of these inequalities suffices to invoke Lemma 6.11.
The remaining anchor conclusions come from the §5 projection lemmas.
[LocalPrice](../TrimodularIP/Positive/LocalPrice.lean) distinguishes target
exclusion on a cheap patch from (H1), which needs a retained site. An
empty site set can leave a trivial character. The applications retain anchors.

[PairSlope](../TrimodularIP/Positive/PairSlope.lean) proves a tangent
price bound for leaves without a cheap pair witness. A violating step
uses at most three leaves and gives a patch where the hit inequality
forces an unlinked pair. [Delete](../TrimodularIP/Positive/Delete.lean)
extends the price estimate to the whole tangent cone and applies
Corollary 10.2. [GoodBound](../TrimodularIP/Positive/GoodBound.lean)
uses feasibility of a third step and the real bound of §8 after deletion.
[TripleSlope](../TrimodularIP/Positive/TripleSlope.lean) treats missing
triple witnesses at a pair vertex. The unit cover forces the exceptional
gain-two step. [Half](../TrimodularIP/Positive/Half.lean) uses the
opposite step in the physical target coset to obtain the feasible
half-step. [BadLeaves](../TrimodularIP/Positive/BadLeaves.lean)
bounds both exceptional tails, using Lemma 10.3 after the triple deletion.

## Independent sampling

The main proof uses the manuscript's [ordered sampling argument](../../manuscripts/trimodular-ip/sections/positive.tex#L308).
Discarding expensive entries removes **at most** 2/δ of the mass, giving
a lower bound for the retained mass. At the manuscript's cutoff
δ = 1/√N for an original packing of weight N, [RetainedMass](../TrimodularIP/Positive/RetainedMass.lean)
gives retained weight at least N − 2√N. When N > 4, it supplies the site
display. As N tends to infinity the retained weight diverges and δ tends
to zero. `Family.retained_price_limits` gives the two sampling limits
for these filtered packings. In the finite argument below, N instead
denotes a fixed number of samples.

1. The [third-step generators](../TrimodularIP/Positive/ThirdGrid.lean)
   have integral 18v and 18(v + d/3). Their joint price including the
   listed units is at most 54Lv + 6L₀d + |U|δ. The [extremality check](../TrimodularIP/Positive/ThirdExtreme.lean)
   restricts the original vertex and primitive tangent ray to the patch.
2. Each site has weight at most one. Write W for the sum of the weights.
   [Collision](../TrimodularIP/Positive/Collision.lean) bounds the chance
   of repetition among N independent draws by N²/W, including samples
   of size zero, one or two. [TailProbability](../TrimodularIP/Positive/TailProbability.lean)
   includes collisions in the failure events. With exceptional masses
   bounded by a and b, the pair and triple failure probabilities are at
   most (1+a)/W and (3+a+b)/W respectively.
3. [PairLimits](../TrimodularIP/Positive/PairLimits.lean) specializes these
   estimates to the packing sequence for every positive price threshold.
   The types and dimensions may vary. Failure includes an empty fiber.
   The price formulation uses the existence of a point strictly below
   the threshold, which also handles a minimum of +∞.
4. [Independent](../TrimodularIP/Positive/Independent.lean) defines
   the joint distribution by products over functions and proves the
   marginal identity and union bound. [OrderedSample](../TrimodularIP/Positive/OrderedSample.lean)
   obtains N distinct sites realizing every ordered triple when N ≥ 3
   and W > N³(3+a+b). This directly proves existence at the fixed
   threshold needed for the obstruction, without selecting a subsequence.
5. [Midpoint](../TrimodularIP/Positive/Midpoint.lean) takes the cheapest
   corner of each full fiber. For the doubling argument, subtract two
   integral sections with the prescribed site readings, round in the
   TU space of free columns and use tightness to force equality.
   The doubled readings are integral. Each corner priced at most β
   therefore has support fee at most 2β.
   [TripleConflict](../TrimodularIP/Positive/TripleConflict.lean) uses
   just one patch with the N³ triple allowances and N listed units.
   A third site rules out a link by evaluating the hit inequality at
   the midpoint. The same witnesses rule out joint covers. Choosing
   N three larger than the obstruction bound ensures both that the
   third site exists and that the finite obstruction applies.

[`Family.sampling_bound`](../TrimodularIP/Positive/SamplingBound.lean)
bounds the retained mass by the maximum of the singleton threshold and
the ordered-triple threshold. Adding 2/δ covers the discarded entries.
The fixed-threshold union bound suffices for the theorem. The separate
sequence estimates in `PairLimits` are not needed in this deduction.

## Alternative finite selection

[`Positive.by_finite_selection`](../TrimodularIP/Structural.lean) proves
the same proposition. [Sampling](../TrimodularIP/Positive/Sampling.lean)
inserts sites greedily, avoiding bad tails from earlier sites and ordered
pairs. [Join](../TrimodularIP/Positive/Join.lean) and
[Conflict](../TrimodularIP/Positive/Conflict.lean) need only that insertion
order. [Bound](../TrimodularIP/Positive/Bound.lean) chooses budgets for one
more site than the obstruction bound. [Finite](../TrimodularIP/Positive/Finite.lean)
exposes the integral bound, site facts and finite obstruction as separate
hypotheses of `positiveGains_of_finite`.
