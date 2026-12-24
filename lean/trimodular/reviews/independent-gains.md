# Independent statement audit of Theorem 1.3 and §§9–10

**Finding.** All six numbered statements match under the standing hypotheses
of the paper. Corollary 10.2 uses an abstract tight-coordinate formulation
and Lemma 10.3 uses a uniform finite bound. Two details of the exposition
in §10 deserve clarification below. Neither affects the Lean endpoints.
This is an LLM-verified semantic comparison of the sources, without a new
build, kernel check or graph verification run.

I checked the labels against [the inventory](inventory.tsv),
[the index](../STATEMENTS.md) and [the result table](../results.tsv).
The [appendix](../../manuscripts/trimodular-ip/sections/appendix.tex)
defers earlier results including 5.4 and 8.5. It adds no numbered gain
statement. Lean names below are relative to GroupOptimization.TrimodularIP.

## 1.3 · Weight of charged circuits

[Paper](../../manuscripts/trimodular-ip/sections/introduction.tex#L221) ·
[Mass predicates](../TrimodularChallenges/Mass.lean) ·
[chargedWeight](../TrimodularIP/Structural.lean#L21)

MassRows requires all identity readings, a nonempty loose row type, all
square minors of the whole stack bounded in absolute value by one, and
3Fᵢⱼ = γⱼ + 3t with integer t and an integer row γ nonzero modulo three.
This uses an arbitrary lift of the common character. Repeated row or column
selectors contribute zero determinants. MassData includes both closed
slab intervals, nonnegativity of L on the whole cone, Lz ≤ 2 and the
strict inequality Lw > 1 for every integral slab point of residue two.
The loss is an arbitrary real linear map in finite dimension.

[positionRay_iff](../TrimodularIP/Structure/Extreme.lean#L88) identifies the
nonnegative circuit Dr with a primitive integral extreme generator r.
Identity readings give injectivity and preserve gcd, so normalization cannot
change coefficient weight. The weaker RoundingRows hypotheses there follow
by taking maximal minors. The finite weighted sum in WeightOfChargedCircuits
equals z in the original coordinates. Zero coefficients can carry arbitrary
vectors harmlessly and equal rays can occur repeatedly.
[The final deduction](../TrimodularIP/Structure/Packing.lean#L111) zeroes
uncharged weights using Packing.restrict, applies the charged packing bound
and takes max(2, ⌈B⌉₊). The natural number precedes *every* dimension, row
type, system, loss, z and decomposition. No trial parameter is assumed.
The declaration mathematicalOptimizer in Structural.lean then calls
Short.solve with this result for arbitrary rank.
That last deduction concerns a mathematical trace and correctness only.

## 9.1 · Negative gains

[Paper](../../manuscripts/trimodular-ip/sections/negative.tex#L19) ·
[Gains predicates](../TrimodularChallenges/Gains.lean) ·
[negativeGainBound](../TrimodularIP/Structural.lean#L14)

Packing uses Du ≤ Dz as in [§8](../../manuscripts/trimodular-ip/sections/rounding.tex#L17).
SignedGainBound quantifies over any designated loose row j, equivalent
to relabeling it first. Only positive-weight entries must have the specified
gain. OnSupportFace uses exactly the zeros of Du inside the cone.
The product condition with g = −2 means h ≤ 0 there. It allows residue-two
rays elsewhere on that very face. In [extract_face](../TrimodularIP/Negative/Theorem.lean)
the nonnegative count represents −h on the restricted position space.
A one-mark ray has gain −1, hence residue two and cost above one.
The [extraction](../TrimodularIP/Negative/Extraction.lean) preserves
multiplicities and supplies the batch constant 1/120. Dyadic rounding
uses height two and a uniform integral bound. The chosen face and its
marking are constructed after the bound is fixed.

## 9.2 · Reduction to nonnegative gains

[Paper](../../manuscripts/trimodular-ip/sections/negative.tex#L106) ·
[reduction_of_negative](../TrimodularIP/Negative/OneSign.lean) ·
[oneSignReduction](../TrimodularIP/Structural.lean#L16)

ReductionToNonnegativeGains is the implication from the uniform positive
bound to a uniform bound on all charged packings. The proof uses the
positive estimate only at the given data and chosen j. Thus even the
fixed-row reading of the reduction is supported by the argument.
[pure_cap](../TrimodularIP/Negative/Pure.lean) accounts for residue two
using the loss budget. With B = 2 + max(B₊, B₋),
[Pure.induction](../TrimodularIP/Negative/Induction.lean#L102) takes
C₀ = 2B and Cₖ = 6(4k Cₖ₋₁ + 3·10⁷ B). The six classes use either live
count and one of three colors. Zero-budget coordinates are allowed.
[split_weight and cover](../TrimodularIP/Negative/Cover.lean#L48) minimize
absolute cost directly at the charged load, obtaining the needed Markov
estimate without randomizing integral representatives. The split gives
mass at most 2C₃₀ and the congruence representative yields a price of
cost at most 2340C₃₀. Packing.price_cover applies this price to the original
index type, with no sign or residue restriction beyond being charged.

## 10.1 · Positive gains

[Paper](../../manuscripts/trimodular-ip/sections/positive.tex#L8) ·
[Positive.positive](../TrimodularIP/Positive/Theorem.lean) ·
[positiveGainBound](../TrimodularIP/Structural.lean#L18)

Here g = 1 gives h ≥ 0 only on the packing support face.
[family_exists](../TrimodularIP/Positive/Family.lean#L80) inherits that
sign on the retained support and obtains the site display and listed
unit lifts. The empty cheap list is handled separately. At paper line 32,
the retained weight is **at least** N − 2√N. The Lean discard estimate
uses an inequality with loss at most 2/δ.

The proof replaces sampling in probability by finite selection.
[Family.bound and parameters](../TrimodularIP/Positive/Bound.lean)
choose b and δ = b/48 from the absolute obstruction size m. For k = m+1
they satisfy k²b + k³b + kδ < 1/12. M is the nonnegative maximum of zero
and the height-one bound. Above M+1, a cheap unit fiber would leave too
much mass off its sole anchor. Each site's mass is at most one.
[Conditional failure bounds](../TrimodularIP/Positive/BadLeaves.lean)
give pair and triple allowances a = 6(formBound R + 12/(b/4)) and
c = 2(M + 12/b), respectively. [Tails.select](../TrimodularIP/Positive/Sampling.lean)
uses budget k + ka + k²c to obtain k distinct sites with a good ordering
of each pair and triple. [Context.conflict](../TrimodularIP/Positive/Conflict.lean#L62)
assembles their witnesses and listed units on a single cheap patch.
Either pair ordering refutes linkage and the triple witness refutes
joint coverage. The resulting bound max(M+1, budget) + 2/δ is independent
of the system. The intermediate convergence-in-probability claims in the
paper are bypassed in this proof of the numbered theorem.

At [paper line 383](../../manuscripts/trimodular-ip/sections/positive.tex#L383)
the lower bound s(d) ≥ 1 is premature from the displayed numerical
inequalities alone. For example s = 0, a = 3/2, t = −1 satisfies them
and violates t ≥ s/6. This is a numerical check only. The subsequent
hit inequality gives t ≥ 0, which together with the violation forces
s > 0. [Trial.pair_slope](../TrimodularIP/Positive/PairSlope.lean)
uses just s ≤ 3 to construct the patch and derives positivity after the hit.

## 10.2 · Rounding prices at a new vertex

[Paper](../../manuscripts/trimodular-ip/sections/positive.tex#L95) ·
[tangent](../TrimodularIP/Positive/Tangent.lean#L164) ·
[tangent_diverges and tangent_dominates](../TrimodularIP/Positive/Divergence.lean)

The translation uses the inward tight readings T padded with zero on
inactive rows. [chart_exists](../TrimodularIP/Positive/Chart.lean#L162)
gives injectivity and a unit image space at fractional physical vertices.
[in_space and lift_space](../TrimodularIP/Positive/Face.lean) identify
the restricted space in both directions, since fixed old positions are
zeros at v. Integral vectors there are the tight lattice in these
coordinates. A form on the image extends linearly to the ambient space,
and LatticeForm tests integrality only on the image lattice.

The old-zero loss and leaf forms are nonnegative rows supported on old
zeros. A listed leaf has binary old readings and leaf sum one. Its
transformed vector need not lie in the tangent cone. The weighted old-zero
loss is at most Lz ≤ 2. [Trial.reduce](../TrimodularIP/Positive/Delete.lean)
checks these facts and converts deletion into a single smaller old support
containing v, restricting the original packing to survivors. Nonnegativity
holds for all surviving tangent directions. The abstract finite estimate
is ε times the input weight minus C times the cost bound.

The filter theorems require initially diverging leaf weight, as used in
the paper's proof, and fixed C ≥ 0 and 0 < ε ≤ 1. Row and term types,
spaces, old sets, prices and forms may vary. Deletion can vary by instance.
For t ≥ s the lattice hypothesis applies to t − s, as required by the
corollary's first sentence. The inequality alone would not supply it.

## 10.3 · Excluding a cheap vertex of height one

[Paper](../../manuscripts/trimodular-ip/sections/positive.tex#L138) ·
[HeightData](../TrimodularIP/Positive/Bridge.lean#L21) ·
[HeightOne](../TrimodularIP/Positive/HeightOne.lean) ·
[positiveHeightOne](../TrimodularIP/Structural.lean#L12)

Display requires the gain equality on the linear space with positions
outside S fixed to zero. On the original support this follows from the
face equality by perturbing its positive support point in either direction,
and it persists on further restrictions. A vertex of this position face
is a slab vertex because both endpoints of any midpoint decomposition
must vanish on all fixed positions. Leaf zeros and gain one force at least
one anchor. At most two are allowed, Lv < 1/12 is strict, and nonpositive
anchor-sum variation says exactly t ≥ 0. [height_chart](../TrimodularIP/Positive/Singleton.lean#L18)
derives denominator three from exclusion and the physical loose reading
2/3. HeightData.toHeight obtains lattice integrality from leaf sum minus
gain and gives the signed bounds 2 and 3. Listed terms have gain one
and vanish off S and on anchors. [HeightData.group](../TrimodularIP/Positive/Localize.lean#L56)
and HeightData.extracts provide height-one dyadic extraction with constant
1/1728 for multisets. The resulting single real bound precedes all data,
so varying dimensions and vertices cannot yield diverging leaf weight.

## Closure of conditional reviews

The PARTIAL entries in the rays, negative, positive, reps5, reps7 and timing
reviews concern intermediate declarations. [Negative.Applied](../TrimodularIP/Negative/Applied.lean)
supplies the marked switch and representative. [Geometry](../TrimodularIP/Geometry.lean)
uses the [six-hit, mask and gap consequences](../TrimodularIP/Positive/TripleRead.lean)
and [Obstruction.finite](../TrimodularIP/Obstruction/Finite.lean).
[anchors_of_finite](../TrimodularIP/Positive/Finite.lean) transfers those
local projection bounds without imposing global minimality on patches.
[Caps.integral](../TrimodularIP/Caps/Integral.lean) obtains its uniform
bound from linkage and complete caps. [Structural](../TrimodularIP/Structural.lean)
supplies it to both branches and applies 9.2 to 10.1 for 1.3.
No earlier conditional proof obligation remains as an extra hypothesis
of these endpoints.
