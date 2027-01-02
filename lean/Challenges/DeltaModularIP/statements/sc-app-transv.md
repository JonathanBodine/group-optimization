## Appendix P. Proof of the transversal theorem

The names in the signatures use the namespace `GroupOptimization.DeltaModularIP.Transversal`.
The Note column lists related declarations, using `PolyHit` for `GroupOptimization.DeltaModularIP.Shared.PolyHit`.
The `PolyHit` cost and reward functions are rational-valued. The statements here use real values.
Equation (P.3) gives two hypotheses of Proposition P.3. The proof of Theorem 14.1
verifies both for `a = 1 − P₁^(p − 1)`. Definition P.4 describes blocks.
Neither item has a separate proof obligation.

Lemma P.2 includes `d = 0`. The unique empty tuple retains the given nonzero
value of the form, and there are no coordinate costs to bound.

Lemma P.5 asserts the existence of uniform constants. Proposition P.3 bounds
`τ` uniformly, so the existential statement allows a threshold above every attainable
value of `τ`. The `manyBlocks` challenge fixes the constants from the proof.
For each valid bound at degree `d − 1`, the library induction starts with `oneBlock`
and applies `manyBlocksStep` for `k = 1, …, m − 1`. This step allows any valid
one-block and k-block bounds with positive thresholds.
The library derives the existential corollary `manyBlocksExists` from
`manyBlocks`. The recurrence fixes the thresholds, but does not establish
that an instance reaches them. For example, with no secondary tests and
`p = 2`, `d = m = 1`, the step with `e = e₁ = 3` and `q = q₁ = 4` gives
threshold 22, whereas `τ ≤ 1`. The separate construction challenges below
can be exercised independently of these threshold implications.

In Lemma P.6, if every positive set passes the secondary tests, (P.3) makes
`1 − a` equal to one at the empty set and zero on all positive sets. Lemma 14.2
gives `τ ≤ d`. The first prime in Lemma 14.4 already gives
`d < 1 + (p − 1) d 2^d ≤ n₀ ≤ e₁ ≤ eₘ`. Thus none of these thresholds can be
reached in this case, which includes having no secondary tests.
If no positive set passes all the secondary tests, replacing `a` by zero
preserves (P.3) and gives admissible data of degree `d − 1` with the same
positive sets. Hence `τ ≤ ϱ < n₀ + ϱ = e₁` in this case too.

If positivity is upward closed in `L`, the maximal passing up-set of Lemma P.6
also gives `τ < n₀`. Its union of classes `B` has `a(B) = 0` and passes, so (P.3)
rules out a positive subset of `B`. The fewer than `n₀` vertices chosen from
the maximal omitted profiles therefore meet every minimal positive set.

The threshold in Lemma P.6 can also be out of reach with active secondary tests.
For `p = 7`, `p₂ = 2` and `d = d₂ = 1`, Lemma 14.2 gives a degree-zero bound `ϱ = 1`,
so Lemma 14.4 gives `n₀ = 195` and `e₁ = 196`. The additive label
`(a(S), P₂(S) − P₂(∅))` cannot vanish on a positive set by (P.3). The bound
in Section 14.2 gives `τ ≤ 12(14 − 1) = 156`. For fixed parameters the growing
thresholds `eₘ` eventually exceed the uniform bound of Proposition P.3.

The `maximalPassingUpSet` challenge isolates the first construction in Lemma P.6
without a lower bound on `τ`. Maximality is among all up-sets with primary value
zero and nonzero secondary values. If `n` profiles are maximal among the omitted
ones, Lemma 14.4 gives `n < n₀`. Intersecting with their `Nᵤ` in (P.2) gives
`𝔉(B) ≥ −nM`. The chosen vertices represent these profiles once each and meet
every minimal positive set that is not contained in `B`.

For example, on the full powerset of three vertices with bits `x,y,z`, take
`𝔉 = x(2y + 2z − 1)`, `a = y + z` over `𝔽₂` and `P₂ = 1 + x − y − z` over `𝔽₃`.
The minimal positive sets are `{x,y}` and `{x,z}`. Both pass and have `a = 1`,
while the full set fails the secondary test. The unique maximal passing up-set
has `B = {x}`. Requiring `P₂(B) = P₂(∅)` would leave only the empty up-set,
since `P₂({x}) = 2` and `P₂(∅) = 1`. Here `y,z` represent the two maximal
omitted profiles, `2 < n₀ = 27`, `𝔉(B) = −1`, `M = 3` and `τ = 1`.

The challenge `oneBlockFromProfileCount` uses the actual number `n` of maximal
omitted profiles of a given maximal passing up-set. If the degree-`d` coefficients
vanished, the degree-`d − 1` bound would give at most `ϱ` more representatives
meeting all minimal positive sets in `B`. Thus `τ > n + ϱ` forces a nonzero
coefficient in (P.4). The loss bound below and `𝔉(B) ≥ −nM` give a block
in this same `B` with constant `n + binom(d, 2) + d`.

For example, use the full powerset on bits `x₁,…,x₅,v,w,z,t`, with `r = ∑ xᵢ`.
Take `𝔉 = r − 5(v + w + z + t) + 11(v + w)(z + t)`, `a = r + v` over `𝔽₂`
and `P₂ = (1 − z)(1 − t)(r − 2)(r − 4)` over `𝔽₇`. Passing positive sets
have `v = w = z = t = 0` and odd `r`. The minimal positive sets are the
five singleton `xᵢ` and the four pairs joining `{v,w}` to `{z,t}`. Hence
`τ = 7` and the nine profiles are incomparable. Taking every vertex except
`z,t` gives a maximal passing up-set with `n = 2`. At degree zero, (P.3)
forces all positive sets to fail `P₂`, so Lemma 14.2 gives `ϱ = 4`.
Here `7 > 2 + 4` and each singleton profile of an `xᵢ` has `θ = 1`.
This exercises the profile-count construction. The full one-block
threshold in this example is `e₁ = 29,600,588,229`, far above seven.

The separate challenge `oneBlockFromAntichain` starts with a passing up-set and
an antichain of `d` profiles with `θ ≠ 0`. It bounds the loss from `𝔉(B)` under
every prescribed removal without assuming a lower bound on `τ`.
`oneBlockFromAntichain` applies `oneBlock_aux_activeCones` to the nonzero
top-degree difference on the chosen profile classes. It obtains a cone in
each slot on which the multilinear value remains nonzero. The
removal inequality is for the original real-valued reward `𝔉` and its maximum.

For example, split six vertices into three pairs. On the full powerset
let the reward count the triples in a set that take one vertex from each pair.
Over `𝔽₂` take `a` to be the sum of `x + y − xy` over the three pairs of bits,
with no secondary tests. Each positive set meets all three pairs, so `a = 1`
there. The six profiles are incomparable. For the union `B` of two pairs,
the profiles in `B` form a passing up-set with `a(B) = 0`. Either pair gives
an antichain with `θ = 1` and two singleton slots with `T = 1` and empty
common part. Every removal leaves reward zero. Here `τ = 2` and `n₀ = 9`.

For an example with a loss, take the full powerset on four vertices with
membership bits `x,y,z,w`. Set `𝔉 = 2xy − (x + y) + 2(x + y)(z + w)`,
`a = x + y` over `𝔽₂` and `P₂ = (1 − z)(1 − w) + x − y` over `𝔽₃`.
The minimal positive sets are the four pairs meeting both `{x,y}` and `{z,w}`,
so the four profiles are incomparable. On positive sets `P₂ = x − y`, so
passing implies `a = 1`. The profiles of `x,y` give a passing up-set with
`B = {x,y}` and `a(B) = 0`. The profile of `x` alone has `θ = 1`. Taking
the slot `{x}` and empty common part gives `T = 1`, and removing the slot
lowers the reward from 0 to −1.

The coefficient identity (P.4) in the proof of Lemma P.6 holds for every passing
up-set. Lemma P.8 and equations (P.5) and (P.6) allow any positive threshold `e`
for the least-maximum deletion and any `q : ℕ` for which the blocks are admissible
there. Equation (P.5) is also part of the conclusion of Lemma P.8.

The challenge `secondInstanceTransversal` uses the blocks in the chosen
deletion and one vertex per slot. It assumes neither uniform block bound.
Given fewer than `e₁` additional vertices, Lemma P.7 with `t = q + 2` gives
a set avoiding them and `Ξ` whose reward exceeds the charge `b`.

For example, on the full powerset of `x,y₁,…,y₄,u,v`, take `𝔉 = x + 2∑ yᵢ`,
`a = x + u − v` over `𝔽₃` and `P₂ = (1 + u + v)∏(1 − yᵢ)` over `𝔽₂`.
For `e = 1`, deleting all four `yᵢ` gives the least maximum `M = 1`.
Use `B = {u,v}`, common part `{v}`, slot `{u}`, `Ξ = {u}` and `q = 0`.
For `e₁ = 2` the required threshold is `2 + 1 + 2 = 5 = τ`. After deleting
`Ξ` and charging one on nonempty sets, the positive sets are exactly those
containing some `yᵢ`, so the new transversal number is four.

`glueBlocks` starts with the estimates of Lemma P.8 and a block in the second
instance of Section P.6. It requires the specified blocks in `B ∪ S` with
the recurrence's removal constant, independently of `τ ≥ eₘ₊₁`. Setting the
bits of `B` to one sends each monomial indexed by `I ∪ J`, with `I` disjoint
from `B` and `J ⊆ B`, to the monomial indexed by `I`.

For a gluing example where the overlap affects `T`, use the full powerset on
`{x,y,u,v,w,z}`, writing the same letters for membership bits. Take
`𝔉 = x + 2y`, `a = x + u − v + w − z` over `𝔽₃` and
`P₂ = (1 + y)(1 + u + v)(1 + w + z)` over `𝔽₂`. A positive set that passes
has `y = 0`, `x = 1`, `u = v` and `w = z`, so `a = 1`.
At `e = 1` deleting `X = {y}` gives the least maximum `M = 1`. In `B = {u,v}`
take common part `{v}`, slot `{u}`, `q = 0` and `Ξ = {u}`. Then `b = 1`.
The second instance has maximum 2, primary polynomial `x + w − z` and
secondary test `(1 + y)(1 + w + z)`. In `S = {v,w,z}` take common part `{z}`
and slot `{v,w}`. Every prescribed removal leaves reward at least −1 in
the second instance, so `q₁ = 1` suffices. The slot has `T′ = 1` but `T = 0`.
Keeping the first slot `{u}` gives `h₁ = 1` and each shrunken removal costs 1.
In `glueBlocks`, shrinking removes `v` from the first common part and
subtracting `B` leaves the second slot `{w}` with `T = 1`. All prescribed
removals from `B ∪ S` leave reward zero. This example has `τ = 2` and
exercises gluing independently of the threshold in Lemma P.5.

| Statement | Declaration | Status | Note | Challenge |
|---|---|---|---|---|
| **Equation (P.1)**<br>Deletion<br>`eq:app-transv:del` | `GroupOptimization.DeltaModularIP.transversalAfterDeletion`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L48) | proof in source | `PolyHit.Large.restrict`<br>`PolyHit.Large.restrict` | [Statement](../Lemmas/TransversalTheorem.lean#L246) · [Configuration](../Lemmas/TransversalTheorem/TransversalAfterDeletion.json) |
| **Equation (P.2)**<br>Two inequalities<br>`eq:app-transv:meet` | `GroupOptimization.DeltaModularIP.intersectionAndUnionRewards`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L64) | proved (library source) | `PolyHit.Reward.sup`<br>`PolyHit.Reward.glue`<br>`GroupOptimization.Positive.Supermodular.reward` | [Statement](../Lemmas/TransversalTheorem.lean#L253) · [Configuration](../Lemmas/TransversalTheorem/IntersectionAndUnionRewards.json) |
| **Lemma P.1**<br>Classes of cheap sets<br>`lem:app-transv:span` | `GroupOptimization.DeltaModularIP.classesOfCheapSets`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L101) | proved (library source) | `PolyHit.classSpan`<br>`GroupOptimization.DeltaModularIP.Shared.PolyHit.classSpan` | [Statement](../Lemmas/TransversalTheorem.lean#L262) · [Configuration](../Lemmas/TransversalTheorem/ClassesOfCheapSets.json) |
| **Lemma P.2**<br>Protecting a multilinear value<br>`lem:app-transv:protect` | `GroupOptimization.DeltaModularIP.protectingAMultilinearValue`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L303) | proved (library source) | `PolyHit.protectValue`<br>`GroupOptimization.DeltaModularIP.Shared.PolyHit.protectValue` | [Statement](../Lemmas/TransversalTheorem.lean#L276) · [Configuration](../Lemmas/TransversalTheorem/ProtectingAMultilinearValue.json) |
| **Proposition P.3**<br>Primary test<br>`prop:app-transv:primary` | `GroupOptimization.DeltaModularIP.primaryTest`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L427) | proved (library source) | `PolyHit.coprimeEscape`<br>`PolyHit.Escape`<br>`PolyHit.polynomialHits` | [Statement](../Lemmas/TransversalTheorem.lean#L293) · [Configuration](../Lemmas/TransversalTheorem/PrimaryTest.json) |
| **Equation (P.3)**<br>Primary test condition<br>`eq:app-transv:star` | `GroupOptimization.DeltaModularIP.Transversal.Admissible`<br>[TransversalTheorem.lean](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean)<br>`vanishes : value D.a ∅ = 0`<br>`detects : ∀ S ∈ D.L, 0 < D.𝔉 S → D.Passes S → value D.a S = 1` | Hypothesis of Proposition P.3 | `Admissible.vanishes` and `Admissible.detects` enter `primaryTest` through `PrimaryBound`. | [`Lemmas/TransversalTheorem.lean`](../Lemmas/TransversalTheorem.lean) |
| **Definition P.4**<br>Blocks<br>`def:app-transv:blocks` | `GroupOptimization.DeltaModularIP.Transversal.AdmissibleBlocks`<br>[TransversalTheorem.lean](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean)<br>`AdmissibleBlocks {E : Type} [DecidableEq E] {d m : ℕ} {params : Parameters}`<br>`[Fintype E] (D : TestData E params) (B : Finset E)`<br>`(A : Fin m → Block E d) (q : ℝ) : Prop` | Definition | `PolyHit.Tile`<br>`PolyHit.Tile.Good`<br>`PolyHit.Tile.Offers`<br>`PolyHit.Stock` | [`Lemmas/TransversalTheorem.lean`](../Lemmas/TransversalTheorem.lean) |
| **Lemma P.5**<br>Many blocks<br>`lem:app-transv:blocks` | `GroupOptimization.DeltaModularIP.manyBlocks`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L2352) | proved (library source) | Induction from `oneBlock` and `manyBlocksStep` with the constants of Section P.6. | [Statement](../Lemmas/TransversalTheorem.lean#L300) · [Configuration](../Lemmas/TransversalTheorem/ManyBlocks.json) |
| **Lemma P.6**<br>One block<br>`lem:app-transv:one` | `GroupOptimization.DeltaModularIP.oneBlock`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L1423) | proved (library source) | `PolyHit.firstBlock`<br>`GroupOptimization.DeltaModularIP.Shared.PolyHit.firstBlock`<br>`PolyHit.maximalUp`<br>`PolyHit.activeTile` | [Statement](../Lemmas/TransversalTheorem.lean#L317) · [Configuration](../Lemmas/TransversalTheorem/OneBlock.json) |
| **Lemma P.6 (maximal passing up-set)**<br>Representatives of the maximal omitted profiles<br>`lem:app-transv:one` | `GroupOptimization.DeltaModularIP.maximalPassingUpSet`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L1094) | proved (library source) | Lemma 14.4 bounds the number of maximal omitted profiles. Equation (P.2) bounds the loss from intersecting with their `Nᵤ`. | [Statement](../Lemmas/TransversalTheorem.lean#L326) · [Configuration](../Lemmas/TransversalTheorem/MaximalPassingUpSet.json) |
| **Equation (P.4)**<br>Top-degree coefficient on up-sets<br>`eq:app-transv:coef` | `GroupOptimization.DeltaModularIP.reducedCoeffEqTheta`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L926) | proved (library source) | `TestData.reducedCoeff`<br>`TestData.θ`<br>`PolyHit.profileDegree` | [Statement](../Lemmas/TransversalTheorem.lean#L341) · [Configuration](../Lemmas/TransversalTheorem/ReducedCoeffEqTheta.json) |
| **Lemma P.6 (degree reduction)**<br>A block from the number of maximal omitted profiles<br>`lem:app-transv:one` | `GroupOptimization.DeltaModularIP.oneBlockFromProfileCount`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L1329) | proof in source | The representatives in lines 175–178 and the degree reduction in lines 200–207 give a nonzero coefficient at the actual count `n`. The block construction uses (P.4) and (P.2). | [Statement](../Lemmas/TransversalTheorem.lean#L352) · [Configuration](../Lemmas/TransversalTheorem/OneBlockFromProfileCount.json) |
| **Lemma P.6 (block construction)**<br>Block from an antichain<br>`lem:app-transv:one` | `GroupOptimization.DeltaModularIP.oneBlockFromAntichain`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L1219) | proved (library source) | The proof uses the nonzero coefficient in (P.4) and at most `binom(d, 2) + d` intersections in (P.2). | [Statement](../Lemmas/TransversalTheorem.lean#L371) · [Configuration](../Lemmas/TransversalTheorem/OneBlockFromAntichain.json) |
| **Lemma P.7**<br>Large rewards after deletion<br>`lem:app-transv:large` | `GroupOptimization.DeltaModularIP.largeRewardsAfterDeletion`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L1447) | proof in source | `PolyHit.Large.restrict`<br>`GroupOptimization.Positive.Local.Scale.high`<br>`PolyHit.scaleHit`<br>`PolyHit.Large.restrict` | [Statement](../Lemmas/TransversalTheorem.lean#L384) · [Configuration](../Lemmas/TransversalTheorem/LargeRewardsAfterDeletion.json) |
| **Lemma P.8**<br>Shrinking the blocks<br>`lem:app-transv:shrink` | `GroupOptimization.DeltaModularIP.shrinkingTheBlocks`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L1763) | proved (library source) | `PolyHit.shrinkTile`<br>`PolyHit.shrinkStock`<br>`PolyHit.protectValue` | [Statement](../Lemmas/TransversalTheorem.lean#L396) · [Configuration](../Lemmas/TransversalTheorem/ShrinkingTheBlocks.json) |
| **Equation (P.5)**<br>Sum of removal costs<br>`eq:app-transv:sum` | `GroupOptimization.DeltaModularIP.sumOfRemovalCosts`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L1837) | proved (library source) | `PolyHit.removalSum`<br>`GroupOptimization.DeltaModularIP.Shared.PolyHit.removalSum` | [Statement](../Lemmas/TransversalTheorem.lean#L408) · [Configuration](../Lemmas/TransversalTheorem/SumOfRemovalCosts.json) |
| **Equation (P.6)**<br>Cost of a prescribed removal<br>`eq:app-transv:cost` | `GroupOptimization.DeltaModularIP.costOfPrescribedRemoval`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L1852) | proved (library source) | `PolyHit.removalUnion`<br>`GroupOptimization.DeltaModularIP.Shared.PolyHit.removalUnion`<br>`PolyHit.TileCost.Paid.union` | [Statement](../Lemmas/TransversalTheorem.lean#L421) · [Configuration](../Lemmas/TransversalTheorem/CostOfPrescribedRemoval.json) |
| **Lemma P.5 (induction step)**<br>Adding one block<br>`lem:app-transv:blocks` | `GroupOptimization.DeltaModularIP.manyBlocksStep`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L2320) | proved (library source) | Section P.6 applies the m-block bound to the deletion and the one-block bound to the second instance. The recurrence works for any such bounds with positive thresholds. | [Statement](../Lemmas/TransversalTheorem.lean#L440) · [Configuration](../Lemmas/TransversalTheorem/ManyBlocksStep.json) |
| **Lemma P.5 (second instance)**<br>Lower bound after deleting Ξ and charging b<br>`lem:app-transv:blocks` | `GroupOptimization.DeltaModularIP.secondInstanceTransversal`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L2307) | proved (library source) | Lemma P.7 with `t = q + 2` gives the bound without the one-block or m-block induction hypothesis. | [Statement](../Lemmas/TransversalTheorem.lean#L452) · [Configuration](../Lemmas/TransversalTheorem/SecondInstanceTransversal.json) |
| **Lemma P.5 (gluing)**<br>Gluing the shrunken blocks to the new block<br>`lem:app-transv:blocks` | `GroupOptimization.DeltaModularIP.glueBlocks`<br>[Proof](../../../GroupOptimization/DeltaModularIP/TransversalTheorem.lean#L2080) | proved (library source) | Section P.6 fixes the bits of `B` to one, removes `B` from the last block and applies (P.5), (P.6) and (P.2) to all simultaneous removals. | [Statement](../Lemmas/TransversalTheorem.lean#L466) · [Configuration](../Lemmas/TransversalTheorem/GlueBlocks.json) |
