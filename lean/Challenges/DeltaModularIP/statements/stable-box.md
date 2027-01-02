## Sections 15–18. Stable sets, potentials, splitting and box optimization

The signatures use `GroupOptimization.DeltaModularIP.StableBox`. Equations (15.1),
(15.2), (18.1) and (18.2) have separate challenges. Equation (16.1) defines a
hypothesis of Theorem 16.1. Theorem C has its own top-level challenge.

Appendix Q.1 uses the first conclusion of [Lemma 15.1](../Lemmas/StableSetsAndBoxOptimization.lean).
Both use [`BlocksPositiveSets`](../Shared/Tests.lean). Appendix Q.1’s
[`BlockingBound`](../Lemmas/StableSetsSplittingAndBoxOptimization.lean)
also requires a positive bound, so c + 1 works for any witness c of the lemma.
The second conclusion follows by taking all subsets and 𝔉(X) = |X|, since
the blocking set must then meet every singleton.

For Theorem 15.2 and (15.1), the [challenge](../Lemmas/StableSetsAndBoxOptimization.lean)
and the [library](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/Common.lean)
both require `(P.total : ℝ) = θ H w` in `Certificate`. The returned packing uses
at most n pieces. The maximum in (15.2) ranges over all feasible packings.
The same packing works for every maximum-weight stable set S because the
packing depends only on H and w, and Claim 15.A uses only w(S) = α_w(H).
The layered flow construction for (15.2) needs only positive weights
and saturating edge masses. The bound q enters the gap estimate.

Section 17 assigns width −∞ to the empty set. In Lemmas 17.4 and 17.7,
[`WidthAtLeast K r`](../Lemmas/StableSetsAndBoxOptimization.lean)
means `K.Nonempty ∧ r ≤ finiteWidth K`. In Lemma 17.4 the hull is nonempty
exactly when its generating set is. Lemma 17.7 tests the residue hull itself.
Both thresholds vanish in dimension zero, where every nonempty polytope
has width zero. In positive dimension, clearing vertex denominators shows
that the infimum defining [`finiteWidth`](../Lemmas/StableSetsAndBoxOptimization.lean)
is attained for a nonempty rational polytope. The level polytopes in Lemma 17.5
and Theorems 17.10–17.11 contain zero.

In Lemma 17.7, `SplittingBound` requires B ≥ 1.
Since l ≥ 1 as well, the denominator lS in η = (S + 1)/(lS) is positive.

Theorem 18.2 receives the TU blocks, terminal signs and a mask repeating
the presence bits for graph traversal. Corollary 1.4 starts with
[`Box.problemInput`](../Optimization.lean), which contains the space
presentation, finite endpoint mask and box data. Preparation computes the
terminal signs and masks as part of [`Slices.output`](../Shared/Slices.lean).
The solver receives them with each slice request.

Equation (16.1) tests the root inequalities on the domain where the cheapest
cost is finite. Both steps must be nonzero unit transfers, and all four
arguments must lie in that domain.

In Claim 18.A, the two lattice bases give k₀ = dim R − dim Z ≤ h. Lemma 2.3
gives gcd one for the maximal minors of the stacked basis and μ(Zᗮ) = μ(Z),
so each such minor has absolute value at most D. Signed copies preserve
rank and this bound. Lemmas 18.3 and 18.4 give a TU section. Cramer's rule
and Theorem 17.11(ii) then give the rounding required by Lemma 17.9.
Thus splitting holds for any such extension with k₀ ≥ 1. To bound the
number of pricing levels, Theorem C uses μ(R) ≤ 2^q from Lemma 18.1
and chooses short rows by Lemma 2.7 with the common bound max(D, 2^q).

Section 18.5 proves Corollary 1.4. Narrowing can report infeasibility as in
Lemma 2.8. The slices share one `EdgeSum` presentation of R and one matrix F.
A lone false bit reports infeasibility. A true tag precedes the slice data.
The challenge and library use
[`Slices.chargedRequest`](../Lemmas/StableSetsAndBoxOptimization.lean).
Each query incurs [`Slices.argumentCost`](../Shared/Slices.lean) for assembling the
solver input, the cost of the oracle-free run and the request and reply charge.
Only linear optimizations count toward the limit |FX| + m for a slice with
least modulus m. The older
[`Slices.request`](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/Common.lean)
omits assembly and is unused in the corollary.

Theorem 16.1 uses [`Potentials.systemInput`](../Lemmas/StableSetsAndBoxOptimization.lean).
It shares [`Readings.systemInput`](../Lemmas/StableSetsAndBoxOptimization.lean)
with Theorem 15.4. Both encode an absent lower bound as two false bits.
In the library, Theorem 15.4 constructs the zero register for
[`Readings.input`](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/Common.lean)
during preprocessing. The older
[`Potentials.input`](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/Common.lean)
also uses a zero register for each missing bound. Theorem 16.1 has upper
bounds only and takes its input through `Potentials.systemInput`.

For rational linear costs in Theorem 16.1, scale both the linear and
option costs by the product of the positive denominators. If their bit
lengths sum to b, the product uses at most b + 1 bits. Scaling preserves
the cheapest options, the root inequalities (16.1) and all minimizers
for each label.

Equation (18.1) holds for every integral x because the box minimum is
the sum of the coordinatewise endpoint minima. For x ∈ [ℓ,u], each
xᵢ − ℓᵢ lies between 0 and Q − 2, so the low n digits of a(x) − 1
in base Q recover x − ℓ.

In the challenge for Proposition 18.5 the program receives neither the counters
nor the promised modulus M. The same program must meet both call budgets.
Every queried modulus is at most M. The proof tries consecutive moduli from
one and the mixture hypothesis guarantees success by M.
[`withOracle`](../Algorithms.lean) requires success for every legal reply.
[`pricingOracle`](../Lemmas/StableSetsAndBoxOptimization.lean)
counts optimizations and membership tests separately.
[`PricingOperations`](../Algorithms.lean) counts
arithmetic on every such run, even when different replies yield the same output.
Both counts share the control rules of [`OperationCount`](../Algorithms.lean).
Pricing uses [`Interface.Operations`](../Algorithms.lean) for single instructions
and [`pricingControl`](../Algorithms.lean) to expose the steps inside
composite code. A request counts toward its call budget and word charge
and adds zero to the arithmetic count.

Write Npr = n + |FX| + m + k₀ + 2, with m the least successful modulus j*.
The arithmetic bound is Npr^(k₀ + c).
[`PricingWordBound`](../Lemmas/StableSetsAndBoxOptimization.lean)
limits each value to Npr^d words, even when the program later discards it.
An index i costs i + 1 words. Since |FX| is at most the number of integral points
in the input box, the binary length of i is polynomial in the input length and
log(m + 1). The total charge is at most (Npr^(k₀ + 1) + 2)^d. The arithmetic
overhead c, word exponent d and degree e of the register bound are independent
of k₀. The search can enumerate square systems using a tuple of at most k₀ + 1
row indices, each bounded by 1 + |FX|. It need only keep the best feasible
solution seen so far alongside the system being tested.

Proposition 18.5 permits arbitrary bounded sets given by oracles.

| Statement | Declaration | Status | Note | Challenge |
|---|---|---|---|---|
| **Corollary 1.4**<br>Least-modulus pricing for the box problem<br>`cor:box:pricing` | `GroupOptimization.DeltaModularIP.StableBox.leastModulusPricingForBoxProblem`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/BoxOptimization/LeastModulusPricingForBoxProblem.lean#L1667) | proved (library source) | — | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L1056) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/LeastModulusPricingForBoxProblem.json) |
| **Lemma 15.1**<br>Blocking positive sets by few elements<br>`lem:stable:block` | `GroupOptimization.DeltaModularIP.StableBox.blockingPositiveSets`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/StableSets/BlockingPositiveSets.lean#L102) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.PolyHit.polynomialHits`<br>`GroupOptimization.DeltaModularIP.Shared.PolyHit.localDegree`<br>`GroupOptimization.DeltaModularIP.Shared.PolyHit.Degree.sum` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L42) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/BlockingPositiveSets.json) |
| **Theorem 15.2**<br>Stable sets with a packing certificate<br>`thm:stable:packing` | `GroupOptimization.DeltaModularIP.StableBox.stableSetsWithPackingCertificate`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/StableSets/StableSetsWithPackingCertificate.lean#L1224) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Stable.ordinary`<br>`GroupOptimization.DeltaModularIP.Shared.Stable.weightedGap` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L102) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/StableSetsWithPackingCertificate.json) |
| **Equation (15.1)**<br>Packing certificate<br>`eq:stable:cert` | `GroupOptimization.DeltaModularIP.StableBox.packingCertificate`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/StableSets/PackingCertificate.lean#L21) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Stable.paidGap`<br>`GroupOptimization.DeltaModularIP.Shared.Stable.weightedGap` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L117) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/PackingCertificate.json) |
| **Equation (15.2)**<br>Odd-cycle packing linear program<br>`eq:stable:lp` | `GroupOptimization.DeltaModularIP.StableBox.oddCyclePackingLP`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/StableSets/OddCyclePackingLP.lean#L21) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP.model`<br>`GroupOptimization.DeltaModularIP.Shared.Stable.validModel`<br>`GroupOptimization.DeltaModularIP.Shared.Stable.routed` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L126) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/OddCyclePackingLP.json) |
| **Claim 15.A**<br>Gap bound by carving<br>`clm:stable:carve` | `GroupOptimization.DeltaModularIP.StableBox.stableSetGap`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/StableSets/StableSetGap.lean#L21) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Stable.weightedGap` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L134) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/StableSetGap.json) |
| **Theorem 15.3**<br>Simultaneous lists of stable sets<br>`thm:stable:lists` | `GroupOptimization.DeltaModularIP.StableBox.simultaneousStableSets`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/StableSets/SimultaneousStableSets.lean#L23) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial.catalogueCode`<br>`GroupOptimization.DeltaModularIP.Shared.Stable.Polynomial.pricing` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L181) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/SimultaneousStableSets.json) |
| **Theorem 15.4**<br>Two-variable systems with group-valued labels<br>`thm:stable:pairs` | `GroupOptimization.DeltaModularIP.StableBox.twoVariableSystems`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/StableSets/TwoVariableSystems.lean#L883) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Stable.Box.pricing` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L220) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/TwoVariableSystems.json) |
| **Theorem 16.1**<br>Potentials with tables on signed graphs<br>`thm:pot:potentials` | `GroupOptimization.DeltaModularIP.StableBox.potentialsWithTablesStrong`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/Potentials/PotentialsWithTablesStrong.lean#L1476) | proved (library source) | Both Theorems 15.4 and 16.1 use `Readings.systemInput`. An absent lower bound carries two false bits.<br>`GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.FarmPricing`<br>`GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.farmPricing` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L328) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/PotentialsWithTables.json) |
| **Equation (16.1)**<br>Root inequalities<br>`eq:pot:root` | `GroupOptimization.DeltaModularIP.StableBox.RootInequalities`<br>[RootInequalities.lean](../Shared/RootInequalities.lean)<br>`def RootInequalities (f : Triple → WithTop ℚ) : Prop` | Part of Theorem 16.1 |  | — |
| **Theorem 16.2**<br>Balances with tables on signed graphs<br>`thm:pot:balances` | `GroupOptimization.DeltaModularIP.StableBox.balancesWithTables`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/Potentials/BalancesWithTables.lean#L1961) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Flow.TablePricing`<br>`GroupOptimization.DeltaModularIP.Shared.Flow.tablePricing` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L377) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/BalancesWithTables.json) |
| **Lemma 17.1**<br>TU systems on subtrees<br>`lem:split:subtree` | `GroupOptimization.DeltaModularIP.StableBox.tuSystemsOnSubtrees`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsSplittingAndBoxOptimization.lean#L863) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Packing.jointSystem`<br>`GroupOptimization.DeltaModularIP.Shared.Packing.signedExtension` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L421) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/TuSystemsOnSubtrees.json) |
| **Theorem 17.2**<br>Fractional packing of positive circuits<br>`thm:split:circuits` | `GroupOptimization.DeltaModularIP.StableBox.fractionalPackingOfPositiveCircuits`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/FractionalPacking/FractionalPackingOfPositiveCircuits.lean#L16) | proof in source | `GroupOptimization.DeltaModularIP.Shared.Gain.PositivePacking`<br>`GroupOptimization.DeltaModularIP.Shared.Cap.exists_presentation_submatrix`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.positive_subcircuit`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.int_combined_kernel_mono`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.real_kernel_mono`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.packed_words`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.positivePacking` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L441) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/FractionalPackingOfPositiveCircuits.json) |
| **Theorem 17.3**<br>Fractional packing of words with labels outside a subgroup<br>`thm:split:words` | `GroupOptimization.DeltaModularIP.StableBox.fractionalPackingOfWords`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/FractionalPacking/FractionalPackingOfWords.lean#L2270) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Gain.CenteredPacking`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.centeredPacking` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L456) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/FractionalPackingOfWords.json) |
| **Lemma 17.4**<br>Integer points in wide rational polytopes<br>`lem:split:flat` | `GroupOptimization.DeltaModularIP.StableBox.integerPointsInWidePolytopes`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/FractionalPacking/IntegerPointsInWidePolytopes.lean#L18) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Gain.Flatness`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.flatness` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L488) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/IntegerPointsInWidePolytopes.json) |
| **Lemma 17.5**<br>Large width forces a marked packing<br>`lem:split:width` | `GroupOptimization.DeltaModularIP.StableBox.largeWidthForcesMarkedPacking`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/FractionalPacking/LargeWidthForcesMarkedPacking.lean#L495) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Gain.markedWidth` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L512) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/LargeWidthForcesMarkedPacking.json) |
| **Lemma 17.6**<br>Interpolation from bounded splitting<br>`lem:split:interp` | `GroupOptimization.DeltaModularIP.StableBox.interpolationFromSplitting`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/FractionalPacking/InterpolationFromSplitting.lean#L37) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Gain.interpolation` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L546) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/InterpolationFromSplitting.json) |
| **Lemma 17.7**<br>Interpolation in a wide residue class<br>`lem:split:interior` | `GroupOptimization.DeltaModularIP.StableBox.interpolationInWideResidueClass`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/FractionalPacking/InterpolationInWideResidueClass.lean#L48) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Gain.gridInterpolation`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.flatHits`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.InteriorRecovery`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.interiorRecovery` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L565) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/InterpolationInWideResidueClass.json) |
| **Lemma 17.8**<br>Splitting from rounding on longest partitions<br>`lem:split:tests` | `GroupOptimization.DeltaModularIP.StableBox.splittingFromLongestPartitions`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/FractionalPacking/SplittingFromLongestPartitions.lean#L65) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Gain.unionReduction`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.classReduction` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L612) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/SplittingFromLongestPartitions.json) |
| **Lemma 17.9**<br>Splitting from rounding on signed copies<br>`lem:split:copies` | `GroupOptimization.DeltaModularIP.StableBox.splittingFromSignedCopies`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/FractionalPacking/SplittingFromSignedCopies.lean#L399) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Gain.signedCopies`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.roundingReduction` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L651) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/SplittingFromSignedCopies.json) |
| **Theorem 17.10**<br>Covers, polynomials and rounding<br>`thm:split:equiv` | `GroupOptimization.DeltaModularIP.StableBox.coversPolynomialsAndRounding`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/FractionalPacking/CoversPolynomialsAndRounding.lean#L311) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Gain.GeneralLift`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.generalLift`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.GeneralSplitting`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.generalSplitting` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L719) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/CoversPolynomialsAndRounding.json) |
| **Theorem 17.11**<br>Splitting and rounding<br>`thm:split:main` | `GroupOptimization.DeltaModularIP.StableBox.splittingAndRounding`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/FractionalPacking/SplittingAndRounding.lean#L26) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Gain.GeneralSplitting`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.generalSplitting`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.GeneralLift`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.generalLift`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.ResidueWidth`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.residueWidth` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L741) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/SplittingAndRounding.json) |
| **Corollary 17.12**<br>Graver length<br>`cor:split:graver` | `GroupOptimization.DeltaModularIP.StableBox.graverLength`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/FractionalPacking/GraverLength.lean#L25) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Gain.GeneralSplitting`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.generalSplitting` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L752) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/GraverLength.json) |
| **Lemma 18.1**<br>Minor bound of a system<br>`lem:box:minors` | `GroupOptimization.DeltaModularIP.StableBox.minorBoundOfSystem`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/BoxOptimization/MinorBoundOfSystem.lean#L140) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.ThreeRead.signedDet`<br>`GroupOptimization.DeltaModularIP.Shared.Shore.spectrum`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.Reading.packBound`<br>`GroupOptimization.DeltaModularIP.Shared.Cap.rho_dual` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L762) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/MinorBoundOfSystem.json) |
| **Theorem 18.2**<br>Box optimization on the whole space of a system<br>`thm:box:whole` | `GroupOptimization.DeltaModularIP.StableBox.boxOptimizationOnWholeSpace`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/BoxOptimization/BoxOptimizationOnWholeSpace.lean#L1843) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Terminals.FlowPricing`<br>`GroupOptimization.DeltaModularIP.Shared.Terminals.flowPricing`<br>`GroupOptimization.DeltaModularIP.Shared.Terminals.PotentialPricing`<br>`GroupOptimization.DeltaModularIP.Shared.Terminals.potentialPricing` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L781) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/BoxOptimizationOnWholeSpace.json) |
| **Lemma 18.3**<br>Few zero pins leave a TU kernel<br>`lem:box:pins` | `GroupOptimization.DeltaModularIP.StableBox.fewZeroPins`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/BoxOptimization/FewZeroPins.lean#L501) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Flow.WingPin`<br>`GroupOptimization.DeltaModularIP.Shared.Flow.wingPin` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L807) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/FewZeroPins.json) |
| **Lemma 18.4**<br>A TU section for row spaces<br>`lem:box:rows` | `GroupOptimization.DeltaModularIP.StableBox.tuSectionForRowSpaces`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/BoxOptimization/TuSectionForRowSpaces.lean#L259) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Terrain.privateFlex`<br>`GroupOptimization.DeltaModularIP.Shared.Terrain.heightBound` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L824) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/TuSectionForRowSpaces.json) |
| **Equation (18.1)**<br>Refined profit<br>`eq:pricing:radix` | `GroupOptimization.DeltaModularIP.StableBox.refinedProfitRadix`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/BoxOptimization/RefinedProfitRadix.lean#L24) | proved (library source) | — | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L862) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/RefinedProfitRadix.json) |
| **Equation (18.2)**<br>Affine price bound<br>`eq:pricing:bound` | `GroupOptimization.DeltaModularIP.StableBox.affinePriceBound`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/BoxOptimization/AffinePriceBound.lean#L26) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Gain.Fiber.Cut` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L878) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/AffinePriceBound.json) |
| **Proposition 18.5**<br>Least modulus for affine pricing<br>`prop:pricing` | `GroupOptimization.DeltaModularIP.StableBox.leastModulusForAffinePricing`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/BoxOptimization/LeastModulusForAffinePricing.lean#L32) | proved (library source) | The private theorem `leastModulusForAffinePricing_aux_uniform` bounds both the words of each value and the total charge uniformly. The public theorem requires `PricingWordBound` and fixes all three exponents before k₀.<br>`GroupOptimization.DeltaModularIP.Shared.Gain.fiberPricing`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.threshold`<br>`GroupOptimization.DeltaModularIP.Shared.Gain.cutting` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L975) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/LeastModulusForAffinePricing.json) |
| **Claim 18.A**<br>Splitting in the proof of Theorem C<br>`clm:box:split` | `GroupOptimization.DeltaModularIP.StableBox.splittingInTheoremC`<br>[Proof](../../../GroupOptimization/DeltaModularIP/StableSetsAndBoxOptimization/BoxOptimization/SplittingInTheoremC.lean#L657) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Terrain.signedSplitting` | [Statement](../Lemmas/StableSetsAndBoxOptimization.lean#L1003) · [Configuration](../Lemmas/StableSetsAndBoxOptimization/SplittingInTheoremC.json) |
