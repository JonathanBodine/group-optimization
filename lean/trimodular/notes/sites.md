# Sites and TU rounding

The core position space is `V ⊆ ℝⁱ` with `ι` a finite type. Paper II's
`Circuits.Circuit` means primitive integral with support minimal among
nonzero real vectors in the subspace. For the original cone, the
intended identification is `V = columns D`, with point `Y` represented
by `DY`. Lifts in the position space are nonnegative primitive circuits.

## Imported results and proof differences

* `Sites.Matrix` uses Paper II's `mu_orth` and `circuit_bound` to get the
  ternary bound in Lemma 2.1(a) for arbitrary finite TU matrices. A
  maximal independent subfamily of columns suffices. The zero matrix and
  rank-deficient presentations are allowed.
* `Sites.TU` proves the integral-box rounding used in Appendix A by
  following a primitive circuit in the objective-improving orientation to
  the first wall. Translating by an integral multiple of the circuit
  reduces the subspace dimension by one. The paper invokes vertex
  integrality for TU matrices. This proof gives existence and preserves
  the objective. It does not analyze binary runtime.
* `Sites.Dual` uses `finiteLPDuality` and rounding in the orthogonal
  complement to turn a nonnegative functional with a given integral row
  into a nonnegative integral row. This replaces the extension to an
  independent row basis in the first paragraph of Lemma 5.3's proof.
* `Sites.Minimum` shortens the lift argument in Lemma 5.3. If a used
  position has no ray of height one, every ray meeting it has height at
  least three, since height two is forbidden. Its reading is binary.
  Subtracting three times that position therefore preserves
  nonnegativity on the cone by conformal decomposition, contradicting
  minimality at the positive test point. A height-one ray then forces
  coefficient one and zeros at all other used positions. This avoids
  constructing a new dependence when a lift is missing.

* `Sites.minimizing_display` transports the display to the
  original lattice via the identity rows, including the character,
  linear independence, residue and multiset bounds.
* `Sites.support_restriction` implements Lemma 5.2 with the
  explicit integer lift and inverse in `Face.Chart`. We first select a
  coordinate basis on the restricted subspace, then a full row basis
  from those rows and the inactive positions. The active inverse columns
  give the support chart, with all minors controlled by the tableau
  bound. `integral_of_active` handles the zero character separately.
* `Sites.Clique` proves Lemma 5.4 including the Appendix A obstruction.
  `ColoredGraph` derives the triangle from the mandatory graph using
  minimum degree and the constraints on three colors. On a triangle
  the rounded row restrictions give the pair readings. Subtracting
  the weight from twice their sum gives a form zero on all pair
  vectors, so the triangle identity forces it to vanish on the triple
  vectors as well. The latter equality contradicts parity.
* `Sites.tu_select` proves Lemma 5.5. The proof descends to the
  support of the positive zero circuits before applying the Ramsey
  bound. It rounds two thirds of the marks on this support directly
  by domination. The numerator remains on the full cone because the
  zero face enforces both required equalities.
* `Sites.Thin` proves all three bounds of Lemma 5.6 in the original
  coordinates, using the explicit bound
  `90 * (30*M+1)^3 / min η 1`. The signed circuit bound uses a loose
  row and the identity positions.
* The projection development uses signed copies of all slab rows
  and the free space obtained by evaluating them on the kernel of the
  site readings. `Free` reuses the support chart with all sites deleted.
  `TargetFiber` rounds a translated feasible fiber by TU box rounding.
  `Cancellation` tests membership by nonnegative primitive circuits
  of the orthogonal complement. `Border` and `Coefficient` use a square
  minor of the transposed free block with one extra coordinate row.
  Replacing that row by the site column yields the coefficient bound.
  For Lemma 5.7 the projected coordinates are evaluations on chosen
  unit lifts. The two target displacements twice a lift and its
  negative give the two integral slack identities needed to derive
  thirds, congruence, and the pair classification. The sign convention
  uses the original loose matrix F, so the upper
  centered row of the manuscript is the lower signed copy of F.

All of these are mathematical existence arguments. No runtime or
research graph acceptance is claimed. The overall charged weight bound requires the separate linkage and cap arguments.

From the Lean package directory the following command checks the entire
Sites development, including the physical modular dependence argument.

```sh
lake build TrimodularIP.Sites.Divergence TrimodularIP.Sites.Shift \
  TrimodularIP.Sites.Six TrimodularIP.Sites.Unhit TrimodularIP.Sites.UnitFiber
```

## Site interface for §§6–7

All declarations below live in
`GroupOptimization.TrimodularIP.Sites.Projection`. Import
`TrimodularIP.Sites.Unhit` to include the projection through the anchor
results, plus `TrimodularIP.Sites.UnitFiber` for the vertex assertion.
For only the pre-anchor certificates, import `TrimodularIP.Sites.Hit`.
The declarations use `I S U : Finset ι` in the original position index
type, with explicit inclusions. `h : LocalData D F γ I` is (H1), since
the supplied lifts already imply independence. Add `hex : Excludes D F γ`
for (H2). The weaker ray condition is `NoTwo D I` and follows by
`no_two h hex`.

* `footprint D I r` filters the sites met by a ray. `IsLift D I i r`
  includes primitivity, and `Lifts D I i` is the set of real vectors.
  `Marked D I S` means a triple realized as a full footprint, and
  `NoMulti D I S` excludes rays with at least two sites whose footprint
  lies in S. `fiber D I S` prescribes the indicator of S on I in the
  original cone. In particular the empty fiber index gives E.
  `unit_fiber_vertices`, `minkowski`, and `small_fibers` prove Claim 5.A.
  The proof partitions real ray decompositions by footprint. It works
  on arbitrary sets satisfying NoMulti.
* A `Form n` is a real linear map. `Free D I P`, `Universal D I P i`,
  `Lower D I P i a` and `UnitMin D I P i a` are the sign, universal hit,
  lower bound on a unit fiber, and attained unit minimum respectively.
  `minimum` uses the finite set of lifts and `lift_lower`.
  `centered F j` is −Fⱼ and `position D i` is Dᵢ.
* `Hit h S` and `Covered h S` mean containment in one hit set and one
  positive set. Thus “linked” is `Hit h {p,j}`. Both predicates include
  the assertion that S consists of sites. `hit_def` and `covered_def`
  use `normal h q`, extending `coeff h q` by zero to all positions.
  The actual sets are `hitSet h q` and `positiveSet h q`.
  `Single D F I S` is the free centered-row certificate and
  `UnitForm D F P` includes exactly the other three allowed shapes.
  See `hit_single`, `single_hit`, `hit_iff`, `marked_not_hit`,
  `hit_or_cover`, `cover_form`, and `certificates`.
* `local_cover` proves Lemma 5.10. The proof first fixes unused sites
  to zero and then applies integral cone duality, since the identity is
  needed only on E and the selected unit fibers. A violated pair picks
  out a single primitive summand. Without a common hit this summand
  already consumes the entire right-hand side.
* `Anchors h p l` allows l=p for one unhit anchor. The corresponding
  point is `Positive.pair p l`, which reduces by `point_self` to a unit
  vector. See `Anchors.feasible`, `Anchors.projected`, `Anchors.vertex`,
  `Failure.omitted`, `maximal_signs`, and `Anchors.extend` for Lemma 5.8.
  `partners` is Lemma 5.9(a). We choose an admitted direction of
  height exactly one in any failure, bypassing score maximization.
  In a minimal failure a primitive summand with positive change has
  full leaf support and change at least two, so the omitted coefficient
  must already be −1. The proof uses the padded chart in §10. The
  lattice displacement character is obtained from any loose row.
* `unhit_cover` proves Claim 5.B. The stronger `unhit_select` accepts
  any subset of the other sites. Apply TU selection on the full
  tangent cone with just those leaves marked, and use the same
  height-one direction to contradict any failure on the selected set.

### Interface to §§6–7

Import `TrimodularIP.Sites.Global` and open
`GroupOptimization.TrimodularIP.Sites.Projection`.
The base hypotheses are `h : LocalData D F γ I` (H1) and
`hex : Excludes D F γ` (extra hypothesis in H2).
For H3 use `G : Global h μ`, whose fields are `G.excludes`,
`G.interior` (all physical slacks ≥ 1/78), `G.grid` (multiples of
1/234) and `G.minimum v q`. The last compares the site weight
`wt D I μ` with `slack D F q μ` for every `Candidate D F γ v q`.
Here `q : Index ι κ → ℤ` assigns nonnegative coefficients to the
lower (false) and upper (true) physical slacks. `Candidate` requires
a vertex with denominator-three chart, total slack zero there and
value 2 mod 3 on the target coset. This represents physical integer
points directly in the current coordinates. `cover_weight G hq hb hp hl hn`
is 5.9(b), for a cancellation q with β = 1 and p, l ∈ `positiveSet h q`
such that ¬ `Hit h {p,l}`. We use the unhit anchor p alone if needed.


`Projection.six h hp hit` in `Sites.Six` is Claim 5.C under H1 alone.
It supplies a finset of at most six cancellations with β = 1/3 whose
hit sets contain p and cover all linked partners. The proof uses
the unrestricted tangent cone at half a site. With s the sum of all
leaf changes, a the change at p and J the linked partners, we represent
2s − 4a − X(J) by integral tight slacks. If a linked partner moves,
a hit through it gives s − 2a ≥ 3. Otherwise X(J) vanishes.
The decomposition removes one positive-budget cancellation at a time.

`Sites.GlobalMinimum` proves `global_exists` at a `CommonPoint`.
The affine chart map `Change.point` goes from new to old coordinates.
The two signed lists of physical slacks agree as sets of functions,
so duplicate rows need no special treatment. `physical_lattice`
identifies the target coset by integral slack values alone.
`Change.candidate` pushes candidates to the old coordinates while
`Change.at_origin` pulls the chosen minimizer back to the new origin.
`Global.scaled` in `Sites.CommonPoint` gives an integral Y at scale 234,
the positive bounds on D, bounds on all stacked rows and
`Minimizes D γ Y I` for the sum `Projection.total D I`.

`Sites.Divergence` gives the reduction `integral_of_global` from
`UniformGlobal` to the exact challenge `IntegralDecompositions`.
[`Caps.uniformGlobal`](../TrimodularIP/Caps/Integral.lean) supplies the uniform
upper bound on `wt D I μ` under `Global h μ` by combining §§6–7.
The ensuing theorem `Caps.integral` has no such premise.
The active `divergence` argument now follows the manuscript. The new sites
give m distinct signed rows of the original physical matrix, with m ≤ 78W.
[PhysicalSites.lean](../TrimodularIP/Sites/PhysicalSites.lean) transports
each site reading along the chart change. The site lifts separate the rows
over the reals. On any integral displacement their signed sum is a multiple
of three, since the two endpoint evaluations on the target coset both
have residue two. Thus `Change.physicalDependence` gives the required
nontrivial modular dependence, including its precise size.

[ModularBound.lean](../TrimodularIP/Sites/ModularBound.lean) proves the
general estimate. For any `Physical D F γ X B o`, independent
physical rows K of size ≤ k with a nontrivial dependence mod 2 or 3
give the estimate `Modular.bound` on the initial site count. This is
uniform in k, so the minimum dependency size tends to infinity as
the initial site count does. The proof calls Lemma 3.3(a) on each
binary face arising from a target, so that face must be empty.
We impose the face constraints by tightening the existing two signed
inequalities on each selected row to equality. The multiplier outside
K gives the separating test on physical slacks. Inside K the difference
of two nonnegative circuit coordinates has magnitude ≤ 3, so the cost
at the common point is bounded by 3|K|. The test family includes one
lower physical slack per selected row to handle lifts whose negative
does not yield a binary tuple. The total cost on Y is bounded by
78(k + 2^k)(1 + 3k). Use the lower-position coefficients with
multiplicities in Lemma 5.6.

An alternative is to separate the at most 4^m slack tuples at the m new
sites. On the negative of an initial unit lift, each physical slack is an
integer in [−1,2]. For each tuple reached by a target, a projected
cancellation separates all targets with those readings. Summing lower
position prices after pullback gives the alternative cost bound
78·4m·4^m on Y.

### Motion on the zero face and Claim 6.D

Import `TrimodularIP.Sites.Shift`. `zero_chart` gives denominator
three at height zero or one. `shift_data` supplies the new chart at
any height-zero vertex and `shift` specializes this to r/3 for a
recession ray with a positive centered reading. The output includes
`s : SitesMap D F D' F' v I I'`, `h' : LocalData D' F' γ' I'`,
H2, and the transport of H3 if given. Apply `s.e : I ≃ I'` to site
subtypes. `s.L` maps new directions to old ones, `s.point` maps
new points to old ones, and `s.site` identifies site coordinates.
`s.projection` transports the projection. `s.preserve` transports
all positive-budget cancellations with exactly the same budget,
signed slack and coefficient at every site. To handle duplicate
rows we pull a cancellation into the new chart, take one positive
summand, then choose one preimage of each used row. Minimality
forces this subcollection to exhaust the original cancellation.
`s.inverse` reverses the comparison. `SitesMap.Correspond.hit` and
`SitesMap.Correspond.covered` transport subsets directly.
`s.realize` and `s.reverse_realize` show equality of cone images
modulo the displacement line by scaling each direction into the box.
`s.shift_minimum`, `s.shift_position` and `s.shift_centered` give
the preserved minima, five row transitions and preserved freeness.
