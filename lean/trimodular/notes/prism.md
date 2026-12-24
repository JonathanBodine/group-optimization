# Ray extension in Lemma 6.3(b)

Import `TrimodularIP.Linkage.FiberSlices`. The results are in
`GroupOptimization.TrimodularIP.Linkage`.

* `HullSum.vertex_extension` takes an element of the slice's
  `Set.extremePoints ℝ`. It exposes exactly the translate of the nonnegative
  ray by that vertex. A `PositionRay` is nonzero.
* `HullSum.edge_extension` takes distinct endpoints and
  `IsExtreme ℝ` of their closed segment in the slice. This is the face
  criterion using open segments. It exposes exactly the segment plus
  the nonnegative ray and proves linear independence of the endpoint
  difference and the ray direction by testing all two-term relations.

Both results are in [RayExtension.lean](../TrimodularIP/Linkage/RayExtension.lean).
They use the original base point of the affine slice in their conclusions.
`segment_chord` changes to midpoint and half-difference coordinates
internally. A degenerate chord handles vertices.

## Geometric hypotheses

`Slice D V z` means that a point differs from z by an element of V and
all its D positions are nonnegative. `slice_on_fiber` takes V to be the
kernel on the site rows. `slice_on_level` intersects that kernel with the
kernel of a linear cost c. Choosing z minimizing c on the fiber gives
the entire minimizing face. `recedes_on_level` identifies its recession
cone with the zero fiber restricted by c = 0.

`HullSum` is equality with the sum of the recession cone and one convex
hull for each contributing site. Its lift family L can be restricted to
the contributing lifts on the minimizing face. `HullSum.of_level` translates
this equality from fiber and cost notation. `HullSum.of_noMulti` obtains
it for a whole fiber with no multisite rays. In the general case the
equality is a hypothesis of the paper. Avoidance is required only for
individual lifts in L. `HullSum.split` uses linearity on each convex hull
and the reverse inclusion of the equality at zero recession vector.

The standing row data `MassRows`, primitive `PositionRay D r` and
membership of its real vector in V give a recession direction with
a pivot. The two public statements take no exposing cost as input.
`slice_open` extends through a point along the line from any point
vanishing on its active rows. Consequently `chord_cost` exposes the
chord by the active rows at its center. Zero cost on a nonzero recession
direction would leave arbitrarily large translates of the center in
the chord, contradicting the coordinate bounds. `HullSum.prism` combines
these facts with the decomposition for use in `Prism.edge` and
`Prism.twoFace`.
