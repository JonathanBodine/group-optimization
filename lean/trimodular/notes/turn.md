# Exposed edges and crossings in Lemmas 6.7(b) and 6.9

[EdgeTurn.lean](../TrimodularIP/Linkage/EdgeTurn.lean) supplies the direction
from the [paper's crossing](../../manuscripts/trimodular-ip/sections/linkage.tex#L515)
to the incident direction used by `Crossing.forced` and `two_covers`.
[Crossing.edge](../TrimodularIP/Linkage/Crossing.lean) already gives the
other direction.

For a selected pair of lifts u and v, set x = u + v. The slice through x
with translation space ker X is the pair fiber. In Lemma 6.9 the sites
outside the chosen set already vanish on that fiber.

* `ExposedOnMinimum D I x d` first minimizes c on the slice and then f on
  that face. The common optima must be exactly x + ℝ₊d. Both optimal
  values are taken at x, which belongs to the ray. This permits an exposing
  objective with any minimum value. A zero first cost gives the full fiber.
  `ExposedOnMinimum.of_exposes` handles the existing `Exposes` predicate.
* `ExposedOnMinimum.move` takes any point z of the ray and any direction
  w in ker X vanishing on all positions active at z. A common short step
  keeps both z + tw and z − tw feasible. Their average is z, so both
  points minimize c and then f. In particular z + tw is on the ray.
* `Turn.of_minimum_edge` applies this to a primitive ray r with d its real
  vector. At x, taking w = −d would extend the ray backwards if no active
  row increased. The increased reading must be one by binarity. At x + d
  the active rows are the common zeros of x and d. The same move forces
  every admissible w there to be a multiple of d. The kernel condition
  follows from x + d lying on the same fiber. `Turn.of_exposed` specializes
  this conclusion to the full slice.
* `Crossing.of_minimum_edge` adds the given generic selection and the two
  opposing centered traces with derivative −1. Its conclusion is the exact
  `Crossing` input of both lemmas, with the original lifts and ray.
  The conversion requires H1 alone. It uses neither slab exclusion nor
  a global minimum.

The new file was checked in the existing Lean workspace with
`lake env lean -DwarningAsError=true TrimodularIP/Linkage/EdgeTurn.lean`.
