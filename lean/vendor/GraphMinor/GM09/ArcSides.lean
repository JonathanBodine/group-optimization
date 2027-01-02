-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.TriPath
public import GraphMinor.GM11.Fan

/-!
# The two sides of an arc in a closed disc

Let `Q` be an arc in a closed disc `Δ` with ends on `bd(Δ)`. Unlike a cross-cut, `Q` may meet `bd(Δ)` at other points, and it may even run along `bd(Δ)`. This happens in Graph Minors IX, (10.2), since a path of a weakly-linked set may pass through vertices of `Ω̄`.

The ends cut `bd(Δ)` into two open arcs `I₁, I₂`. We show that `Δ - Q` falls into two parts `Y₁, Y₂` with no connected set meeting both, with `I₁ - Q ⊆ Y₁` and `I₂ - Q ⊆ Y₂` (`IsArcSides`). To prove this we place `Δ` in the plane as the disc of radius `1/2`, and extend `Q` by two radial segments to the circle of radius `1`. Then `Q` becomes a true cross-cut of the unit disc.

`exists_hole_sides` is the case that we need in (10.2). A closed disc `D ⊆ Δ` has boundary `A ∪ A'`, and two arcs `R ∪ A` and `R ∪ A'` have the same ends on `bd(Δ)`. Exactly one of `A, A'` has `D` on the side of `I₂`.
-/

@[expose] public section

namespace GraphMinor.GM09

open Set Function Topology Metric GraphMinor GraphMinor.Surface

universe u

theorem IsLineWithEnds.image_of_injOn {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [T2Space T] {L : Set S} {u v : S} (hL : IsLineWithEnds L u v) {f : S → T}
    (hc : ContinuousOn f L) (hi : InjOn f L) : IsLineWithEnds (f '' L) (f u) (f v) := by
  obtain ⟨a, ha, hr, h0, h1⟩ := hL.exists_arc
  have hm : ∀ t, a t ∈ L := fun t => hr ▸ mem_range_self t
  let b : C(unitInterval, T) :=
    ⟨fun t => f (a t), hc.comp_continuous ha.1 hm⟩
  have hb : Injective b := fun s t h => ha.2 (hi (hm s) (hm t) h)
  have hl := GraphMinor.GM11.isLineWithEnds_range b hb
  have hr' : range b = f '' L := by
    rw [← hr, ← range_comp]
    rfl
  rw [hr'] at hl
  have e0 : b 0 = f u := by
    show f (a 0) = f u
    rw [h0]
  have e1 : b 1 = f v := by
    show f (a 1) = f v
    rw [h1]
  rwa [e0, e1] at hl

end GraphMinor.GM09
