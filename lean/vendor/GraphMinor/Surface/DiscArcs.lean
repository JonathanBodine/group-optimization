-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.PlaneDisc

/-!
# Arcs in a closed disc

* `disc_oArc : DiscOArcStatement`: an `O`-arc in a closed disc bounds a unique closed disc there.
* `disc_iArc : DiscIArcStatement`: a proper `I`-arc divides a closed disc into two closed discs.

The route is the one of the module docstring of `Surface/PlaneDisc.lean`. A closed disc `D` is
carried to the closed unit disc of `ℂ` by a chart (`IsChart`). There the closed disc inside an
`O`-arc is its closed domain, and the sides of a cross-cut are given by the theta lemma
`IsCut.closedInner_facts`.
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology Metric

local notation "𝕀" => unitInterval

universe u

variable {S : Type u} [TopologicalSpace S]

/-- Coordinates on a closed disc, as a pair of maps. -/
structure IsChart (D : Set S) (h : S → ℂ) (g : ℂ → S) : Prop where
  hc : ContinuousOn h D
  gc : ContinuousOn g (closedBall 0 1)
  hm : MapsTo h D (closedBall 0 1)
  gm : MapsTo g (closedBall 0 1) D
  gh : LeftInvOn g h D
  hg : LeftInvOn h g (closedBall 0 1)
  bd : h '' discBd D = sphere 0 1

theorem IsClosedDisc.exists_isChart {D : Set S} (hD : IsClosedDisc D) :
    ∃ h g, IsChart D h g := by
  obtain ⟨h, g, h1, h2, h3, h4, h5, h6, h7⟩ := hD.exists_chart
  exact ⟨h, g, h1, h2, h3, h4, h5, h6, h7⟩

theorem discBd_subset (D : Set S) : discBd D ⊆ D := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

namespace IsChart

variable {D : Set S} {h : S → ℂ} {g : ℂ → S}

theorem g_subset (c : IsChart D h g) {Z : Set ℂ} (hZ : Z ⊆ closedBall 0 1) : g '' Z ⊆ D :=
  image_subset_iff.mpr fun _ hx => c.gm (hZ hx)

theorem g_h (c : IsChart D h g) {X : Set S} (hX : X ⊆ D) : g '' (h '' X) = X :=
  (c.gh.mono hX).image_image

theorem g_closedBall (c : IsChart D h g) : g '' closedBall 0 1 = D := by
  refine Subset.antisymm (c.g_subset Subset.rfl) fun x hx => ?_
  exact ⟨h x, c.hm hx, c.gh hx⟩

theorem g_sphere (c : IsChart D h g) : g '' sphere 0 1 = discBd D := by
  rw [← c.bd, c.g_h (discBd_subset D)]

theorem injOn (c : IsChart D h g) : InjOn g (closedBall 0 1) := c.hg.injOn

theorem g_inter (c : IsChart D h g) {Z W : Set ℂ} (hZ : Z ⊆ closedBall 0 1)
    (hW : W ⊆ closedBall 0 1) : g '' (Z ∩ W) = g '' Z ∩ g '' W := by
  refine Subset.antisymm (image_inter_subset _ _ _) ?_
  rintro _ ⟨⟨x, hx, rfl⟩, y, hy, he⟩
  obtain rfl := c.injOn (hW hy) (hZ hx) he
  exact ⟨y, ⟨hx, hy⟩, rfl⟩

end IsChart

end GraphMinor.Surface
