-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.DiscGrow
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Merging a closed disc with a chart

Let `Y` be a set of a closed surface in which every `O`-arc bounds a closed disc. `exists_disc_merge`
says that a closed disc of `Y` and a round disc of a chart in `Y` that overlap lie in a common closed
disc of `Y`, unless `Y` is a whole sphere.

The round circle of the chart meets the boundary of the disc in a wild way, so `exists_tame_pair`
first moves it a little. The new curve still goes around the centre of the chart, since a logarithm
of the coordinate on it would give two different values for the rise of the angle along its two
arcs (`not_hasLogOn_of_two_sides`). Now `exists_disc_cover` swallows the curve.

The file also shows that an `O`-arc has empty interior in a surface, and that a surface is metrizable.
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology Metric

local notation "𝕀" => unitInterval

universe u

variable {S : Type u} [TopologicalSpace S]

/-- Coordinates on an open subset of a surface, onto the ball of radius `R`. -/
structure BallChart (R : ℝ) (U : Set S) (h : S → ℂ) (g : ℂ → S) : Prop where
  isOpen : IsOpen U
  hc : ContinuousOn h U
  gc : ContinuousOn g (ball 0 R)
  hm : MapsTo h U (ball 0 R)
  gm : MapsTo g (ball 0 R) U
  gh : LeftInvOn g h U
  hg : LeftInvOn h g (ball 0 R)


theorem IsOArc.isPreconnected {F : Set S} (hF : IsOArc F) : IsPreconnected F := by
  obtain ⟨φ⟩ := hF
  have h : range (fun w : Circle => (φ w).1) = F := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact (φ w).2
    · intro hz
      exact ⟨φ.symm ⟨z, hz⟩, by simp⟩
  rw [← h]
  exact isPreconnected_range (continuous_subtype_val.comp φ.continuous)

end GraphMinor.Surface
