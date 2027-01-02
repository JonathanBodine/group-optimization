-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.DiscUnion

/-!
# `O`-arcs in a sphere

`sphere_disc : SphereDiscStatement`: an `O`-arc in a sphere is the common boundary of exactly two
closed discs.

Move a point off the arc to infinity, and then use the Schoenflies theorem. This gives a homeomorphism
of the sphere onto the one-point compactification of the plane that takes the arc to the unit
circle of `ℂ` (`exists_homeomorph_model`). For the unit circle the two discs are the closed unit disc
and its image under `z ↦ 1 / z`. A closed disc with boundary the unit circle is minus its boundary an
open set, by invariance of domain in the plane obtained by removing one of its points, so it fills
one of the two sides.
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology Metric Filter OnePoint

universe u v

/-- An embedding has a continuous inverse on its range. -/
theorem exists_inv_of_isEmbedding {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty X] {f : X → Y} (hf : IsEmbedding f) :
    ∃ f' : Y → X, ContinuousOn f' (range f) ∧ ∀ x, f' (f x) = x := by
  classical
  let E := hf.toHomeomorph
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨fun z => if hz : z ∈ range f then E.symm ⟨z, hz⟩ else x₀, ?_, fun t => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (range f).domRestrict (fun z => if hz : z ∈ range f then E.symm ⟨z, hz⟩ else x₀) =
        fun z : range f => E.symm z := by
      ext z
      simp [Set.domRestrict, z.2]
    rw [this]
    exact E.symm.continuous
  · have hm : f t ∈ range f := ⟨t, rfl⟩
    simp only [hm, dite_true]
    exact E.symm_apply_apply t

end GraphMinor.Surface
