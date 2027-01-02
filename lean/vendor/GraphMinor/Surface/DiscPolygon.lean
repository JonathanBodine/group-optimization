-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.Lunes

/-!
# A polygon and its lunes in a closed disc

We carry the polygon and the lunes of `exists_polygon_lunes` to a closed disc of a surface. First a homeomorphism of the boundary of the disc with
the circle extends to a chart of the disc (`exists_chart_extending`). Then the sets of the unit disc go over by that chart (`exists_polygon_in_disc`).
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology Metric

variable {S : Type} [TopologicalSpace S]

theorem IsLineWithEnds.image_injOn [T2Space S] {Z : Set ℂ} {a b : ℂ} (hl : IsLineWithEnds Z a b) {g : ℂ → S} (hc : ContinuousOn g Z) (hi : InjOn g Z) :
    IsLineWithEnds (g '' Z) (g a) (g b) := by
  obtain ⟨f, h0, h1⟩ := hl
  let e : unitInterval → S := fun t => g (f t).1
  have hec : Continuous e := hc.comp_continuous (continuous_subtype_val.comp f.continuous) fun t => (f t).2
  have hei : Function.Injective e := fun x y he => f.injective (Subtype.ext (hi (f x).2 (f y).2 he))
  have hr : range e = g '' Z := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, (f t).2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨f.symm ⟨z, hz⟩, by simp [e]⟩
  have hem := hec.isClosedEmbedding hei
  refine ⟨hem.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr), ?_, ?_⟩
  · show e 0 = g a
    simp [e, h0]
  · show e 1 = g b
    simp [e, h1]

end GraphMinor.Surface
