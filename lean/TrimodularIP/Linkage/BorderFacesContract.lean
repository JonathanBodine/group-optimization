import TrimodularChallenges.BorderFaces
import TrimodularIP.Linkage.BorderContract
import TrimodularIP.Linkage.Avoid
import TrimodularIP.Linkage.RayExtension

/-! # Disjoint supports in a minimizing face and exposed extensions -/

namespace GroupOptimization.TrimodularIP
open Circuits Sites Sites.Projection Linkage
open scoped Classical

theorem disjointRecessionFaces : DisjointRecessionFaces := by
  intro A h
  constructor
  · intro i hi r hr c ho j hun a ha hz he hn
    refine disjoint_on_face (k := j) h.localData hi ((h.lift_iff hi r).mp hr)
      (SiteSystem.fiberMinimum_iff.mp ho) ?_ ((positionRay_iff h.rows.rounding).mpr ha)
      (mem_kernel.mpr hz) he hn
    rintro _ ⟨u,hu,rfl⟩
    exact hun u ((h.lift_iff hi u).mpr hu)
  intro τ S L z V C hsum a ha hv havoid
  have hs : HullSum A.D V z S L := hsum
  have hr := (positionRay_iff h.rows.rounding).mpr ha
  exact ⟨fun _ hx ↦ hs.vertex_extension havoid h.rows hr hv hx,
    fun _ _ hne hf ↦ hs.edge_extension havoid h.rows hr hv hne hf⟩

end GroupOptimization.TrimodularIP
