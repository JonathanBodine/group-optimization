-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.GM11.PaintingCells

/-!
# Two operations on drawings

`exists_added_vertices` adds a point of each edge to the vertices of a drawing, and keeps the point set,
so the regions do not change. `exists_transport` moves a drawing along a map that is injective on its
point set.
-/

@[expose] public section

namespace GraphMinor.GM11

open Set Topology GraphMinor.Surface

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S]

/-- Arc components move along a map with a continuous inverse. -/
theorem arcComponentsIn_image {S' : Type*} [TopologicalSpace S'] {F : Set S} {f : S → S'} {g : S' → S}
    (hf : ContinuousOn f F) (hg : ContinuousOn g (f '' F)) (hgf : ∀ x ∈ F, g (f x) = x) :
    arcComponentsIn (f '' F) = image f '' arcComponentsIn F := by
  have hfg : ∀ y ∈ f '' F, f (g y) = y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hgf x hx]
  have hconn : ∀ {D : Set S}, D ⊆ F → IsPathConnected D → IsPathConnected (f '' D) := fun hD h =>
    h.image' (hf.mono hD)
  have hconn' : ∀ {D : Set S'}, D ⊆ f '' F → IsPathConnected D → IsPathConnected (g '' D) := fun hD h =>
    h.image' (hg.mono hD)
  have hgsub : ∀ {D : Set S'}, D ⊆ f '' F → g '' D ⊆ F := by
    rintro D hD _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hD hy
    rwa [hgf x hx]
  have hfgim : ∀ {D : Set S'}, D ⊆ f '' F → f '' (g '' D) = D := fun {D} hD => by
    rw [image_image]
    exact (image_congr fun y hy => hfg y (hD hy)).trans (image_id' D)
  have hgfim : ∀ {D : Set S}, D ⊆ F → g '' (f '' D) = D := fun {D} hD => by
    rw [image_image]
    exact (image_congr fun y hy => hgf y (hD hy)).trans (image_id' D)
  ext C'
  constructor
  · rintro ⟨hne, hsub, hpc, hmax⟩
    refine ⟨g '' C', ⟨hne.image g, hgsub hsub, hconn' hsub hpc, ?_⟩, hfgim hsub⟩
    intro D hD hDc hCD
    have h₁ : C' ⊆ f '' D := by
      have := image_mono (f := f) hCD
      rwa [hfgim hsub] at this
    have h₂ := hmax _ (image_mono hD) (hconn hD hDc) h₁
    rw [← h₂, hgfim hD]
  · rintro ⟨C, ⟨hne, hsub, hpc, hmax⟩, rfl⟩
    refine ⟨hne.image f, image_mono hsub, hconn hsub hpc, ?_⟩
    intro D hD hDc hCD
    have h₁ : C ⊆ g '' D := by
      have := image_mono (f := g) hCD
      rwa [hgfim hsub] at this
    have h₂ := hmax _ (hgsub hD) (hconn' hD hDc) h₁
    rw [← h₂, hfgim hD]

end GraphMinor.GM11
