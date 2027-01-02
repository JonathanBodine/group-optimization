-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.GM09.Section10c

/-!
# Clean presentations and small additions to a rural neighborhood

The proof of (6.1) removes a few edges or a vertex and must add them back to a rural neighborhood.
For that we first put a presentation in a clean form, where the drawing meets `bd(Δ)` and
`bd(Δ₀)` only in the vertices of `Ω̄` and `Ω̄₀`. Then the new edge or vertex is drawn in free space
with `GraphDrawing.glue`.
-/

@[expose] public section

namespace GraphMinor.GM09

open Set Function Topology Graph GraphMinor GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM11

universe u v

variable {α : Type u} {β : Type v}

/-- A rural neighborhood has a presentation that meets the two boundaries only in their vertices. -/
theorem Neighborhood.IsRural.exists_clean {N : Neighborhood α β} (h : N.IsRural) :
    ∃ P : Presentation N,
      P.Γ.drawing.U ∩ subBd P.Δ = (⋃ v ∈ N.Ω.bar, graphDrawingVertexSet P.Γ v) ∧
      P.Δ₀ ∩ subBd P.Δ ⊆ (⋃ v ∈ N.Ω.bar, graphDrawingVertexSet P.Γ v) ∧
      P.Γ.drawing.U ∩ subBd P.Δ₀ ⊆ (⋃ v ∈ N.Ω₀.bar, graphDrawingVertexSet P.Γ v) := by
  obtain ⟨Γ, Δ, Δ₀, hΔ, hsub, hU, hbd, hbd₀, ⟨φ, hφ_cw, hag⟩, hinner⟩ := h
  obtain ⟨-, -, Γ', Δ₀', -, -, -, -, -, -, hΔ₀', -, hU', -, -, -, hinterU, hinterΔ₀, hbd', hbd₀',
    hag', hinner'⟩ := exists_clean_presentation_of_restrict_outer N.bar_subset Subset.rfl
      (fun _ _ _ h => h) Γ Δ Δ₀ hΔ hsub hU hbd hbd₀ φ hag hinner
  rcases hinner' with ⟨rfl, hemp⟩ | ⟨hd, φ₀, hφ₀_cw, hag₀⟩
  · refine ⟨⟨Γ', Δ, ∅, hΔ, hΔ₀', hU', hbd', hbd₀', ⟨φ, hφ_cw, hag'⟩, Or.inl ⟨rfl, hemp⟩⟩,
      hinterU, hinterΔ₀, ?_⟩
    simp [subBd]
  have hpt : ∀ v ∈ N.Ω₀.bar, ∃ q, graphDrawingVertexSet Γ' v = {q} := fun v hv =>
    ⟨_, graphDrawingVertexSet_eq_singleton Γ' (N.bar₀_subset hv)⟩
  let F : Set EuclideanPlane := ⋃ v ∈ N.Ω₀.bar, graphDrawingVertexSet Γ' v
  have hFc : IsClosed F := N.Ω₀.finite_bar.isClosed_biUnion fun v hv => by
    obtain ⟨q, hq⟩ := hpt v hv
    rw [hq]
    exact isClosed_singleton
  have hbdeq : subBd Δ₀' = discBd Δ₀' := subBd_eq_discBd_plane hd
  have hFb : F ⊆ discBd Δ₀' := by
    rw [← hbdeq]
    exact iUnion₂_subset fun v hv => (hbd₀' v (N.bar₀_subset hv)).mpr hv
  obtain ⟨Ψ, Ψ', Ψ_hom, hc, hc', hl, hinj, hsub', hfix, hint,
    hΨ_hom_cont, hΨ_hom_zero, hΨ_hom_one, hΨ_hom_inj⟩ :=
    exists_disc_shrink_map_with_homotopy hd hFc hFb
  obtain ⟨hd', hbd'eq⟩ := hd.image hc hc' hl
  let Δ₁ : Set EuclideanPlane := Ψ '' Δ₀'
  have hbd₁ : subBd Δ₁ = Ψ '' discBd Δ₀' := by
    rw [subBd_eq_discBd_plane hd', hbd'eq]
  have hint₁_eq : interior Δ₁ = Ψ '' interior Δ₀' := by
    rw [interior_eq_discInt_plane hd', interior_eq_discInt_plane hd]
    change Δ₁ \ discBd Δ₁ = Ψ '' (Δ₀' \ discBd Δ₀')
    rw [hbd'eq]
    exact (InjOn.image_sdiff_subset hinj (Surface.discBd_subset Δ₀')).symm
  have hintmono : interior Δ₁ ⊆ interior Δ₀' := interior_mono hsub'
  have hUbd : Γ'.drawing.U ∩ subBd Δ₁ ⊆ F := by
    rintro p ⟨hpU, hp⟩
    rw [hbd₁] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    by_cases hxF : x ∈ F
    · rw [hfix x hxF]
      exact hxF
    · have := hint x ⟨Surface.discBd_subset _ hx, hxF⟩
      refine absurd ?_ (hU' hpU).2
      rw [interior_eq_discInt_plane hd]
      exact this
  have hvfix : ∀ v ∈ N.Ω₀.bar, Ψ '' graphDrawingVertexSet Γ' v = graphDrawingVertexSet Γ' v := by
    intro v hv
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hfix y (mem_iUnion₂.mpr ⟨v, hv, hy⟩)]
      exact hy
    · intro hx
      exact ⟨x, hx, hfix x (mem_iUnion₂.mpr ⟨v, hv, hx⟩)⟩
  have hbd₀₁ : ∀ v ∈ V(N.G), (graphDrawingVertexSet Γ' v ⊆ subBd Δ₁ ↔ v ∈ N.Ω₀.bar) := by
    intro v hv
    constructor
    · intro hs
      rw [graphDrawingVertexSet_eq_singleton Γ' hv, singleton_subset_iff] at hs
      have hq : (Γ'.iso.vertexEquiv ⟨v, hv⟩).1 ∈ graphDrawingVertexSet Γ' v := by
        rw [graphDrawingVertexSet_eq_singleton Γ' hv]
        rfl
      have hqU : (Γ'.iso.vertexEquiv ⟨v, hv⟩).1 ∈ Γ'.drawing.U :=
        Γ'.drawing.V_subset_U (Γ'.iso.vertexEquiv ⟨v, hv⟩).2
      obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp (hUbd ⟨hqU, hs⟩)
      exact (graphDrawingVertexSet_inj Γ' hq hxu) ▸ hu
    · intro hvb x hx
      rw [hbd₁]
      have : x ∈ Ψ '' graphDrawingVertexSet Γ' v := (hvfix v hvb).symm ▸ hx
      obtain ⟨y, hy, rfl⟩ := this
      refine ⟨y, ?_, rfl⟩
      rw [← hbdeq]
      exact (hbd₀' v hv).mpr hvb hy
  have hbdsub : subBd Δ₀' ⊆ Δ₀' := hbdeq ▸ Surface.discBd_subset _
  obtain ⟨φ₁, hφ₁_val, hag₁⟩ := drawingAgreesWithOArcHomeo_of_image (C' := subBd Δ₁) Γ' Γ' φ₀ (hc.mono hbdsub)
    (hc'.mono (image_mono hbdsub)) (hl.mono hbdsub) (by rw [hbd₁, hbdeq])
    (fun v hv => (hvfix v hv).symm) hag₀
  have hφ₁_cw : IsClockwiseDiscHomeo Δ₁ φ₁ :=
    isClockwiseDiscHomeo_of_homotopy hd Subset.rfl hint₁_eq rfl φ₀ φ₁ hφ₁_val
      hΨ_hom_cont hΨ_hom_zero hΨ_hom_one hΨ_hom_inj hφ₀_cw
  refine ⟨⟨Γ', Δ, Δ₁, hΔ, hsub'.trans hΔ₀', fun x hx => ⟨(hU' hx).1, fun hi => (hU' hx).2 (hintmono hi)⟩,
    hbd', hbd₀₁, ⟨φ, hφ_cw, hag'⟩, Or.inr ⟨hd', φ₁, hφ₁_cw, hag₁⟩⟩, hinterU, ?_, hUbd⟩
  exact (inter_subset_inter_left _ hsub').trans hinterΔ₀

/-- The point of a vertex in a drawing in the plane. -/
noncomputable def vertexPt {G : Graph α β} (Γ : GraphDrawing G EuclideanPlane) (v : α) :
    EuclideanPlane := by
  classical
  exact if h : v ∈ V(G) then (Γ.iso.vertexEquiv ⟨v, h⟩).1 else 0

theorem vertexSet_eq_vertexPt {G : Graph α β} (Γ : GraphDrawing G EuclideanPlane) {v : α}
    (h : v ∈ V(G)) : graphDrawingVertexSet Γ v = {vertexPt Γ v} := by
  rw [graphDrawingVertexSet_eq_singleton Γ h]
  simp only [vertexPt, h, ↓reduceDIte]

theorem vertexEquiv_eq_vertexPt {G : Graph α β} (Γ : GraphDrawing G EuclideanPlane) (v : V(G)) :
    (Γ.iso.vertexEquiv v).1 = vertexPt Γ v.1 := by
  simp only [vertexPt, v.2, ↓reduceDIte]

theorem vertexPt_injOn {G : Graph α β} (Γ : GraphDrawing G EuclideanPlane) :
    InjOn (vertexPt Γ) V(G) := by
  intro u hu w hw e
  refine graphDrawingVertexSet_inj Γ (x := vertexPt Γ u) ?_ ?_
  · rw [vertexSet_eq_vertexPt Γ hu]
    rfl
  · rw [vertexSet_eq_vertexPt Γ hw, e]
    rfl

theorem vertexPt_mem_U {G : Graph α β} (Γ : GraphDrawing G EuclideanPlane) {v : α}
    (h : v ∈ V(G)) : vertexPt Γ v ∈ Γ.drawing.U := by
  rw [← vertexEquiv_eq_vertexPt Γ ⟨v, h⟩]
  exact Γ.drawing.V_subset_U (Γ.iso.vertexEquiv ⟨v, h⟩).2


end GraphMinor.GM09
