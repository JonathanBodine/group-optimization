import GeneralDeltaChallenges.AstraDiskDrawing
import Schoenflies.Graph.Redrawing

/-! # Polygonal redrawing via the plane-graph theorem of Álvaro Begué -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function

variable {E V : Type} {a b : E → V} {f : V → Plane} {γ : E → ℝ → Plane}

lemma polyline_eq : ∀ vs, polyline vs = Schoenflies.poly vs
  | [] => rfl
  | [_] => rfl
  | u :: v :: rest => by
    rw [polyline,Schoenflies.poly_cons_cons,polyline_eq (v :: rest)]

lemma polygonal_iff {A : Set Plane} : Polygonal A ↔ Schoenflies.IsPolygonal A := by
  simp only [Polygonal,Schoenflies.IsPolygonal,polyline_eq]

def planeGraph (a b : E → V) (f : V → Plane) : Graph Plane E where
  vertexSet := range f
  edgeSet := univ
  IsLink e u v := (u = f (a e) ∧ v = f (b e)) ∨ (u = f (b e) ∧ v = f (a e))
  isLink_symm := by
    intro e _
    constructor
    rintro u v (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Or.inr ⟨rfl,rfl⟩
    exact Or.inl ⟨rfl,rfl⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e u v w z (⟨rfl,rfl⟩|⟨rfl,rfl⟩) (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
  edge_mem_iff_exists_isLink := fun e ↦
    ⟨fun _ ↦ ⟨_,_,Or.inl ⟨rfl,rfl⟩⟩,fun _ ↦ mem_univ _⟩
  left_mem_of_isLink := by
    rintro e u v (⟨rfl,_⟩|⟨rfl,_⟩) <;> exact mem_range_self _

instance [Finite E] [Finite V] : (planeGraph a b f).Finite :=
  ⟨finite_range _,finite_univ⟩

lemma PlaneDrawing.toGraph (h : PlaneDrawing a b f γ) :
    Graph.IsDrawing (planeGraph a b f) γ := by
  have inc (e v) (hv : f v ∈ trace γ e) : (planeGraph a b f).Inc e (f v) := by
    rcases h.through e v hv with rfl|rfl
    · exact ⟨_,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,Or.inr ⟨rfl,rfl⟩⟩
  refine ⟨fun e _ ↦ h.edges e,?_,?_⟩
  · rintro e x y _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) ⟨v,rfl⟩ hv
    · exact (h.through e v hv).imp (congrArg f) (congrArg f)
    exact (h.through e v hv).symm.imp (congrArg f) (congrArg f)
  intro e e' _ _ ne p hp hp'
  obtain ⟨v,rfl⟩ := h.meet e e' ne ⟨hp,hp'⟩
  exact ⟨mem_range_self _,inc _ _ hp,inc _ _ hp'⟩

lemma PlaneDrawing.ofGraph (inj : Injective f) (h : Graph.IsDrawing (planeGraph a b f) γ) :
    PlaneDrawing a b f γ := by
  refine ⟨inj,fun _ ↦ h.edge_param (mem_univ _),?_,?_⟩
  · intro e v hv
    have link : (planeGraph a b f).IsLink e (f (a e)) (f (b e)) := Or.inl ⟨rfl,rfl⟩
    exact (h.vertex_mem_edgeArc link (mem_range_self v) hv).imp (@inj _ _) (@inj _ _)
  intro e e' ne p hp
  exact (h.edge_inter (mem_univ _) (mem_univ _) ne hp.1 hp.2).1

lemma PlaneDrawing.straighten [Finite E] [Finite V] (h : PlaneDrawing a b f γ) :
    ∃ γ', PlaneDrawing a b f γ' ∧ ∀ e, Polygonal (trace γ' e) := by
  obtain ⟨γ',hd,hp⟩ := Graph.polygonal_redrawing _ _ h.toGraph
  exact ⟨γ',PlaneDrawing.ofGraph h.vertices hd,fun _ ↦ polygonal_iff.mpr (hp _ (mem_univ _))⟩

theorem polygonalRedrawing : PolygonalRedrawing := by
  intro E V _ _ a b f γ h
  exact h.straighten

end GroupOptimization.GeneralDeltaIP.Astra.Disk
