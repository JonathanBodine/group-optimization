import GeneralDeltaChallenges.AstraDiskAnnular
import GeneralDeltaIP.AstraDisk.Nested
import GeneralDeltaIP.AstraDisk.Boundaries

/-! # The rooted cylinder and linked tests with geometric annulus hypotheses -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Binary Relations Block PairRepair Interpolation Exterior CyclicTest Paper.S3
open GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings WallGraph
open scoped Classical

lemma DrawnBelt.finite {E V : Type} [Fintype E] [Fintype V] {m n : ℕ} {a b : E → V}
    {p : Fin (m+1) → V} {y : Fin (n+1) → V} (h : DrawnBelt a b p y) :
    Transport.Annulus a b (Sum.elim p y) := by
  obtain ⟨v,u,J,U,W,h⟩ := h
  obtain ⟨F,ft,l,r,q,f,A,t⟩ := h.caps.survey
  exact ⟨F,ft,l,r,Sum.elim (fun i ↦ q ⟨false,i⟩) (fun i ↦ q ⟨true,i⟩),t.atlas.sphere⟩

lemma Through.finite {E V : Type} [Fintype E] [Fintype V] {m h : ℕ} {a b : E → V}
    {p : Fin (m+1) → V} (t : Through a b p h) : Boundary.Annulus a b p h := by
  obtain ⟨n,k,y,R,path,size,v,u,J,U,W,g,s⟩ := t
  obtain ⟨F,ft,l,r,q,f,A,t⟩ := g.caps.survey
  exact ⟨F,ft,n,k,y,l,r,_,_,R,t.atlas,g.nest s,t.fence s,path,size⟩

theorem embeddedCylinder : EmbeddedCylinder := by
  refine ⟨?_,Boundary.coordinatesExist,fun a b p hm hd h ↦ Boundary.rootedGrid a b p hm hd h.finite⟩
  intro I V _ _ m h a b p hm t
  obtain ⟨F,_,n,k,y,l,r,q,d,R,g,s,f,path,size⟩ := t.finite
  exact Angular.tube g hm R s f path size

theorem embeddedBoundary : EmbeddedBoundary := by
  intro k
  obtain ⟨e,m,hm,le,apex,short,long⟩ := linkedBoundary k
  exact ⟨e,m,hm,le,apex,short,fun T a b u shift free small size ann ↦
    long T a b u shift free small size ann.finite⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
