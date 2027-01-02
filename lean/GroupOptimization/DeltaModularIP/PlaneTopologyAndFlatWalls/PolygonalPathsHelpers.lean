import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.PlaneLocalStructureHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

variable {P Q : PolygonalPath} {x y p : ℂ}

theorem polygonalPaths_aux_locus {z : ℂ} :
    z ∈ locus P.parts ↔ ∃ i < P.n, z ∈ segment ℝ (P.w i) (P.w (i+1)) := by
  constructor
  · intro hz
    obtain ⟨s,hs,h⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨i,Finset.mem_range.mp hi,h⟩
  rintro ⟨i,hi,h⟩
  exact Disk.DrawingFacts.piece hi h

theorem polygonalPaths_aux_arc (hs : P.Simple False) (hx : P.w 0 = x) (hy : P.w P.n = y)
    (ne : x ≠ y) : P.Arc x y := by
  refine ⟨?_,hx,hy,ne,hs⟩
  by_contra! h
  rw [show P.n = 0 by omega] at hy
  exact ne (hx.symm.trans hy)

variable {Ξ : PolygonalSet} {s t : Segment}

variable {O B : Set ℂ}

def polygonalPaths_aux_walk (O : Set ℂ) (x y : ℂ) :=
  ∃ P : PolygonalPath, P.w 0 = x ∧ P.w P.n = y ∧ locus P.parts ⊆ O

theorem polygonalPaths_aux_front (h : polygonalPaths_aux_walk O x y)
    (hp : segment ℝ p x ⊆ O) : polygonalPaths_aux_walk O p y := by
  obtain ⟨P,rfl,rfl,sub⟩ := h
  let Q : PolygonalPath := ⟨P.n+1,fun i ↦ Nat.casesOn (motive := fun _ ↦ ℂ) i p P.w⟩
  refine ⟨Q,rfl,rfl,fun z hz ↦ ?_⟩
  obtain ⟨(_|i),hi,onSeg⟩ := polygonalPaths_aux_locus.mp hz
  · exact hp onSeg
  exact sub (Disk.DrawingFacts.piece (Nat.lt_of_succ_lt_succ hi) onSeg)

theorem polygonalPaths_aux_rev (h : polygonalPaths_aux_walk O x y) :
    polygonalPaths_aux_walk O y x := by
  obtain ⟨P,rfl,rfl,sub⟩ := h
  let Q : PolygonalPath := ⟨P.n,fun i ↦ P.w (P.n-i)⟩
  refine ⟨Q,by simp [Q],by simp [Q],fun z hz ↦ ?_⟩
  obtain ⟨i,hi,onSeg⟩ := polygonalPaths_aux_locus.mp hz
  change i < P.n at hi
  apply sub
  apply polygonalPaths_aux_locus.mpr
  refine ⟨P.n-(i+1),by omega,?_⟩
  rw [show P.n-(i+1)+1 = P.n-i by omega,segment_symm]
  exact onSeg

end
end GroupOptimization.DeltaModularIP
end
