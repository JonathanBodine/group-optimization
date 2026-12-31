import GeneralDeltaChallenges.MosaicProjection
import GeneralDeltaIP.MosaicThin.Results
import GeneralDeltaIP.MosaicIndependent.Results
import GeneralDeltaIP.MosaicBounded.Results
import GeneralDeltaIP.MosaicExpand.Results

/-! # Passing from many interchangeable labels to free cells -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

theorem Marking.lift {p' : M → C} (h : Marking Z X p') {l : M → E}
    (tag : p' = p ∘ l) (inj : Injective l) (off : ∀ i, l i ∉ P) (eq : pinRead U P l = Z) :
    Marking U X p := by
  obtain ⟨Q,g,mono,avoid,rfl⟩ := h
  subst p'
  refine ⟨P ∪ l '' Q,l ∘ g,mono,?_,?_⟩
  · rintro i (hit|⟨j,hj,same⟩)
    · exact off _ hit
    exact avoid i (inj same ▸ hj)
  subst Z
  ext x
  rw [mem_pinRead,mem_pinRead]
  constructor
  · rintro ⟨y,hy,zero,rfl⟩
    exact ⟨y ∘ l,mem_pinRead.mpr ⟨y,hy,fun i hi ↦ zero i (.inl hi),rfl⟩,
      fun j hj ↦ zero _ (.inr ⟨j,hj,rfl⟩),rfl⟩
  rintro ⟨z,hz,pin,rfl⟩
  obtain ⟨y,hy,zero,rfl⟩ := mem_pinRead.mp hz
  refine ⟨y,hy,?_,rfl⟩
  rintro i (hi|⟨j,hj,rfl⟩)
  · exact zero i hi
  exact pin j hj

theorem markedReduction : MarkedReduction := by
  rintro E M I _ _ _ U Z X b d ⟨P,l,C,_,p,inj,off,eq,cells,bound⟩ live minor D
  have marks := thinMarks Z X _ b d minor bound D
  exact graphicMarks _ _ _ live (marks.lift rfl inj off eq) cells

theorem live_gradient (m : ℕ) : Live (gradient m) := by
  rintro (⟨i,j⟩|⟨i,j⟩)
  · let x : Bits (Vertex m) := Pi.single (i.castSucc,j) 1
    refine ⟨_,⟨x,rfl⟩,?_⟩
    change x (i.castSucc,j) - x (i.succ,j) ≠ 0
    simp [x,Fin.castSucc_lt_succ.ne']
  let x : Bits (Vertex m) := Pi.single (i,j.castSucc) 1
  refine ⟨_,⟨x,rfl⟩,?_⟩
  change x (i,j.castSucc) - x (i,j.succ) ≠ 0
  simp [x,Fin.castSucc_lt_succ.ne']

theorem live_cone (m : ℕ) : Live (cone m) := by
  rintro (e|i)
  · obtain ⟨_,⟨x,rfl⟩,nz⟩ := live_gradient m e
    exact ⟨_,⟨x,rfl⟩,nz⟩
  exact ⟨_,⟨1,rfl⟩,one_ne_zero⟩

theorem regularGrids : RegularGrids := by
  intro m
  let d := Fintype.card (Edge m) * 3203 + Fintype.card (Cone m) * 3203 + 1
  obtain ⟨n,many,plain,apex⟩ := expandGrids m d
  refine ⟨n,?_⟩
  intro E _ U reg
  obtain ⟨first,second⟩ := boundedGrids U n many reg
  exact ⟨fun h ↦ markedReduction _ _ _ _ _ (first h) (live_gradient m) plain (by unfold d; omega),
    fun h ↦ markedReduction _ _ _ _ _ (second h) (live_cone m) apex (by unfold d; omega)⟩

end GroupOptimization.GeneralDeltaIP.Mosaic
