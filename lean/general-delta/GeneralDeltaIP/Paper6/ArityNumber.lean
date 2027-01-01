import GeneralDeltaIP.Paper6.ArityMeasure
import GeneralDeltaIP.ShoreSubblock.Results

/-! # Reindexing the sections and projections of the augmented board -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open DisplayTree Replication Saturation
namespace Input
variable {N : ℕ} (B : Input h m n) (e : Labels m n ≃ Fin N)

def matrix : Mat ℤ (h+m) N := B.board.submatrix id e.symm

theorem matrix_binary : rowSpace (B.matrix e) = copies (rowSpace B.board) e.symm := by
  rw [copies,rowSpace,rowSpace,Submodule.map_span,← Set.range_comp]
  rfl

theorem matrix_rational : Cap.rowSpace (B.matrix e) = copies (Cap.rowSpace B.board) e.symm := by
  rw [copies,Cap.rowSpace,Cap.rowSpace,Submodule.map_span,← Set.range_comp]
  rfl

def back (X : Finset (Fin N)) := e ⁻¹' (↑X : Set (Fin N))

def position (X : Finset (Fin N)) (i : Fin X.card) : back e X :=
  ⟨e.symm (X.orderEmbOfFin rfl i), by simp [back]⟩

theorem position_onto (X : Finset (Fin N)) : Surjective (position e X) := by
  intro i
  obtain ⟨j,hj⟩ := (X.orderIsoOfFin rfl).surjective ⟨e i,i.property⟩
  refine ⟨j,Subtype.ext ?_⟩
  change e.symm ((X.orderIsoOfFin rfl) j) = _
  rw [hj]
  exact e.symm_apply_apply _

theorem ordered {K : Type} [Field K] (U : Submodule K (Labels m n → K))
    (X : Finset (Fin N)) (p : Bool) :
    segment (copies U e.symm) X p = copies (slice U (back e X) p) (position e X) := by
  cases p
  · ext w
    constructor
    · rintro ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
      exact ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
  ext w
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨_,⟨z,hz,rfl⟩,off,rfl⟩ := mem_sectionSpace.mp hq
    have pin : restrictCoords K (back e X)ᶜ z = 0 := by
      funext i
      have eq := congrFun off ⟨e i,i.property⟩
      change z (e.symm (e i)) = 0 at eq
      rwa [e.symm_apply_apply] at eq
    exact ⟨_,mem_sectionSpace.mpr ⟨_,hz,pin,rfl⟩,rfl⟩
  rintro ⟨q,hq,rfl⟩
  obtain ⟨z,hz,off,rfl⟩ := mem_sectionSpace.mp hq
  have pin : restrictCoords K (↑X : Set (Fin N))ᶜ (z ∘ e.symm) = 0 := by
    funext i
    exact congrFun off ⟨e.symm i,show e (e.symm i) ∉ (↑X : Set (Fin N)) by
      rw [e.apply_symm_apply]; exact i.property⟩
  exact ⟨_,mem_sectionSpace.mpr ⟨_,⟨_,hz,rfl⟩,pin,rfl⟩,rfl⟩

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
