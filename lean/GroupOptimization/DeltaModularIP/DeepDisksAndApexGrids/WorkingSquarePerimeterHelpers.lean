import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.SquareCycles

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

/-! ## Claims in the proof of Theorem 8.16 -/

variable {R : RuralCompass α β ι}

lemma workingSquarePerimeter_aux_valid (W : WorkingSquares R) :
    W.w.Valid W.t ∧ W.x.Valid W.t ∧ Disjoint W.x.points W.w.points ∧
      W.x.s = workingSide W.t := by
  have ht := W.large
  have choice := W.choice
  dsimp only at choice
  rcases choice with ⟨hw, hx⟩ | ⟨hw, hx⟩ <;>
    rw [hw, hx] <;>
    simp only [Square.Valid, Square.points, Set.disjoint_left, Set.subset_def,
      Set.mem_Icc, Prod.le_def, workingSide] <;>
    refine ⟨⟨by omega, fun _ _ ↦ by omega⟩, ⟨by omega, fun _ _ ↦ by omega⟩,
      fun _ _ _ ↦ by omega, trivial⟩

lemma workingSquarePerimeter_aux_nest (W : WorkingSquares R) {S}
    (h : W.Working S) : W.M.disk W.D S ⊆ interior (W.M.disk W.D W.w) :=
  ((squareCycles R W.D W.polygonal W.t W.height W.M W.w
    (workingSquarePerimeter_aux_valid W).1).2.2.1 S h.1).1 h.2

end GroupOptimization.DeltaModularIP
end
