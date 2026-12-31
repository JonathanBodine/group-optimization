import GeneralDeltaIP.PathBasis.Results
import GeneralDeltaIP.SignRegular.Results

/-! # Graphicness in an arbitrary binary presentation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathTest

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP TreePaths Polyhedra Subdivision
open scoped Classical

open BinaryCode

theorem atBasis : AtBasis := by
  intro r n A
  obtain ⟨span,pivot,_⟩ := basisResult A
  constructor
  · rintro ⟨m,a,z,eq⟩
    let G : Digraph m n := ⟨a,z⟩
    have rows : Binary.rowSpace G.incidence = space A :=
      (incidence_tension G).trans eq.symm
    have bij := SignTable.order_bijective A
    have read : Bijective (fun x : Binary.rowSpace G.incidence ↦ x.val ∘ order A) := by
      rw [rows]
      exact bij
    obtain ⟨P,tree,eye,hspace⟩ := pathBasis G (order A) read
    refine ⟨_,P,tree,?_⟩
    let U := pathMatrix (P.select (order A)) P
    have rowU (i) : (U.map (Int.castRingHom (ZMod 2))).row i ∈ space A := by
      rw [← rows,← hspace]
      exact Submodule.subset_span ⟨i,rfl⟩
    have rowB (i) : (basis A).row i ∈ space A := by
      rw [← span]
      exact Submodule.subset_span ⟨i,rfl⟩
    have same (i) : (U.map (Int.castRingHom (ZMod 2))).row i = (basis A).row i := by
      refine congrArg Subtype.val (bij.1 (a₁ := ⟨_,rowU i⟩) (a₂ := ⟨_,rowB i⟩) ?_)
      funext j
      change ((U.submatrix id (order A) i j : ℤ) : ZMod 2) =
        (basis A).submatrix id (order A) i j
      rw [show U.submatrix id (order A) = 1 from eye,pivot]
      simp [Matrix.one_apply]
    exact Matrix.ext fun i j ↦ congrFun (same i) j
  rintro ⟨T,P,tree,eq⟩
  refine ⟨_,P.tail,P.head,?_⟩
  rw [← pathSpace T P tree,Binary.rowSpace,eq]
  exact span.symm

end GroupOptimization.GeneralDeltaIP.PathTest
