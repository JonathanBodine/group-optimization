import GeneralDeltaIP.PathSplit.Results
import GeneralDeltaIP.PathPick.Results
import GeneralDeltaIP.PathBasis.Results

/-! # Correcting retained rows to a path matrix on their pivot columns -/

namespace GroupOptimization.GeneralDeltaIP.PathShift

open BinaryCode PathTest Polyhedra

theorem chart : Chart := by
  rintro r n t A ⟨_,⟨m,a,c,rfl⟩,sub,bound⟩
  let G : Digraph m n := ⟨a,c⟩
  obtain ⟨S,size,bij⟩ := pick_ok A _ sub bound
  let s := order A ∘ S.orderEmbOfFin rfl
  have read : Function.Bijective (fun x : Binary.rowSpace G.incidence ↦ x.val ∘ s) := by
    rw [incidence_tension]
    exact bij
  obtain ⟨P,tree,pivot,span⟩ := pathBasis G s read
  let M := pathMatrix (P.select s) P
  let Y := M.map (Int.castRingHom (ZMod 2))
  have inside : space Y ≤ space A := by
    change Binary.rowSpace (pathMatrix (P.select s) P) ≤ space A
    rw [span,incidence_tension]
    exact sub
  have unit : Y.submatrix id s = 1 := by
    change ((pathMatrix (P.select s) P).submatrix id s).map (Int.castRingHom (ZMod 2)) = 1
    rw [pivot]
    simp
  obtain ⟨D,eq⟩ := correct A S Y inside unit
  exact ⟨S,size,D,P.select s,P,tree,eq⟩

end GroupOptimization.GeneralDeltaIP.PathShift
