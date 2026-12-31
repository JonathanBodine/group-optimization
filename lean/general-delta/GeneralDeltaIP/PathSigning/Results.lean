import GeneralDeltaChallenges.PathTest
import GeneralDeltaIP.SignLoop.Results
import GroupOptimization.TU.TreePathRecognition

/-! # Passing between binary paths and the computed signing -/

namespace GroupOptimization.GeneralDeltaIP.PathTest

open Matrix TreePaths Polyhedra

private theorem zero_iff {r n : ℕ} {B : Matrix (Fin r) (Fin n) ℤ}
    (tu : B.IsTotallyUnimodular) (i : Fin r) (j : Fin n) :
    B i j = 0 ↔ B.map (Int.castRingHom (ZMod 2)) i j = 0 := by
  obtain ⟨s,hs⟩ := tu.apply i j
  rw [Matrix.map_apply,← hs]
  cases s <;> decide

private theorem flip_unit (u : ℤˣ) : flipSign (decide ((u : ℤ) = -1)) = u := by
  rcases Int.isUnit_iff.mp u.isUnit with h | h <;> rw [h] <;> decide

theorem pathSigning : PathSigning := by
  intro r n A
  obtain ⟨reduction,_,signedTU⟩ := SignTable.signing A
  constructor
  · rintro ⟨T,P,tree,eq⟩
    have pathTU := (networkMatrices r n T P 0 tree).2.2.2
    have tu := signedTU.mp ⟨_,pathTU,eq⟩
    have pattern (i j) : pathMatrix T P i j = 0 ↔ SignTable.signed A i j = 0 := by
      rw [zero_iff pathTU,zero_iff tu,eq,reduction]
    obtain ⟨s,t,sign⟩ := uniqueSigning r n _ _ pathTU tu pattern
    let x := fun i ↦ decide ((s i : ℤ) = -1)
    let y := fun j ↦ decide ((t j : ℤ) = -1)
    refine ⟨reorient T x,reorient P y,reorient_tree T x tree,?_⟩
    ext i j
    rw [pathMatrix_reorient T P tree,sign]
    simp only [x,y,flip_unit]
    ac_rfl
  rintro ⟨T,P,tree,eq⟩
  exact ⟨T,P,tree,by rw [eq,reduction]⟩

end GroupOptimization.GeneralDeltaIP.PathTest
