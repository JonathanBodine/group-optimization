import GeneralDeltaChallenges.PathBundle
import GeneralDeltaIP.PathCubeReal.Results
import GeneralDeltaIP.PathTwigGrow.Results

/-! # Realizing several offsets at each prescribed base by a new leaf -/

namespace GroupOptimization.GeneralDeltaIP.PathBundle

open Matrix PathCube

theorem witness : Witness := by
  rintro r n m d U Z c ⟨v,X,place⟩
  obtain ⟨Y,shape,old,leaf⟩ := grow_ok place.shape v place.base
  refine (realization _).mpr ⟨Y,shape,fun j ↦ ?_⟩
  have offset (l : Fin m) :
      grow (v (c l) + Z.col l) d - grow (v (c l)) d = grow (Z.col l) d := by
    rw [← grow_sub,add_sub_cancel_left]
  change link Y (Fin.append (fun l ↦ grow (U.col l) d) (Fin.append (fun l ↦ grow (Z.col l) d)
    (fun l ↦ grow (Z.col l) d + oneBit ((c l).natAdd r))) j)
  cases j using Fin.addCases with
  | left j =>
    obtain ⟨x,hx,y,hy,eq⟩ := place.paths j
    rw [Fin.append_left]
    exact ⟨_,old x hx,_,old y hy,by rw [← grow_sub,eq]⟩
  | right l =>
    rw [Fin.append_right]
    cases l using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact ⟨_,old _ (place.base (c j)),_,old _ (place.offset j),offset j⟩
    | right j =>
      rw [Fin.append_right]
      refine ⟨_,leaf (c j),_,old _ (place.offset j),?_⟩
      rw [← sub_sub,offset]
      funext i
      simp [sub_eq_add_neg,CharTwo.neg_eq]

end GroupOptimization.GeneralDeltaIP.PathBundle
