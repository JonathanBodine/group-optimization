import GeneralDeltaChallenges.Rectangle
import GeneralDeltaIP.RoomsRect.Results
import GeneralDeltaIP.WallGraphSector.Results

/-! # The four overlapping strips outside a rectangle -/

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Rooms

theorem outside : Outside := by
  rintro E V n a b H P layout x y u v ⟨hx,hy,xu,yv,un,vn⟩
  let L := rect P 0 0 (x-1) n
  let R := rect P (u+1) 0 n n
  let B := rect P 0 0 n (y-1)
  let T := rect P 0 (v+1) n n
  have cover : outer P n x y u v = (L ∪ B) ∪ (R ∪ T) := by
    ext w
    constructor
    · rintro ⟨⟨i,j,hi,iN,hj,jN,hw⟩,off⟩
      by_cases lt : i < x
      · exact .inl (.inl ⟨i,j,hi,by omega,hj,jN,hw⟩)
      by_cases low : j < y
      · exact .inl (.inr ⟨i,j,hi,iN,hj,by omega,hw⟩)
      by_cases gt : u < i
      · exact .inr (.inl ⟨i,j,by omega,iN,hj,jN,hw⟩)
      have high : v < j := by
        by_contra! jv
        exact off ⟨i,j,by omega,by omega,by omega,jv,hw⟩
      exact .inr (.inr ⟨i,j,hi,iN,high,jN,hw⟩)
    have out (i j) (iN : i ≤ n) (jN : j ≤ n) (hw : w ∈ P i j)
        (off : i < x ∨ j < y ∨ u < i ∨ v < j) : w ∈ outer P n x y u v := by
      refine ⟨⟨i,j,Nat.zero_le _,iN,Nat.zero_le _,jN,hw⟩,?_⟩
      rintro ⟨k,l,xk,ku,yl,lv,hw'⟩
      obtain ⟨rfl,rfl⟩ := layout.apart i j k l iN jN (by omega) (by omega) w hw hw'
      omega
    rintro ((⟨i,j,_,iu,_,jv,hw⟩ | ⟨i,j,_,iu,_,jv,hw⟩) |
      (⟨i,j,xi,iu,_,jv,hw⟩ | ⟨i,j,_,iu,yj,jv,hw⟩)) <;>
      exact out i j (by omega) (by omega) hw (by omega)
  rw [cover]
  have left := (rectangular layout 0 0 (x-1) n (by omega) (by omega) (by omega) le_rfl).2
  have base := (rectangular layout 0 0 n (y-1) (by omega) le_rfl (by omega) (by omega)).2
  have right := (rectangular layout (u+1) 0 n n un le_rfl (by omega) le_rfl).2
  have top := (rectangular layout 0 (v+1) n n (by omega) le_rfl vn le_rfl).2
  refine (left.merge base ?_).merge (right.merge top ?_) ?_
  · obtain ⟨s,hs⟩ := layout.live 0 0 (by omega) (by omega)
    exact ⟨s,⟨0,0,le_rfl,by omega,le_rfl,by omega,hs⟩,⟨0,0,le_rfl,by omega,le_rfl,by omega,hs⟩⟩
  · obtain ⟨s,hs⟩ := layout.live n n le_rfl le_rfl
    exact ⟨s,⟨n,n,un,le_rfl,by omega,le_rfl,hs⟩,⟨n,n,by omega,le_rfl,vn,le_rfl,hs⟩⟩
  obtain ⟨s,hs⟩ := layout.live 0 n (by omega) le_rfl
  exact ⟨s,.inl ⟨0,n,le_rfl,by omega,by omega,le_rfl,hs⟩,.inr ⟨0,n,le_rfl,by omega,vn,le_rfl,hs⟩⟩

end GroupOptimization.GeneralDeltaIP.Rectangle
