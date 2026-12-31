import GeneralDeltaChallenges.RectangleAnchor
import GeneralDeltaIP.RoomsRect.Results
import GeneralDeltaIP.WallGraphSector.Results

/-! # Attaching an exterior contact to a corner of a smaller square -/

namespace GroupOptimization.GeneralDeltaIP.Rectangle

open Rooms

theorem narrow_of : First → Move → Narrow := by
  intro first move E V n a b H P layout B Z k room feeds dis inside
  have live : (area P n).Nonempty :=
    (rectangular layout 0 0 n n (Nat.zero_le _) le_rfl (Nat.zero_le _) le_rfl).1
  obtain ⟨S,tied,⟨v,vs,vb⟩,out,w,⟨i,j,_,hi,_,hj,hw⟩,s,hs,edge⟩ :=
    first feeds dis inside live
  obtain ⟨x,l,r,c,fit,li,ir,rn,lc,cr,xc,cx,apart⟩ :
      ∃ x l r c : ℕ, x+k ≤ n ∧ l ≤ i ∧ i ≤ r ∧ r ≤ n ∧ l ≤ c ∧ c ≤ r ∧
        x ≤ c ∧ c ≤ x+k ∧ (r ≤ x ∨ x+k ≤ l) := by
    by_cases left : i < k
    · exact ⟨n-k,0,n-k,n-k,by omega⟩
    exact ⟨0,k,n,k,by omega⟩
  let R := rect P l 0 r n
  have wr : w ∈ R := ⟨i,j,li,ir,Nat.zero_le _,hj,hw⟩
  have conn := (rectangular layout l 0 r n (li.trans ir) rn (Nat.zero_le _) le_rfl).2
  have join := conn.merge (tied.adjoin hs edge) ⟨w,wr,Set.mem_insert _ _⟩
  refine ⟨x,fit,R ∪ insert w S,join,⟨v,Or.inr (Or.inr vs),vb⟩,?_,?_⟩
  · rw [(move layout x 0 k fit (by omega)).2]
    obtain ⟨u,hu⟩ := layout.live c 0 (cr.trans rn) (Nat.zero_le _)
    exact ⟨u,Or.inl ⟨c,0,lc,cr,le_rfl,Nat.zero_le _,hu⟩,
      c,0,xc,cx,le_rfl,Nat.zero_le _,hu⟩
  apply Set.disjoint_left.mpr
  rintro z mem ⟨d,e,dpos,dk,epos,ek,hz⟩
  change z ∈ P (x+d) (0+e) at hz
  have za : z ∈ area P n := ⟨x+d,0+e,Nat.zero_le _,by omega,Nat.zero_le _,by omega,hz⟩
  have zr : z ∈ R := by
    rcases mem with h | eq | h
    · exact h
    · exact (Set.mem_singleton_iff.mp eq).symm ▸ wr
    exact (Set.disjoint_left.mp out h za).elim
  obtain ⟨u,t,lu,ur,_,tn,h⟩ := zr
  have same := (layout.apart u t (x+d) (0+e) (ur.trans rn) tn (by omega) (by omega) z h hz).1
  omega

end GroupOptimization.GeneralDeltaIP.Rectangle
